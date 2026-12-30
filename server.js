/* Helm7Caht v5.0 — relay + accounts + E2E DM + encrypted session */
'use strict';
const http=require('http'),fs=require('fs'),path=require('path'),crypto=require('crypto');
const {WebSocketServer}=require('ws');
const PORT=Number(process.env.PORT)||3434;
const INDEX=path.join(__dirname,'index.html');
const STATE_FILE=path.join(__dirname,'state.json');
const NICK_RE=/^[A-Za-zА-Яа-яЁё0-9_\-. ]{2,24}$/;
const UNAME_RE=/^[A-Za-z0-9_]{3,20}$/;
const MAX=1500,QCAP=300,TAIL=5;

let state={users:{},usernames:{},profiles:{},channels:{},dms:{},accounts:{},byToken:{},dmTail:{}};
try{const s=JSON.parse(fs.readFileSync(STATE_FILE,'utf8'));if(s&&typeof s==='object')state=Object.assign(state,s)}catch(e){}
let saveT=null;
function save(){clearTimeout(saveT);saveT=setTimeout(saveNow,400)}
function saveNow(){clearTimeout(saveT);try{fs.writeFileSync(STATE_FILE,JSON.stringify(state))}catch(e){log('save error:',e.message)}}

const clients=new Map(),tokenWs=new Map(),leaves=new Map(),reqs=new Map(),queue=new Map();
const uid=(n=8)=>crypto.randomBytes(n).toString('hex');
const hue=s=>{let h=0;s=s.toLowerCase();for(let i=0;i<s.length;i++)h=(h*31+s.charCodeAt(i))>>>0;return h%360};
const color=s=>'hsl('+hue(s)+' 85% 65%)';
const log=(...a)=>console.log(new Date().toISOString(),...a);
const dmIdFor=(a,b)=>crypto.createHash('sha1').update([a,b].sort().join('|')).digest('hex').slice(0,12);
const peerOf=(d,t)=>d.tokens[0]===t?d.tokens[1]:d.tokens[0];
const handleOf=a=>((a.username||a.nick)||'').toLowerCase();
const accByToken=t=>state.accounts[state.byToken[t]]||null;
function hashPw(pw,salt){return crypto.scryptSync(pw,Buffer.from(salt,'hex'),64).toString('hex')}
function verifyPw(pw,acc){try{return crypto.timingSafeEqual(Buffer.from(hashPw(pw,acc.salt),'hex'),Buffer.from(acc.hash,'hex'))}catch(e){return false}}

/* ---- per-connection crypto ---- */
function sessHello(c){const raw=c.ecdh.getPublicKey();return{t:'hello',pub:{kty:'EC',crv:'P-256',x:raw.slice(1,33).toString('base64url'),y:raw.slice(33,65).toString('base64url')}}}
function sessAccept(c,pub){const pt=Buffer.concat([Buffer.from([4]),Buffer.from(pub.x,'base64url'),Buffer.from(pub.y,'base64url')]);const secret=c.ecdh.computeSecret(pt);c.key=Buffer.from(crypto.hkdfSync('sha256',secret,Buffer.alloc(0),Buffer.from('hc5-session'),32))}
function send(ws,o){if(!ws||ws.readyState!==1)return;const c=clients.get(ws);if(c&&c.key){const iv=crypto.randomBytes(12);const ci=crypto.createCipheriv('aes-256-gcm',c.key,iv);const ct=Buffer.concat([ci.update(JSON.stringify(o),'utf8'),ci.final(),ci.getAuthTag()]);ws.send(JSON.stringify({e:1,i:iv.toString('base64'),c:ct.toString('base64')}))}else ws.send(JSON.stringify(o))}
function recv(c,d){if(!c.key)return d;if(!d.e)return null;try{const buf=Buffer.from(d.c,'base64');const de=crypto.createDecipheriv('aes-256-gcm',c.key,Buffer.from(d.i,'base64'));de.setAuthTag(buf.slice(-16));return JSON.parse(de.update(buf.slice(0,-16))+de.final('utf8'))}catch(e){return null}}
const bcast=(o,except)=>{for(const[ws,c]of clients)if(ws!==except&&c.nick)send(ws,o)};
const event=(kind,nick)=>bcast({t:'event',kind,nick});

function pubAcc(a){return{nick:a.nick,username:a.username||'',avatar:a.avatar||'',desc:a.desc||'',pub:a.pub||null}}
function usersFor(vt){const out=[];for(const c of clients.values())if(c.nick){const id=dmIdFor(vt,c.token);const a=accByToken(c.token);out.push({id:c.id,nick:c.nick,username:c.username||'',avatar:(a&&a.avatar)||'',desc:(a&&a.desc)||'',pub:(a&&a.pub)||null,dm:state.dms[id]?id:null})}return out}
function dmsFor(t){return Object.values(state.dms).filter(d=>d.tokens.includes(t)).map(d=>{const pt=peerOf(d,t);const pa=accByToken(pt);return{id:d.id,peerNick:(pa&&pa.nick)||state.users[pt]||'?',peerUsername:(pa&&pa.username)||'',peerAvatar:(pa&&pa.avatar)||'',peerDesc:(pa&&pa.desc)||'',peerPub:(pa&&pa.pub)||null,peerOnline:tokenWs.has(pt)}})}
function channelsFor(t){return Object.values(state.channels).map(ch=>({id:ch.id,name:ch.name,ownerNick:(accByToken(ch.owner)||{}).nick||state.users[ch.owner]||'?',subs:ch.subs.length,sub:ch.subs.includes(t),mine:ch.owner===t}))}
function syncOne(ws){const c=clients.get(ws);if(!c||!c.nick)return;send(ws,{t:'sync',users:usersFor(c.token),dms:dmsFor(c.token),channels:channelsFor(c.token)})}
function syncAll(){for(const ws of clients.keys())syncOne(ws)}
function tailPush(chat,frame){let a=state.dmTail[chat];if(!a){a=[];state.dmTail[chat]=a}a.push(frame);while(a.length>TAIL)a.shift();save()}

function drop(ws){const c=clients.get(ws);if(!c)return;clients.delete(ws);if(!c.nick)return;if(tokenWs.get(c.token)===ws)tokenWs.delete(c.token);bcast({t:'typing',chat:'orb',nick:c.nick,on:false});const prev=leaves.get(c.token);if(prev)clearTimeout(prev.timer);const nick=c.nick,token=c.token;const timer=setTimeout(()=>{leaves.delete(token);event('leave',nick)},6000);leaves.set(c.token,{timer,nick})}

const server=http.createServer((req,res)=>{const url=(req.url||'/').split('?')[0];
if(url==='/'||url==='/index.html'){fs.readFile(INDEX,(err,data)=>{if(err){res.writeHead(500,{'Content-Type':'text/plain; charset=utf-8'});res.end('index.html не найден');return}res.writeHead(200,{'Content-Type':'text/html; charset=utf-8','Cache-Control':'no-store'});res.end(data)});return}
if(url==='/healthz'){let q=0;for(const a of queue.values())q+=a.length;res.writeHead(200,{'Content-Type':'application/json'});res.end(JSON.stringify({ok:true,v:'5.0',online:tokenWs.size,accounts:Object.keys(state.accounts).length,dms:Object.keys(state.dms).length,tails:Object.keys(state.dmTail).length,queued:q,uptime:Math.round(process.uptime())}));return}
if(url==='/favicon.ico'){res.writeHead(204);res.end();return}
res.writeHead(404,{'Content-Type':'text/plain; charset=utf-8'});res.end('404')});

const wss=new WebSocketServer({server,path:'/ws',maxPayload:64*1024});
wss.on('connection',ws=>{
const ecdh=crypto.createECDH('prime256v1');ecdh.generateKeys();
clients.set(ws,{nick:null,username:null,id:null,token:null,alive:true,buckets:10,refill:Date.now(),ecdh,key:null});
send(ws,sessHello(clients.get(ws)));
ws.on('pong',()=>{const c=clients.get(ws);if(c)c.alive=true});
ws.on('error',()=>{});
ws.on('close',()=>{const c=clients.get(ws);const had=c&&c.nick;drop(ws);if(had)syncAll()});
ws.on('message',buf=>{
let d;try{d=JSON.parse(buf.toString())}catch(e){return}
const c=clients.get(ws);if(!c||!d)return;
if(!c.key){if(d.t==='hs'&&d.pub){try{sessAccept(c,d.pub)}catch(e){try{ws.close()}catch(x){}}return}return}
d=recv(c,d);if(!d||typeof d.t!=='string')return;

if(d.t==='setup'){
const pw=typeof d.password==='string'?d.password:'';
const nick=typeof d.nick==='string'?d.nick.trim().replace(/\s+/g,' '):'';
const username=typeof d.username==='string'?d.username.trim().replace(/^@/,'').replace(/\s+/g,''):'';
const token=typeof d.token==='string'&&/^[\w-]{8,64}$/.test(d.token)?d.token:null;
if(!token||!NICK_RE.test(nick)||(username&&!UNAME_RE.test(username))||pw.length<4||pw.length>100){send(ws,{t:'err',code:'bad-setup'});return}
if(state.byToken[token]){send(ws,{t:'err',code:'already-setup'});return}
const handle=((username||nick).toLowerCase());
if(state.accounts[handle]){send(ws,{t:'err',code:'handle-taken'});return}
const salt=crypto.randomBytes(16).toString('hex');
const acc={hash:hashPw(pw,salt),salt,token,nick,username,avatar:typeof d.avatar==='string'?d.avatar.slice(0,8):'',desc:typeof d.desc==='string'?d.desc.slice(0,140):'',pub:d.pub||null,priv:d.priv||null,created:Date.now()};
state.accounts[handle]=acc;state.byToken[token]=handle;delete state.users[token];save();
log('account created: '+handle);
doJoin(ws,c,acc,token,nick,username,true);return}

if(d.t==='join'){
if(c.nick)return;
const nick=typeof d.nick==='string'?d.nick.trim().replace(/\s+/g,' '):'';
const username=typeof d.username==='string'?d.username.trim().replace(/^@/,'').replace(/\s+/g,''):'';
const token=typeof d.token==='string'&&/^[\w-]{8,64}$/.test(d.token)?d.token:null;
const pw=typeof d.password==='string'?d.password:'';
if(!NICK_RE.test(nick)||(username&&!UNAME_RE.test(username))){send(ws,{t:'err',code:'bad-nick'});return}
if(token&&state.byToken[token]){const acc=accByToken(token);doJoin(ws,c,acc,token,acc.nick,acc.username||'',true);return}
if(token&&state.users[token]){send(ws,{t:'setup-required',legacy:true});return}
const handle=((username||nick).toLowerCase());
const acc=state.accounts[handle];
if(acc){if(!pw){send(ws,{t:'need-password',handle});return}
if(!verifyPw(pw,acc)){send(ws,{t:'err',code:'bad-password'});return}
doJoin(ws,c,acc,acc.token,acc.nick,acc.username||'',true);return}
send(ws,{t:'setup-required',legacy:false});return}

if(!c.nick)return;
function rate(){const now=Date.now();c.buckets=Math.min(10,c.buckets+(now-c.refill)/700);c.refill=now;if(c.buckets<1){send(ws,{t:'err',code:'rate'});return false}c.buckets-=1;return true}

if(d.t==='profile'){
const acc=accByToken(c.token);if(!acc)return;
const nick=typeof d.nick==='string'?d.nick.trim().replace(/\s+/g,' '):acc.nick;
const username=typeof d.username==='string'?d.username.trim().replace(/^@/,'').replace(/\s+/g,''):(acc.username||'');
if(!NICK_RE.test(nick)||(username&&!UNAME_RE.test(username))){send(ws,{t:'err',code:'bad-nick'});return}
const newHandle=(username||nick).toLowerCase();const oldHandle=handleOf(acc);
if(newHandle!==oldHandle&&state.accounts[newHandle]){send(ws,{t:'err',code:'handle-taken'});return}
acc.nick=nick;acc.username=username;acc.avatar=typeof d.avatar==='string'?d.avatar.slice(0,8):'';acc.desc=typeof d.desc==='string'?d.desc.slice(0,140):'';
if(newHandle!==oldHandle){delete state.accounts[oldHandle];state.accounts[newHandle]=acc;state.byToken[c.token]=newHandle}
c.nick=nick;c.username=username;save();syncAll();
send(ws,{t:'profile-ok',you:{id:c.id,nick,username,avatar:acc.avatar,desc:acc.desc}});return}

if(d.t==='msg'){
const chat=typeof d.chat==='string'?d.chat:'';
const hasEnc=d.enc&&typeof d.enc.i==='string'&&typeof d.enc.c==='string';
const text=typeof d.text==='string'?d.text.replace(/\s+$/,''):'';
if(!hasEnc&&(!text||text.length>MAX)){send(ws,{t:'err',code:'bad-text'});return}
if(hasEnc&&d.enc.c.length>8000){send(ws,{t:'err',code:'bad-text'});return}
if(!rate())return;
const acc=accByToken(c.token)||{};
const base={t:'msg',id:uid(8),nonce:typeof d.nonce==='string'?d.nonce.slice(0,40):null,from:{id:c.id,nick:c.nick,username:c.username||'',avatar:acc.avatar||'',pub:acc.pub||null},ts:Date.now(),chat};
if(hasEnc)base.enc=d.enc;else base.text=text;
bcast({t:'typing',chat,nick:c.nick,on:false});
route(base,chat,c.token,true);return}

if(d.t==='msg-edit'){
const chat=typeof d.chat==='string'?d.chat:'';const id=typeof d.id==='string'?d.id:'';
const hasEnc=d.enc&&d.enc.i&&d.enc.c;const text=typeof d.text==='string'?d.text.replace(/\s+$/,''):'';
if(!id||(!hasEnc&&(!text||text.length>MAX))){send(ws,{t:'err',code:'bad-edit'});return}
if(!rate())return;
const base={t:'msg-edit',id,nonce:typeof d.nonce==='string'?d.nonce:null,from:{id:c.id,nick:c.nick},ts:Date.now(),chat};
if(hasEnc)base.enc=d.enc;else base.text=text;
const tail=state.dmTail[chat];if(tail){const f=tail.find(x=>x.id===id);if(f){if(hasEnc){f.enc=d.enc;delete f.text}else{f.text=text;delete f.enc}f.edited=true;save()}}
route(base,chat,c.token,false);return}

if(d.t==='msg-delete'){
const id=typeof d.id==='string'?d.id:'';const chat=typeof d.chat==='string'?d.chat:'';
if(!id)return;
const tail=state.dmTail[chat];if(tail){state.dmTail[chat]=tail.filter(x=>x.id!==id);save()}
route({t:'msg-delete',id,from:{id:c.id,nick:c.nick},chat},chat,c.token,false);return}

if(d.t==='react'){
const id=typeof d.id==='string'?d.id:'';const chat=typeof d.chat==='string'?d.chat:'';
const emoji=typeof d.emoji==='string'?d.emoji.slice(0,8):'';
if(!id||!emoji)return;
route({t:'react',id,nonce:typeof d.nonce==='string'?d.nonce:null,emoji,on:!!d.on,from:{id:c.id,nick:c.nick},chat},chat,c.token,false);return}

if(d.t==='typing'){
const chat=typeof d.chat==='string'?d.chat:'orb';
const m={t:'typing',chat,nick:c.nick,on:!!d.on};
if(chat==='orb'){bcast(m,ws);return}
if(chat.indexOf('dm:')===0){const pr=state.dms[chat.slice(3)];if(pr&&pr.tokens.includes(c.token)){const pw=tokenWs.get(peerOf(pr,c.token));if(pw)send(pw,m)}return}
if(chat.indexOf('ch:')===0){const ch=state.channels[chat.slice(3)];if(ch&&ch.owner===c.token)for(const st of ch.subs){if(st!==c.token){const sw=tokenWs.get(st);if(sw)send(sw,m)}}}
return}

if(d.t==='dm-req'){
const to=typeof d.to==='string'?d.to:'';let tws=null,tc=null;
for(const[w2,c2]of clients)if(c2.id===to&&c2.nick){tws=w2;tc=c2;break}
if(!tws||tc.token===c.token)return;
const ex=state.dms[dmIdFor(c.token,tc.token)];
if(ex){send(ws,{t:'dm-open',id:ex.id,peerNick:tc.nick});return}
const rid=uid(5);
const timer=setTimeout(()=>{reqs.delete(rid);send(ws,{t:'dm-res',ok:false,nick:tc.nick,reason:'expire'})},60000);
reqs.set(rid,{from:ws,to:tws,ft:c.token,tt:tc.token,fn:c.nick,tn:tc.nick,timer});
send(tws,{t:'dm-req',reqId:rid,fromNick:c.nick});return}

if(d.t==='dm-acc'||d.t==='dm-dec'){
const r=reqs.get(d.reqId);if(!r||r.to!==ws)return;
clearTimeout(r.timer);reqs.delete(d.reqId);
if(d.t==='dm-dec'){send(r.from,{t:'dm-res',ok:false,nick:r.tn,reason:'declined'});return}
const id=dmIdFor(r.ft,r.tt);
if(!state.dms[id]){state.dms[id]={id,tokens:[r.ft,r.tt]};save()}
send(r.from,{t:'dm-open',id,peerNick:r.tn});send(r.to,{t:'dm-open',id,peerNick:r.fn});
syncAll();log('dm: '+r.fn+' <-> '+r.tn);return}

if(d.t==='ch-new'){
const name=typeof d.name==='string'?d.name.trim().replace(/\s+/g,' '):'';
if(name.length<2||name.length>32){send(ws,{t:'err',code:'bad-name'});return}
if(Object.values(state.channels).some(x=>x.name.toLowerCase()===name.toLowerCase())){send(ws,{t:'err',code:'ch-taken'});return}
const id=uid(5);state.channels[id]={id,name,owner:c.token,subs:[c.token],created:Date.now()};
save();syncAll();send(ws,{t:'ch-open',id});return}
if(d.t==='ch-sub'){const ch=state.channels[d.id];if(!ch)return;if(!ch.subs.includes(c.token)){ch.subs.push(c.token);save()}syncAll();send(ws,{t:'ch-open',id:ch.id});return}
if(d.t==='ch-unsub'){const ch=state.channels[d.id];if(!ch)return;if(ch.owner===c.token){send(ws,{t:'err',code:'owner-cant-unsub'});return}ch.subs=ch.subs.filter(x=>x!==c.token);save();syncAll();return}
if(d.t==='ch-del'){const ch=state.channels[d.id];if(!ch||ch.owner!==c.token)return;delete state.channels[d.id];save();bcast({t:'ch-removed',id:d.id,name:ch.name});syncAll();return}
});
});

function doJoin(ws,c,acc,token,nick,username,withBackup){
for(const[ows,oc]of clients){if(ows!==ws&&oc.token===token){drop(ows);try{ows.close(4000,'replaced')}catch(e){}break}}
let silent=false;const p=leaves.get(token);
if(p){clearTimeout(p.timer);leaves.delete(token);if(p.nick===nick)silent=true;else event('leave',p.nick)}
c.id=uid(6);c.nick=nick;c.username=username;c.token=token;c.buckets=10;c.refill=Date.now();
tokenWs.set(token,ws);
const hist={};for(const d of Object.values(state.dms))if(d.tokens.includes(token)&&state.dmTail[d.id])hist[d.id]=state.dmTail[d.id];
const joined={t:'joined',token,you:{id:c.id,nick,username,avatar:acc.avatar||'',desc:acc.desc||''},users:usersFor(token),dms:dmsFor(token),channels:channelsFor(token),hist};
if(withBackup&&acc.pub)joined.keyBackup={pub:acc.pub,priv:acc.priv};
send(ws,joined);
const q=queue.get(token);if(q&&q.length){queue.delete(token);for(const m of q)send(ws,m)}
if(!silent)event('join',nick);
syncAll();log('join: '+nick+(username?' @'+username:'')+' (online: '+tokenWs.size+')')}

function route(base,chat,senderToken,isMsg){
if(chat==='orb'){bcast(base);return}
if(chat.indexOf('dm:')===0){
const pr=state.dms[chat.slice(3)];
if(!pr||!pr.tokens.includes(senderToken)){send(tokenWs.get(senderToken),{t:'err',code:'no-dm'});return}
if(isMsg)tailPush(chat,base);
const pt=peerOf(pr,senderToken),pw=tokenWs.get(pt);
if(pw){send(pw,Object.assign({},base,{dl:true}));send(tokenWs.get(senderToken),Object.assign({},base,{dl:true}))}
else if(isMsg){let q=queue.get(pt);if(!q){q=[];queue.set(pt,q)}q.push(Object.assign({},base,{dl:true}));if(q.length>QCAP)q.shift();send(tokenWs.get(senderToken),Object.assign({},base,{dl:false}))}
else send(tokenWs.get(senderToken),Object.assign({},base,{dl:true}));
return}
if(chat.indexOf('ch:')===0){
const ch=state.channels[chat.slice(3)];if(!ch)return;
if(isMsg&&ch.owner!==senderToken){send(tokenWs.get(senderToken),{t:'err',code:'not-owner'});return}
const m=Object.assign({},base,{dl:true});
for(const st of ch.subs){const sw=tokenWs.get(st);if(sw)send(sw,m)}
return}}

const hb=setInterval(()=>{for(const[ws,c]of clients){if(!c.alive){try{ws.terminate()}catch(e){}continue}c.alive=false;try{ws.ping()}catch(e){}}bcast({t:'hb',ts:Date.now()})},25000);
server.listen(PORT,()=>log('Helm7Caht v5.0 запущена → http://0.0.0.0:'+PORT+' (E2E DM + encrypted session)'));
function shutdown(){clearInterval(hb);for(const p of leaves.values())clearTimeout(p.timer);for(const r of reqs.values())clearTimeout(r.timer);saveNow();for(const ws of clients.keys()){try{ws.close(1001,'shutdown')}catch(e){}}server.close(()=>process.exit(0));setTimeout(()=>process.exit(0),1500)}
process.on('SIGINT',shutdown);process.on('SIGTERM',shutdown);
