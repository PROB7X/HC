/* Helm7Caht v5.1 */
'use strict';
const http=require('http'),fs=require('fs'),path=require('path'),nodeCrypto=require('crypto');
const {WebSocketServer}=require('ws');
const PORT=Number(process.env.PORT)||3434;
const INDEX=path.join(__dirname,'index.html');
const STATE_FILE=path.join(__dirname,'state.json');
const NICK_RE=/^[A-Za-zА-Яа-яЁё0-9_\-. ]{2,24}$/;
const UNAME_RE=/^[A-Za-z0-9_]{3,20}$/;
const MAX=1500,QCAP=300,TAIL=5;

function makeHC(rand){
 const te=new TextEncoder(),td=new TextDecoder();
 const cat=(...a)=>{let n=0;for(const x of a)n+=x.length;const o=new Uint8Array(n);let p=0;for(const x of a){o.set(x,p);p+=x.length}return o};
 const b64=u=>{let s='';for(let i=0;i<u.length;i++)s+=String.fromCharCode(u[i]);return btoa(s)};
 const ub64=s=>{const t=atob(s);const u=new Uint8Array(t.length);for(let i=0;i<t.length;i++)u[i]=t.charCodeAt(i);return u};
 const rotr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
 const rotl=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 function sha256(msg){
  const l=msg.length,total=Math.ceil((l+9)/64)*64,m=new Uint8Array(total);
  m.set(msg);m[l]=0x80;
  const dv=new DataView(m.buffer),bits=l*8;
  dv.setUint32(total-4,bits>>>0,false);dv.setUint32(total-8,Math.floor(bits/4294967296),false);
  let h0=0x6a09e667,h1=0xbb67ae85,h2=0x3c6ef372,h3=0xa54ff53a,h4=0x510e527f,h5=0x9b05688c,h6=0x1f83d9ab,h7=0x5be0cd19;
  const w=new Uint32Array(64);
  for(let off=0;off<total;off+=64){
   for(let i=0;i<16;i++)w[i]=dv.getUint32(off+i*4,false);
   for(let i=16;i<64;i++){
    const a=w[i-15],b=w[i-2];
    const s0=(rotr(a,7)^rotr(a,18)^(a>>>3))>>>0;
    const s1=(rotr(b,17)^rotr(b,19)^(b>>>10))>>>0;
    w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
   }
   let a=h0,b=h1,c=h2,d=h3,e=h4,f=h5,g=h6,h=h7;
   for(let i=0;i<64;i++){
    const S1=(rotr(e,6)^rotr(e,11)^rotr(e,25))>>>0;
    const ch=((e&f)^(~e&g))>>>0;
    const t1=(h+S1+ch+K[i]+w[i])>>>0;
    const S0=(rotr(a,2)^rotr(a,13)^rotr(a,22))>>>0;
    const maj=((a&b)^(a&c)^(b&c))>>>0;
    const t2=(S0+maj)>>>0;
    h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
   }
   h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;h5=(h5+f)>>>0;h6=(h6+g)>>>0;h7=(h7+h)>>>0;
  }
  const out=new Uint8Array(32),ov=new DataView(out.buffer);
  [h0,h1,h2,h3,h4,h5,h6,h7].forEach((x,i)=>ov.setUint32(i*4,x,false));
  return out;
 }
 function hmac(key,msg){
  if(key.length>64)key=sha256(key);
  const k=new Uint8Array(64);k.set(key);
  const ip=new Uint8Array(64),op=new Uint8Array(64);
  for(let i=0;i<64;i++){ip[i]=k[i]^0x36;op[i]=k[i]^0x5c}
  return sha256(cat(op,sha256(cat(ip,msg))));
 }
 const kdf=(secret,info)=>hmac(secret,te.encode(info));
 function passKey(pw,salt){let k=hmac(salt,te.encode(pw));for(let i=0;i<15000;i++)k=hmac(salt,k);return k}
 function chachaBlock(key,ctr,nonce){
  const s=new Uint32Array(16);
  s[0]=0x61707865;s[1]=0x3320646e;s[2]=0x79622d32;s[3]=0x6b206574;
  const kv=new DataView(key.buffer,key.byteOffset,key.byteLength);
  for(let i=0;i<8;i++)s[4+i]=kv.getUint32(i*4,true);
  s[12]=ctr>>>0;
  const nv=new DataView(nonce.buffer,nonce.byteOffset,nonce.byteLength);
  s[13]=nv.getUint32(0,true);s[14]=nv.getUint32(4,true);s[15]=nv.getUint32(8,true);
  const x=s.slice();
  const qr=(a,b,c,d)=>{
   x[a]=(x[a]+x[b])>>>0;x[d]=rotl(x[d]^x[a],16);
   x[c]=(x[c]+x[d])>>>0;x[b]=rotl(x[b]^x[c],12);
   x[a]=(x[a]+x[b])>>>0;x[d]=rotl(x[d]^x[a],8);
   x[c]=(x[c]+x[d])>>>0;x[b]=rotl(x[b]^x[c],7);
  };
  for(let i=0;i<10;i++){
   qr(0,4,8,12);qr(1,5,9,13);qr(2,6,10,14);qr(3,7,11,15);
   qr(0,5,10,15);qr(1,6,11,12);qr(2,7,8,13);qr(3,4,9,14);
  }
  const out=new Uint8Array(64),ov=new DataView(out.buffer);
  for(let i=0;i<16;i++)ov.setUint32(i*4,(x[i]+s[i])>>>0,true);
  return out;
 }
 function chachaXor(key,nonce,data,c0){
  const out=new Uint8Array(data.length);
  for(let off=0,ctr=c0;off<data.length;off+=64,ctr++){
   const ks=chachaBlock(key,ctr,nonce),n=Math.min(64,data.length-off);
   for(let i=0;i<n;i++)out[off+i]=data[off+i]^ks[i];
  }
  return out;
 }
 const P130=(1n<<130n)-5n;
 const leNum=u=>{let n=0n;for(let i=u.length-1;i>=0;i--)n=(n<<8n)|BigInt(u[i]);return n};
 function poly1305(key,msg){
  const rb=key.slice(0,16);
  rb[3]&=15;rb[7]&=15;rb[11]&=15;rb[15]&=15;
  rb[4]&=252;rb[8]&=252;rb[12]&=252;
  const r=leNum(rb),s=leNum(key.slice(16,32));
  let acc=0n;
  for(let off=0;off<msg.length;off+=16){
   const n=Math.min(16,msg.length-off),blk=new Uint8Array(17);
   blk.set(msg.subarray(off,off+n));blk[n]=1;
   acc=((acc+leNum(blk))*r)%P130;
  }
  acc=(acc+s)&((1n<<128n)-1n);
  const out=new Uint8Array(16);
  for(let i=0;i<16;i++){out[i]=Number(acc&255n);acc>>=8n}
  return out;
 }
 const pad16=n=>{const r=n%16;return r?new Uint8Array(16-r):new Uint8Array(0)};
 const len8=n=>{const u=new Uint8Array(8),d=new DataView(u.buffer);d.setUint32(0,n>>>0,true);d.setUint32(4,Math.floor(n/4294967296),true);return u};
 function seal(key,obj){
  const nonce=rand(12),plain=te.encode(JSON.stringify(obj));
  const otk=chachaBlock(key,0,nonce).slice(0,32);
  const ct=chachaXor(key,nonce,plain,1);
  const tag=poly1305(otk,cat(ct,pad16(ct.length),len8(0),len8(ct.length)));
  return{i:b64(nonce),c:b64(cat(ct,tag))};
 }
 function open(key,box){
  const nonce=ub64(box.i),data=ub64(box.c);
  if(data.length<16)throw new Error('bad');
  const ct=data.slice(0,-16),tag=data.slice(-16);
  const otk=chachaBlock(key,0,nonce).slice(0,32);
  const ex=poly1305(otk,cat(ct,pad16(ct.length),len8(0),len8(ct.length)));
  let d=0;for(let i=0;i<16;i++)d|=ex[i]^tag[i];
  if(d)throw new Error('auth');
  return JSON.parse(td.decode(chachaXor(key,nonce,ct,1)));
 }
 const P=(1n<<255n)-19n;
 const mod=x=>{const r=x%P;return r>=0n?r:r+P};
 function pow(b,e){let r=1n;b=mod(b);while(e>0n){if(e&1n)r=mod(r*b);b=mod(b*b);e>>=1n}return r}
 function x25519(sk,pk){
  const k=sk.slice();k[0]&=248;k[31]&=127;k[31]|=64;
  let sc=0n;for(let i=31;i>=0;i--)sc=(sc<<8n)|BigInt(k[i]);
  const u=pk.slice();u[31]&=127;
  const x1=leNum(u);
  let x2=1n,z2=0n,x3=x1,z3=1n,swap=0n;
  for(let t=254;t>=0;t--){
   const kt=(sc>>BigInt(t))&1n;
   swap^=kt;
   if(swap){let t2=x2;x2=x3;x3=t2;t2=z2;z2=z3;z3=t2}
   swap=kt;
   const A=mod(x2+z2),AA=mod(A*A),B=mod(x2-z2),BB=mod(B*B),E=mod(AA-BB);
   const C=mod(x3+z3),D=mod(x3-z3),DA=mod(D*A),CB=mod(C*B);
   x3=mod((DA+CB)*(DA+CB));
   z3=mod(x1*mod((DA-CB)*(DA-CB)));
   x2=mod(AA*BB);
   z2=mod(E*mod(AA+121665n*E));
  }
  if(swap){let t2=x2;x2=x3;x3=t2;t2=z2;z2=z3;z3=t2}
  const res=mod(x2*pow(z2,P-2n));
  const out=new Uint8Array(32);let v=res;
  for(let i=0;i<32;i++){out[i]=Number(v&255n);v>>=8n}
  return out;
 }
 const BASE=(()=>{const u=new Uint8Array(32);u[0]=9;return u})();
 const gen=()=>{const sk=rand(32);return{sk,pk:x25519(sk,BASE)}};
 const shared=(sk,pk,info)=>kdf(x25519(sk,pk),info);
 return{sha256,hmac,kdf,passKey,seal,open,gen,shared,b64,ub64,te,td};
}
const HC=makeHC(n=>new Uint8Array(nodeCrypto.randomBytes(n)));

let state={users:{},usernames:{},profiles:{},channels:{},dms:{},accounts:{},byToken:{},dmTail:{}};
try{const s=JSON.parse(fs.readFileSync(STATE_FILE,'utf8'));if(s&&typeof s==='object')state=Object.assign(state,s)}catch(e){}
for(const[h,a]of Object.entries(state.accounts)){if(a.pub&&typeof a.pub!=='string'){delete state.accounts[h];if(state.byToken[a.token]===h)delete state.byToken[a.token]}}
let saveT=null;
function save(){clearTimeout(saveT);saveT=setTimeout(saveNow,400)}
function saveNow(){clearTimeout(saveT);try{fs.writeFileSync(STATE_FILE,JSON.stringify(state))}catch(e){log('save error:',e.message)}}

const clients=new Map(),tokenWs=new Map(),leaves=new Map(),reqs=new Map(),queue=new Map();
const uid=(n=8)=>nodeCrypto.randomBytes(n).toString('hex');
const hue=s=>{let h=0;s=s.toLowerCase();for(let i=0;i<s.length;i++)h=(h*31+s.charCodeAt(i))>>>0;return h%360};
const log=(...a)=>console.log(new Date().toISOString(),...a);
const dmIdFor=(a,b)=>nodeCrypto.createHash('sha1').update([a,b].sort().join('|')).digest('hex').slice(0,12);
const peerOf=(d,t)=>d.tokens[0]===t?d.tokens[1]:d.tokens[0];
const handleOf=a=>((a.username||a.nick)||'').toLowerCase();
const accByToken=t=>state.accounts[state.byToken[t]]||null;
function hashPw(pw,salt){return nodeCrypto.scryptSync(pw,Buffer.from(salt,'hex'),64).toString('hex')}
function verifyPw(pw,acc){try{return nodeCrypto.timingSafeEqual(Buffer.from(hashPw(pw,acc.salt),'hex'),Buffer.from(acc.hash,'hex'))}catch(e){return false}}

function send(ws,o){if(!ws||ws.readyState!==1)return;const c=clients.get(ws);if(c&&c.key){const p=HC.seal(c.key,o);ws.send(JSON.stringify({e:1,i:p.i,c:p.c}))}else ws.send(JSON.stringify(o))}
function recv(c,d){if(!c.key)return d;if(!d.e)return null;try{return HC.open(c.key,d)}catch(e){return null}}
const bcast=(o,except)=>{for(const[ws,c]of clients)if(ws!==except&&c.nick)send(ws,o)};
const event=(kind,nick)=>bcast({t:'event',kind,nick});

function usersFor(vt){const out=[];for(const c of clients.values())if(c.nick){const id=dmIdFor(vt,c.token);const a=accByToken(c.token);out.push({id:c.id,nick:c.nick,username:c.username||'',avatar:(a&&a.avatar)||'',desc:(a&&a.desc)||'',pub:(a&&a.pub)||null,dm:state.dms[id]?id:null})}return out}
function dmsFor(t){return Object.values(state.dms).filter(d=>d.tokens.includes(t)).map(d=>{const pt=peerOf(d,t);const pa=accByToken(pt);return{id:d.id,peerNick:(pa&&pa.nick)||state.users[pt]||'?',peerUsername:(pa&&pa.username)||'',peerAvatar:(pa&&pa.avatar)||'',peerDesc:(pa&&pa.desc)||'',peerPub:(pa&&pa.pub)||null,peerOnline:tokenWs.has(pt)}})}
function channelsFor(t){return Object.values(state.channels).map(ch=>({id:ch.id,name:ch.name,ownerNick:(accByToken(ch.owner)||{}).nick||state.users[ch.owner]||'?',subs:ch.subs.length,sub:ch.subs.includes(t),mine:ch.owner===t}))}
function syncOne(ws){const c=clients.get(ws);if(!c||!c.nick)return;send(ws,{t:'sync',users:usersFor(c.token),dms:dmsFor(c.token),channels:channelsFor(c.token)})}
function syncAll(){for(const ws of clients.keys())syncOne(ws)}
function tailPush(chat,frame){let a=state.dmTail[chat];if(!a){a=[];state.dmTail[chat]=a}a.push(frame);while(a.length>TAIL)a.shift();save()}

function drop(ws){const c=clients.get(ws);if(!c)return;clients.delete(ws);if(!c.nick)return;if(tokenWs.get(c.token)===ws)tokenWs.delete(c.token);bcast({t:'typing',chat:'orb',nick:c.nick,on:false});const prev=leaves.get(c.token);if(prev)clearTimeout(prev.timer);const nick=c.nick,token=c.token;const timer=setTimeout(()=>{leaves.delete(token);event('leave',nick)},6000);leaves.set(c.token,{timer,nick})}

const server=http.createServer((req,res)=>{const url=(req.url||'/').split('?')[0];
if(url==='/'||url==='/index.html'){fs.readFile(INDEX,(err,data)=>{if(err){res.writeHead(500,{'Content-Type':'text/plain; charset=utf-8'});res.end('index.html не найден');return}res.writeHead(200,{'Content-Type':'text/html; charset=utf-8','Cache-Control':'no-store'});res.end(data)});return}
if(url==='/healthz'){let q=0;for(const a of queue.values())q+=a.length;res.writeHead(200,{'Content-Type':'application/json'});res.end(JSON.stringify({ok:true,v:'5.1',online:tokenWs.size,accounts:Object.keys(state.accounts).length,dms:Object.keys(state.dms).length,queued:q,uptime:Math.round(process.uptime())}));return}
if(url==='/favicon.ico'){res.writeHead(204);res.end();return}
res.writeHead(404,{'Content-Type':'text/plain; charset=utf-8'});res.end('404')});

const wss=new WebSocketServer({server,path:'/ws',maxPayload:64*1024});
wss.on('connection',ws=>{
const pair=HC.gen();
clients.set(ws,{nick:null,username:null,id:null,token:null,alive:true,buckets:10,refill:Date.now(),pair,key:null});
send(ws,{t:'hello',pk:HC.b64(pair.pk)});
ws.on('pong',()=>{const c=clients.get(ws);if(c)c.alive=true});
ws.on('error',()=>{});
ws.on('close',()=>{const c=clients.get(ws);const had=c&&c.nick;drop(ws);if(had)syncAll()});
ws.on('message',buf=>{
let d;try{d=JSON.parse(buf.toString())}catch(e){return}
const c=clients.get(ws);if(!c||!d)return;
if(!c.key){if(d.t==='hs'&&typeof d.pk==='string'){try{c.key=HC.shared(c.pair.sk,HC.ub64(d.pk),'hc-s')}catch(e){try{ws.close()}catch(x){}}}return}
d=recv(c,d);if(!d||typeof d.t!=='string')return;

if(d.t==='setup'){
const pw=typeof d.password==='string'?d.password:'';
const nick=typeof d.nick==='string'?d.nick.trim().replace(/\s+/g,' '):'';
const username=typeof d.username==='string'?d.username.trim().replace(/^@/,'').replace(/\s+/g,''):'';
const token=typeof d.token==='string'&&/^[\w-]{8,64}$/.test(d.token)?d.token:null;
if(!token||!NICK_RE.test(nick)||(username&&!UNAME_RE.test(username))||pw.length<4||pw.length>100||typeof d.pub!=='string'||!d.priv){send(ws,{t:'err',code:'bad-setup'});return}
if(state.byToken[token]){send(ws,{t:'err',code:'already-setup'});return}
const handle=(username||nick).toLowerCase();
if(state.accounts[handle]){send(ws,{t:'err',code:'handle-taken'});return}
const salt=nodeCrypto.randomBytes(16).toString('hex');
const acc={hash:hashPw(pw,salt),salt,token,nick,username,avatar:typeof d.avatar==='string'?d.avatar.slice(0,8):'',desc:typeof d.desc==='string'?d.desc.slice(0,140):'',pub:d.pub,priv:d.priv,created:Date.now()};
state.accounts[handle]=acc;state.byToken[token]=handle;delete state.users[token];save();
log('account: '+handle);
doJoin(ws,c,acc,token,nick,username);return}

if(d.t==='join'){
if(c.nick)return;
const nick=typeof d.nick==='string'?d.nick.trim().replace(/\s+/g,' '):'';
const username=typeof d.username==='string'?d.username.trim().replace(/^@/,'').replace(/\s+/g,''):'';
const token=typeof d.token==='string'&&/^[\w-]{8,64}$/.test(d.token)?d.token:null;
const pw=typeof d.password==='string'?d.password:'';
if(!NICK_RE.test(nick)||(username&&!UNAME_RE.test(username))){send(ws,{t:'err',code:'bad-nick'});return}
if(token&&state.byToken[token]){const acc=accByToken(token);doJoin(ws,c,acc,token,acc.nick,acc.username||'');return}
const handle=(username||nick).toLowerCase();
const acc=state.accounts[handle];
if(acc){if(!pw){send(ws,{t:'need-password'});return}
if(!verifyPw(pw,acc)){send(ws,{t:'err',code:'bad-password'});return}
doJoin(ws,c,acc,acc.token,acc.nick,acc.username||'');return}
const legacy=!!(token&&state.users[token]);
send(ws,{t:'setup-required',legacy,havePw:pw.length>=4});return}

if(!c.nick)return;
function rate(){const now=Date.now();c.buckets=Math.min(10,c.buckets+(now-c.refill)/700);c.refill=now;if(c.buckets<1){send(ws,{t:'err',code:'rate'});return false}c.buckets-=1;return true}

if(d.t==='profile'){
const acc=accByToken(c.token);if(!acc)return;
const nick=typeof d.nick==='string'?d.nick.trim().replace(/\s+/g,' '):acc.nick;
const username=typeof d.username==='string'?d.username.trim().replace(/^@/,'').replace(/\s+/g,''):(acc.username||'');
if(!NICK_RE.test(nick)||(username&&!UNAME_RE.test(username))){send(ws,{t:'err',code:'bad-nick'});return}
const nh=(username||nick).toLowerCase(),oh=handleOf(acc);
if(nh!==oh&&state.accounts[nh]){send(ws,{t:'err',code:'handle-taken'});return}
acc.nick=nick;acc.username=username;acc.avatar=typeof d.avatar==='string'?d.avatar.slice(0,8):'';acc.desc=typeof d.desc==='string'?d.desc.slice(0,140):'';
if(nh!==oh){delete state.accounts[oh];state.accounts[nh]=acc;state.byToken[c.token]=nh}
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
syncAll();return}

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

function doJoin(ws,c,acc,token,nick,username){
for(const[ows,oc]of clients){if(ows!==ws&&oc.token===token){drop(ows);try{ows.close(4000,'replaced')}catch(e){}break}}
let silent=false;const p=leaves.get(token);
if(p){clearTimeout(p.timer);leaves.delete(token);if(p.nick===nick)silent=true;else event('leave',p.nick)}
c.id=uid(6);c.nick=nick;c.username=username;c.token=token;c.buckets=10;c.refill=Date.now();
tokenWs.set(token,ws);
const hist={};for(const d of Object.values(state.dms))if(d.tokens.includes(token)&&state.dmTail[d.id])hist[d.id]=state.dmTail[d.id];
const joined={t:'joined',token,you:{id:c.id,nick,username,avatar:acc.avatar||'',desc:acc.desc||''},users:usersFor(token),dms:dmsFor(token),channels:channelsFor(token),hist};
if(acc.pub)joined.keyBackup={pub:acc.pub,priv:acc.priv};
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
server.listen(PORT,()=>log('Helm7Caht v5.1 → http://0.0.0.0:'+PORT));
function shutdown(){clearInterval(hb);for(const p of leaves.values())clearTimeout(p.timer);for(const r of reqs.values())clearTimeout(r.timer);saveNow();for(const ws of clients.keys()){try{ws.close(1001,'shutdown')}catch(e){}}server.close(()=>process.exit(0));setTimeout(()=>process.exit(0),1500)}
process.on('SIGINT',shutdown);process.on('SIGTERM',shutdown);
