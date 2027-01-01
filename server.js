/* Helm7Caht v0.60 */
'use strict';
const http=require('http'),fs=require('fs'),path=require('path'),nodeCrypto=require('crypto');
const {WebSocketServer}=require('ws');
const PORT=Number(process.env.PORT)||3434;
const INDEX=path.join(__dirname,'index.html');
const STATE_FILE=path.join(__dirname,'state.json');
const NICK_RE=/^[A-Za-zА-Яа-яЁё0-9_\-. ]{2,24}$/;
const UNAME_RE=/^[A-Za-z0-9_]{3,20}$/;
const MAX=1500,QCAP=300,TAIL=5;
const UNIT={s:1000,m:60000,h:3600000,d:86400000,w:604800000,y:31536000000};
const ADMIN_UN='helm77zx';
const SKINS={classic:0,neon:90,ice:120,magma:150,gold:160,galaxy:240};
const DASH_MAX=15;

function makeHC(rand){
 const te=new TextEncoder(),td=new TextDecoder();
 const cat=(...a)=>{let n=0;for(const x of a)n+=x.length;const o=new Uint8Array(n);let p=0;for(const x of a){o.set(x,p);p+=x.length}return o};
 const b64=u=>{let s='';for(let i=0;i<u.length;i++)s+=String.fromCharCode(u[i]);return btoa(s)};
 const ub64=s=>{const t=atob(s);const u=new Uint8Array(t.length);for(let i=0;i<t.length;i++)u[i]=t.charCodeAt(i);return u};
 const rotr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0,rotl=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 function sha256(msg){
  const l=msg.length,total=Math.ceil((l+9)/64)*64,m=new Uint8Array(total);m.set(msg);m[l]=0x80;
  const dv=new DataView(m.buffer),bits=l*8;dv.setUint32(total-4,bits>>>0,false);dv.setUint32(total-8,Math.floor(bits/4294967296),false);
  let h0=0x6a09e667,h1=0xbb67ae85,h2=0x3c6ef372,h3=0xa54ff53a,h4=0x510e527f,h5=0x9b05688c,h6=0x1f83d9ab,h7=0x5be0cd19;
  const w=new Uint32Array(64);
  for(let off=0;off<total;off+=64){
   for(let i=0;i<16;i++)w[i]=dv.getUint32(off+i*4,false);
   for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];const s0=(rotr(a,7)^rotr(a,18)^(a>>>3))>>>0,s1=(rotr(b,17)^rotr(b,19)^(b>>>10))>>>0;w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0}
   let a=h0,b=h1,c=h2,d=h3,e=h4,f=h5,g=h6,h=h7;
   for(let i=0;i<64;i++){const S1=(rotr(e,6)^rotr(e,11)^rotr(e,25))>>>0,ch=((e&f)^(~e&g))>>>0,t1=(h+S1+ch+K[i]+w[i])>>>0,S0=(rotr(a,2)^rotr(a,13)^rotr(a,22))>>>0,mj=((a&b)^(a&c)^(b&c))>>>0,t2=(S0+mj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0}
   h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;h5=(h5+f)>>>0;h6=(h6+g)>>>0;h7=(h7+h)>>>0;
  }
  const out=new Uint8Array(32),ov=new DataView(out.buffer);[h0,h1,h2,h3,h4,h5,h6,h7].forEach((x,i)=>ov.setUint32(i*4,x,false));return out;
 }
 function hmac(key,msg){if(key.length>64)key=sha256(key);const k=new Uint8Array(64);k.set(key);const ip=new Uint8Array(64),op=new Uint8Array(64);for(let i=0;i<64;i++){ip[i]=k[i]^0x36;op[i]=k[i]^0x5c}return sha256(cat(op,sha256(cat(ip,msg))))}
 const kdf=(s,i)=>hmac(s,te.encode(i));
 function passKey(pw,salt){let k=hmac(salt,te.encode(pw));for(let i=0;i<15000;i++)k=hmac(salt,k);return k}
 function chachaBlock(key,ctr,nonce){
  const s=new Uint32Array(16);s[0]=0x61707865;s[1]=0x3320646e;s[2]=0x79622d32;s[3]=0x6b206574;
  const kv=new DataView(key.buffer,key.byteOffset,key.byteLength);for(let i=0;i<8;i++)s[4+i]=kv.getUint32(i*4,true);
  s[12]=ctr>>>0;const nv=new DataView(nonce.buffer,nonce.byteOffset,nonce.byteLength);s[13]=nv.getUint32(0,true);s[14]=nv.getUint32(4,true);s[15]=nv.getUint32(8,true);
  const x=s.slice();
  const qr=(a,b,c,d)=>{x[a]=(x[a]+x[b])>>>0;x[d]=rotl(x[d]^x[a],16);x[c]=(x[c]+x[d])>>>0;x[b]=rotl(x[b]^x[c],12);x[a]=(x[a]+x[b])>>>0;x[d]=rotl(x[d]^x[a],8);x[c]=(x[c]+x[d])>>>0;x[b]=rotl(x[b]^x[c],7)};
  for(let i=0;i<10;i++){qr(0,4,8,12);qr(1,5,9,13);qr(2,6,10,14);qr(3,7,11,15);qr(0,5,10,15);qr(1,6,11,12);qr(2,7,8,13);qr(3,4,9,14)}
  const out=new Uint8Array(64),ov=new DataView(out.buffer);for(let i=0;i<16;i++)ov.setUint32(i*4,(x[i]+s[i])>>>0,true);return out;
 }
 function chachaXor(key,nonce,data,c0){const out=new Uint8Array(data.length);for(let off=0,ctr=c0;off<data.length;off+=64,ctr++){const ks=chachaBlock(key,ctr,nonce),n=Math.min(64,data.length-off);for(let i=0;i<n;i++)out[off+i]=data[off+i]^ks[i]}return out}
 const P130=(1n<<130n)-5n;
 const leNum=u=>{let n=0n;for(let i=u.length-1;i>=0;i--)n=(n<<8n)|BigInt(u[i]);return n};
 function poly1305(key,msg){const rb=key.slice(0,16);rb[3]&=15;rb[7]&=15;rb[11]&=15;rb[15]&=15;rb[4]&=252;rb[8]&=252;rb[12]&=252;const r=leNum(rb),s=leNum(key.slice(16,32));let acc=0n;for(let off=0;off<msg.length;off+=16){const n=Math.min(16,msg.length-off),blk=new Uint8Array(17);blk.set(msg.subarray(off,off+n));blk[n]=1;acc=((acc+leNum(blk))*r)%P130}acc=(acc+s)&((1n<<128n)-1n);const out=new Uint8Array(16);for(let i=0;i<16;i++){out[i]=Number(acc&255n);acc>>=8n}return out}
 const pad16=n=>{const r=n%16;return r?new Uint8Array(16-r):new Uint8Array(0)};
 const len8=n=>{const u=new Uint8Array(8),d=new DataView(u.buffer);d.setUint32(0,n>>>0,true);d.setUint32(4,Math.floor(n/4294967296),true);return u};
 function seal(key,obj){const nonce=rand(12),plain=te.encode(JSON.stringify(obj));const otk=chachaBlock(key,0,nonce).slice(0,32);const ct=chachaXor(key,nonce,plain,1);const tag=poly1305(otk,cat(ct,pad16(ct.length),len8(0),len8(ct.length)));return{i:b64(nonce),c:b64(cat(ct,tag))}}
 function open(key,box){const nonce=ub64(box.i),data=ub64(box.c);if(data.length<16)throw new Error('bad');const ct=data.slice(0,-16),tag=data.slice(-16);const otk=chachaBlock(key,0,nonce).slice(0,32);const ex=poly1305(otk,cat(ct,pad16(ct.length),len8(0),len8(ct.length)));let d=0;for(let i=0;i<16;i++)d|=ex[i]^tag[i];if(d)throw new Error('auth');return JSON.parse(td.decode(chachaXor(key,nonce,ct,1)))}
 const P=(1n<<255n)-19n,mod=x=>{const r=x%P;return r>=0n?r:r+P};
 function pow(b,e){let r=1n;b=mod(b);while(e>0n){if(e&1n)r=mod(r*b);b=mod(b*b);e>>=1n}return r}
 function x25519(sk,pk){const k=sk.slice();k[0]&=248;k[31]&=127;k[31]|=64;let sc=0n;for(let i=31;i>=0;i--)sc=(sc<<8n)|BigInt(k[i]);const u=pk.slice();u[31]&=127;const x1=leNum(u);let x2=1n,z2=0n,x3=x1,z3=1n,swap=0n;
  for(let t=254;t>=0;t--){const kt=(sc>>BigInt(t))&1n;swap^=kt;if(swap){let q=x2;x2=x3;x3=q;q=z2;z2=z3;z3=q}swap=kt;const A=mod(x2+z2),AA=mod(A*A),B=mod(x2-z2),BB=mod(B*B),E=mod(AA-BB),C=mod(x3+z3),D=mod(x3-z3),DA=mod(D*A),CB=mod(C*B);x3=mod((DA+CB)*(DA+CB));z3=mod(x1*mod((DA-CB)*(DA-CB)));x2=mod(AA*BB);z2=mod(E*mod(AA+121665n*E))}
  if(swap){let q=x2;x2=x3;x3=q;q=z2;z2=z3;z3=q}const res=mod(x2*pow(z2,P-2n));const out=new Uint8Array(32);let v=res;for(let i=0;i<32;i++){out[i]=Number(v&255n);v>>=8n}return out}
 const BASE=(()=>{const u=new Uint8Array(32);u[0]=9;return u})();
 const gen=()=>{const sk=rand(32);return{sk,pk:x25519(sk,BASE)}};
 const shared=(sk,pk,info)=>kdf(x25519(sk,pk),info);
 return{sha256,hmac,kdf,passKey,seal,open,gen,shared,b64,ub64,te,td};
}
const HC=makeHC(n=>new Uint8Array(nodeCrypto.randomBytes(n)));

let state={users:{},usernames:{},profiles:{},channels:{},dms:{},accounts:{},byToken:{},dmTail:{},restrictions:{},verified:{},dash:[]};
try{const s=JSON.parse(fs.readFileSync(STATE_FILE,'utf8'));if(s&&typeof s==='object')state=Object.assign(state,s)}catch(e){}
if(!state.restrictions)state.restrictions={};
if(!state.verified)state.verified={};
if(!Array.isArray(state.dash))state.dash=[];
for(const[h,a]of Object.entries(state.accounts)){
 if(a.pub&&typeof a.pub!=='string'){delete state.accounts[h];if(state.byToken[a.token]===h)delete state.byToken[a.token];continue}
 if(!a.invites)a.invites=[];if(!Array.isArray(a.tags))a.tags=[];
 if(!Array.isArray(a.skins))a.skins=['classic'];if(!SKINS.hasOwnProperty(a.skin))a.skin='classic';
 if(!a.skins.includes(a.skin))a.skins.push(a.skin);
 delete a.frames;delete a.nicks;delete a.frame;delete a.nickColor;
}
for(const c of Object.values(state.channels)){if(!c.kind)c.kind='channel';if(!Array.isArray(c.pending))c.pending=[];if(typeof c.approval!=='boolean')c.approval=false}
state.dash=state.dash.filter(l=>l&&l.id&&l.level&&state.byToken[l.token]);
let saveT=null;
function save(){clearTimeout(saveT);saveT=setTimeout(saveNow,400)}
function saveNow(){clearTimeout(saveT);try{fs.writeFileSync(STATE_FILE,JSON.stringify(state))}catch(e){log('save error:',e.message)}}

const clients=new Map(),tokenWs=new Map(),leaves=new Map(),reqs=new Map(),queue=new Map();
const fails=new Map(),bursts=new Map();
const fishRooms=new Map(),chessRooms=new Map();
const uid=(n=8)=>nodeCrypto.randomBytes(n).toString('hex');
const log=(...a)=>console.log(new Date().toISOString(),...a);
const dmIdFor=(a,b)=>nodeCrypto.createHash('sha1').update([a,b].sort().join('|')).digest('hex').slice(0,12);
const peerOf=(d,t)=>d.tokens[0]===t?d.tokens[1]:d.tokens[0];
const handleOf=a=>((a.username||a.nick)||'').toLowerCase();
const accByToken=t=>state.accounts[state.byToken[t]]||null;
const kindOf=ch=>ch.kind||'channel';
function hashPw(pw,salt){return nodeCrypto.scryptSync(pw,Buffer.from(salt,'hex'),64).toString('hex')}
function verifyPw(pw,acc){try{return nodeCrypto.timingSafeEqual(Buffer.from(hashPw(pw,acc.salt),'hex'),Buffer.from(acc.hash,'hex'))}catch(e){return false}}
function tokenByHandle(h){h=String(h||'').toLowerCase().replace(/^@/,'');for(const a of Object.values(state.accounts)){if((a.username||'').toLowerCase()===h||a.nick.toLowerCase()===h)return a.token}return null}
function tagsFor(a){
 if(!a)return[];
 const now=Date.now();const out=[];
 if((a.username||'').toLowerCase()===ADMIN_UN)out.push({name:'OWNER',color:'#FFD700',until:0,by:'system'});
 for(const t of a.tags||[]){if(!t||!t.name)continue;if(t.until&&t.until<=now)continue;out.push(t)}
 return out;
}
function validLevel(lv){
 if(!lv||typeof lv!=='object')return null;
 const name=String(lv.name||'').trim().slice(0,24);
 if(name.length<2)return null;
 const len=Math.round(Number(lv.len)||0);
 if(len<24||len>600)return null;
 const speed=Math.min(1.6,Math.max(.7,Number(lv.speed)||1));
 if(!Array.isArray(lv.obj)||lv.obj.length>500)return null;
 const obj=[];const used=new Set();
 for(const o of lv.obj){
  if(!Array.isArray(o)||o.length<2)return null;
  const x=Math.round(Number(o[0])),t=Math.round(Number(o[1])),h=Math.min(3,Math.max(1,Math.round(Number(o[2])||1)));
  if(!(x>=6&&x<len-2)||![0,1,2].includes(t)||used.has(x))return null;
  used.add(x);obj.push(t===1?[x,t,h]:[x,t]);
 }
 obj.sort((a,b)=>a[0]-b[0]);
 return{v:1,name,len,speed,obj};
}
function dashPub(l){return{id:l.id,name:l.level.name,nick:l.nick,handle:l.handle,len:l.level.len,speed:l.level.speed,n:l.level.obj.length,level:l.level,ts:l.ts}}
function dashListFor(t){const mine=state.dash.find(l=>l.token===t);return{t:'dash-list',list:state.dash.map(dashPub),mine:mine?mine.id:null,full:state.dash.length>=DASH_MAX}}

function send(ws,o){if(!ws||ws.readyState!==1)return;const c=clients.get(ws);if(c&&c.key){const p=HC.seal(c.key,o);ws.send(JSON.stringify({e:1,i:p.i,c:p.c}))}else ws.send(JSON.stringify(o))}
function recv(c,d){if(!c.key)return d;if(!d.e)return null;try{return HC.open(c.key,d)}catch(e){return null}}
const bcast=(o,except)=>{for(const[ws,c]of clients)if(ws!==except&&c.nick)send(ws,o)};
const event=(kind,nick)=>bcast({t:'event',kind,nick});
function dashBroadcast(){for(const[ws,c]of clients)if(c.nick)send(ws,dashListFor(c.token))}

function issueCaptcha(ws,c,reason){const cid=uid(6);c.chal={id:cid,at:Date.now()};c.captchaOk=false;send(ws,{t:'captcha',reason,cid})}
function burstCheck(token){const now=Date.now();let a=bursts.get(token)||[];a=a.filter(t=>now-t<15000);a.push(now);bursts.set(token,a);return a.length>5}

function chatTokens(chat){
 if(chat==='orb')return[...tokenWs.keys()];
 if(chat.indexOf('dm:')===0){const d=state.dms[chat.slice(3)];return d?d.tokens:[]}
 if(chat.indexOf('ch:')===0){const c=state.channels[chat.slice(3)];return c?c.subs:[]}
 return[];
}
function restrAt(chat,token){const r=(state.restrictions[chat]||{})[token];return r&&r.until>Date.now()?r:null}
function restrFor(token){const out={};for(const chat in state.restrictions){const r=restrAt(chat,token);if(r)out[chat]=r}return out}
function notifyRestr(chat,token){const ws=tokenWs.get(token);if(ws)send(ws,{t:'restr',chat,r:restrAt(chat,token)})}
function deliver(chat,frame,exceptToken){
 for(const t of chatTokens(chat)){
  if(t===exceptToken)continue;
  const r=restrAt(chat,t);if(r&&r.type==='ban')continue;
  const ws=tokenWs.get(t);if(ws)send(ws,frame);
 }
}
function usersFor(vt){const out=[];for(const c of clients.values())if(c.nick){const id=dmIdFor(vt,c.token);const a=accByToken(c.token);out.push({id:c.id,nick:c.nick,username:c.username||'',avatar:(a&&a.avatar)||'',desc:(a&&a.desc)||'',pub:(a&&a.pub)||null,tags:tagsFor(a),dm:state.dms[id]?id:null})}return out}
function dmsFor(t){return Object.values(state.dms).filter(d=>d.tokens.includes(t)).map(d=>{const pt=peerOf(d,t);const pa=accByToken(pt);return{id:d.id,peerNick:(pa&&pa.nick)||state.users[pt]||'?',peerUsername:(pa&&pa.username)||'',peerAvatar:(pa&&pa.avatar)||'',peerDesc:(pa&&pa.desc)||'',peerPub:(pa&&pa.pub)||null,peerTags:tagsFor(pa),peerOnline:tokenWs.has(pt)}})}
function channelsFor(t){return Object.values(state.channels).map(ch=>{
 const mine=ch.owner===t;
 const o={id:ch.id,name:ch.name,kind:kindOf(ch),ownerNick:(accByToken(ch.owner)||{}).nick||state.users[ch.owner]||'?',subs:ch.subs.length,sub:ch.subs.includes(t),mine,approval:!!ch.approval,pendingN:(ch.pending||[]).length};
 if(mine){
  o.pending=(ch.pending||[]).map(pt=>{const a=accByToken(pt);return{handle:a?handleOf(a):pt,nick:(a&&a.nick)||'?',username:(a&&a.username)||'',tags:tagsFor(a)}});
  o.members=ch.subs.map(pt=>{const a=accByToken(pt);return{handle:a?handleOf(a):pt,nick:(a&&a.nick)||'?',username:(a&&a.username)||'',tags:tagsFor(a),online:tokenWs.has(pt),owner:pt===ch.owner}});
 }
 return o;
})}
function syncOne(ws){const c=clients.get(ws);if(!c||!c.nick)return;send(ws,{t:'sync',users:usersFor(c.token),dms:dmsFor(c.token),channels:channelsFor(c.token),restr:restrFor(c.token),youTags:tagsFor(accByToken(c.token))})}
function syncAll(){for(const ws of clients.keys())syncOne(ws)}
function tailPush(chat,frame){let a=state.dmTail[chat];if(!a){a=[];state.dmTail[chat]=a}a.push(frame);while(a.length>TAIL)a.shift();save()}
function directory(){return Object.values(state.accounts).map(a=>({handle:handleOf(a),nick:a.nick,username:a.username||'',avatar:a.avatar||'',desc:a.desc||'',tags:tagsFor(a),online:tokenWs.has(a.token),admin:(a.username||'').toLowerCase()===ADMIN_UN}))}
function youPayload(c,acc){return{id:c.id,nick:acc.nick,username:acc.username||'',avatar:acc.avatar||'',desc:acc.desc||'',admin:c.admin,verified:!!state.verified[acc.token],tags:tagsFor(acc),skins:acc.skins||['classic'],skin:acc.skin||'classic'}}

function fishMember(t){const a=accByToken(t);return a?{handle:handleOf(a),nick:a.nick}:{handle:t,nick:'?'}}
function fishSync(room){const r=fishRooms.get(room);if(!r)return;const msg={t:'fish-sync',room,members:[...r.members].map(fishMember)};for(const t of r.members){const ws=tokenWs.get(t);if(ws)send(ws,msg)}}
function fishLeave(t,room){const r=fishRooms.get(room);if(!r)return;r.members.delete(t);r.invited.delete(t);if(!r.members.size){fishRooms.delete(room);return}fishSync(room)}
function fishLeaveAll(t){for(const[room,r]of fishRooms){if(r.members.has(t)||r.invited.has(t))fishLeave(t,room)}}

function chInit(){const b=Array(64).fill(null);const back=['r','n','b','q','k','b','n','r'];for(let i=0;i<8;i++){b[i]={t:back[i],c:'b'};b[8+i]={t:'p',c:'b'};b[48+i]={t:'p',c:'w'};b[56+i]={t:back[i],c:'w'}}return{b,turn:'w',cr:{wk:1,wq:1,bk:1,bq:1},ep:-1,hidden:[],over:null,last:null,n:0,taint:0}}
function seatInfo(seat){if(!seat)return null;const a=accByToken(seat.token);return{nick:seat.nick,skin:(a&&a.skin)||'classic'}}
function chPlayers(r){return{w:seatInfo(r.p.w),b:seatInfo(r.p.b)}}
function chIsMember(r,t){return(r.p.w&&r.p.w.token===t)||(r.p.b&&r.p.b.token===t)}
function chSideOf(r,t){return r.p.w&&r.p.w.token===t?'w':(r.p.b&&r.p.b.token===t?'b':null)}
function chSync(room,exceptToken){const r=chessRooms.get(room);if(!r)return;const msg={t:'chess-state',room,st:r.st,players:chPlayers(r)};for(const seat of[r.p.w,r.p.b]){if(!seat||seat.token===exceptToken)continue;const ws=tokenWs.get(seat.token);if(ws)send(ws,msg)}}
function chLeave(t,room){const r=chessRooms.get(room);if(!r)return;let left=false;if(r.p.w&&r.p.w.token===t){r.p.w=null;left=true}if(r.p.b&&r.p.b.token===t){r.p.b=null;left=true}r.invited.delete(t);if(!r.p.w&&!r.p.b){chessRooms.delete(room);return}if(left){for(const seat of[r.p.w,r.p.b]){if(!seat)continue;const ws=tokenWs.get(seat.token);if(ws)send(ws,{t:'chess-left',room})}chSync(room)}}
function chLeaveAll(t){for(const[room,r]of chessRooms){if(chIsMember(r,t)||r.invited.has(t))chLeave(t,room)}}

function drop(ws){const c=clients.get(ws);if(!c)return;clients.delete(ws);if(!c.nick)return;if(tokenWs.get(c.token)===ws)tokenWs.delete(c.token);fishLeaveAll(c.token);chLeaveAll(c.token);bcast({t:'typing',chat:'orb',nick:c.nick,on:false});const prev=leaves.get(c.token);if(prev)clearTimeout(prev.timer);const nick=c.nick,token=c.token;const timer=setTimeout(()=>{leaves.delete(token);event('leave',nick)},6000);leaves.set(c.token,{timer,nick})}

const server=http.createServer((req,res)=>{const url=(req.url||'/').split('?')[0];
if(url==='/'||url==='/index.html'){fs.readFile(INDEX,(err,data)=>{if(err){res.writeHead(500,{'Content-Type':'text/plain; charset=utf-8'});res.end('index.html не найден');return}res.writeHead(200,{'Content-Type':'text/html; charset=utf-8','Cache-Control':'no-store'});res.end(data)});return}
if(url==='/healthz'){let q=0;for(const a of queue.values())q+=a.length;res.writeHead(200,{'Content-Type':'application/json'});res.end(JSON.stringify({ok:true,v:'0.60',online:tokenWs.size,accounts:Object.keys(state.accounts).length,chessRooms:chessRooms.size,dashOpen:state.dash.length,dms:Object.keys(state.dms).length,queued:q,uptime:Math.round(process.uptime())}));return}
if(url==='/favicon.ico'){res.writeHead(204);res.end();return}
res.writeHead(404,{'Content-Type':'text/plain; charset=utf-8'});res.end('404')});

const wss=new WebSocketServer({server,path:'/ws',maxPayload:96*1024});
wss.on('connection',ws=>{
const pair=HC.gen();
clients.set(ws,{nick:null,username:null,id:null,token:null,admin:false,alive:true,buckets:10,refill:Date.now(),pair,key:null,chal:null,captchaOk:false});
send(ws,{t:'hello',pk:HC.b64(pair.pk)});
ws.on('pong',()=>{const c=clients.get(ws);if(c)c.alive=true});
ws.on('error',()=>{});
ws.on('close',()=>{const c=clients.get(ws);const had=c&&c.nick;drop(ws);if(had)syncAll()});
ws.on('message',buf=>{
let d;try{d=JSON.parse(buf.toString())}catch(e){return}
const c=clients.get(ws);if(!c||!d)return;
if(!c.key){if(d.t==='hs'&&typeof d.pk==='string'){try{c.key=HC.shared(c.pair.sk,HC.ub64(d.pk),'hc-s')}catch(e){try{ws.close()}catch(x){}}}return}
d=recv(c,d);if(!d||typeof d.t!=='string')return;

if(d.t==='captcha-pass'){
 if(!c.chal||c.chal.id!==d.cid){send(ws,{t:'captcha-fail'});return}
 const el=Date.now()-c.chal.at;
 if(el<600||el>120000){send(ws,{t:'captcha-fail'});return}
 c.captchaOk=true;c.chal=null;send(ws,{t:'captcha-ok'});return}
if(d.t==='captcha-req'){issueCaptcha(ws,c,'manual');return}

if(d.t==='setup'){
const pw=typeof d.password==='string'?d.password:'';
const nick=typeof d.nick==='string'?d.nick.trim().replace(/\s+/g,' '):'';
const username=typeof d.username==='string'?d.username.trim().replace(/^@/,'').replace(/\s+/g,''):'';
const token=typeof d.token==='string'&&/^[\w-]{8,64}$/.test(d.token)?d.token:null;
if(!token||!NICK_RE.test(nick)||(username&&!UNAME_RE.test(username))||pw.length<4||pw.length>100||typeof d.pub!=='string'||!d.priv){send(ws,{t:'err',code:'bad-setup'});return}
if(state.byToken[token]){send(ws,{t:'err',code:'already-setup'});return}
const handle=(username||nick).toLowerCase();
if(state.accounts[handle]){send(ws,{t:'err',code:'handle-taken'});return}
if(username&&state.accounts[nick.toLowerCase()]&&state.accounts[nick.toLowerCase()].username){send(ws,{t:'err',code:'handle-taken'});return}
if(!state.verified[token]&&!c.captchaOk){issueCaptcha(ws,c,'first');return}
const salt=nodeCrypto.randomBytes(16).toString('hex');
const acc={hash:hashPw(pw,salt),salt,token,nick,username,avatar:typeof d.avatar==='string'?d.avatar.slice(0,8):'',desc:typeof d.desc==='string'?d.desc.slice(0,140):'',pub:d.pub,priv:d.priv,invites:[],tags:[],skins:['classic'],skin:'classic',created:Date.now()};
state.accounts[handle]=acc;state.byToken[token]=handle;delete state.users[token];
state.verified[token]=Date.now();fails.delete(handle);save();
log('register: '+handle);
doJoin(ws,c,acc,token,nick,username);return}

if(d.t==='join'){
if(c.nick)return;
const nick=typeof d.nick==='string'?d.nick.trim().replace(/\s+/g,' '):'';
const username=typeof d.username==='string'?d.username.trim().replace(/^@/,'').replace(/\s+/g,''):'';
const token=typeof d.token==='string'&&/^[\w-]{8,64}$/.test(d.token)?d.token:null;
const pw=typeof d.password==='string'?d.password:'';
const loginMode=d.mode==='login';
if(!NICK_RE.test(nick)||(username&&!UNAME_RE.test(username))){send(ws,{t:'err',code:'bad-nick'});return}
if(!loginMode&&token&&state.byToken[token]){
 const acc=accByToken(token);
 if((!state.verified[token]||burstCheck(token))&&!c.captchaOk){issueCaptcha(ws,c,state.verified[token]?'suspicion':'first');return}
 doJoin(ws,c,acc,token,acc.nick,acc.username||'');return}
const handle=(username||nick).toLowerCase();
const acc=state.accounts[handle];
if(acc){
 const f=fails.get(handle)||0;
 if((!state.verified[acc.token]||f>=3||burstCheck(acc.token))&&!c.captchaOk){issueCaptcha(ws,c,f>=3?'suspicion':'first');return}
 if(!pw){send(ws,{t:'need-password',handle});return}
 if(!verifyPw(pw,acc)){fails.set(handle,f+1);send(ws,{t:'err',code:'bad-password'});return}
 fails.delete(handle);
 doJoin(ws,c,acc,acc.token,acc.nick,acc.username||'');return}
if(loginMode){send(ws,{t:'err',code:'no-account'});return}
const legacy=!!(token&&state.users[token]);
if(legacy&&token&&!state.verified[token]&&!c.captchaOk){issueCaptcha(ws,c,'first');return}
send(ws,{t:'setup-required',legacy,havePw:pw.length>=4});return}

if(!c.nick)return;
function rate(){const now=Date.now();c.buckets=Math.min(10,c.buckets+(now-c.refill)/700);c.refill=now;if(c.buckets<1){send(ws,{t:'err',code:'rate'});return false}c.buckets-=1;return true}
function blocked(chat){const r=restrAt(chat,c.token);if(r){send(ws,{t:'err',code:r.type==='ban'?'banned':'muted',chat,until:r.until,reason:r.reason||''});return true}return false}

if(d.t==='dir'){send(ws,{t:'dir',list:directory()});return}

if(d.t==='skin-buy'||d.t==='skin-equip'){
const acc=accByToken(c.token);if(!acc)return;
const id=String(d.id||'');
if(!SKINS.hasOwnProperty(id)){send(ws,{t:'cmd-err',text:'Нет такого скина'});return}
acc.skins=acc.skins||['classic'];
if(d.t==='skin-buy'&&!acc.skins.includes(id))acc.skins.push(id);
if(!acc.skins.includes(id)){send(ws,{t:'cmd-err',text:'Сначала купи скин'});return}
acc.skin=id;save();
send(ws,{t:'skin-ok',skins:acc.skins,skin:acc.skin,bought:d.t==='skin-buy'?id:null});
for(const[room,r]of chessRooms){if(chIsMember(r,c.token))chSync(room)}
return}

if(d.t==='dash'){
const a=d.a;
if(a==='list'){send(ws,dashListFor(c.token));return}
if(a==='pub'){
 const lv=validLevel(d.level);
 if(!lv){send(ws,{t:'cmd-err',text:'Уровень битый: имя 2–24, длина 24–600, до 500 объектов, без дублей клеток'});return}
 if(state.dash.some(l=>l.token===c.token)){send(ws,{t:'cmd-err',text:'С аккаунта можно опубликовать только 1 уровень. Сними старый.'});return}
 if(state.dash.length>=DASH_MAX){send(ws,{t:'cmd-err',text:'Открытых уровней уже '+DASH_MAX+' — мест нет'});return}
 const rec={id:uid(5),token:c.token,handle:handleOf(accByToken(c.token)||{}),nick:c.nick,level:lv,ts:Date.now()};
 state.dash.push(rec);save();dashBroadcast();
 send(ws,{t:'cmd-ok',text:'«'+lv.name+'» опубликован ('+state.dash.length+'/'+DASH_MAX+')'});
 log('dash pub '+rec.id+' by '+c.nick);return}
if(a==='unpub'){
 const i=state.dash.findIndex(l=>l.token===c.token);
 if(i<0){send(ws,{t:'cmd-err',text:'У тебя нет опубликованного уровня'});return}
 const nm=state.dash[i].level.name;state.dash.splice(i,1);save();dashBroadcast();
 send(ws,{t:'cmd-ok',text:'«'+nm+'» снят с публикации'});return}
if(a==='share'){
 const lv=validLevel(d.level);
 if(!lv){send(ws,{t:'cmd-err',text:'JSON уровня битый'});return}
 const tt=tokenByHandle(d.to);
 if(!tt){send(ws,{t:'cmd-err',text:'Не нашёл пользователя'});return}
 if(tt===c.token){send(ws,{t:'cmd-err',text:'Себе отправлять нельзя'});return}
 const tw=tokenWs.get(tt);
 if(!tw){send(ws,{t:'cmd-err',text:'Друг сейчас офлайн'});return}
 send(tw,{t:'dash-level',fromNick:c.nick,level:lv});
 send(ws,{t:'cmd-ok',text:'«'+lv.name+'» отправлен · '+String(d.to)});return}
return}

if(d.t==='fish'){
 const a=d.a;
 if(a==='open'){
  let room=d.room&&fishRooms.get(d.room);
  if(!room||!room.members.has(c.token)){const id=uid(5);room={id,host:c.token,members:new Set([c.token]),invited:new Set()};fishRooms.set(id,room)}
  send(ws,{t:'fish-room',room:room.id,members:[...room.members].map(fishMember)});fishSync(room.id);return}
 if(a==='invite'){
  const r=fishRooms.get(d.room);if(!r||!r.members.has(c.token))return;
  if(r.members.size>=4){send(ws,{t:'cmd-err',text:'На причале максимум 4 рыбака'});return}
  const tt=tokenByHandle(d.to);if(!tt){send(ws,{t:'cmd-err',text:'Не нашёл пользователя'});return}
  if(r.members.has(tt)){send(ws,{t:'cmd-err',text:'Уже на причале'});return}
  const tw=tokenWs.get(tt);if(!tw){send(ws,{t:'cmd-err',text:'Друг сейчас офлайн'});return}
  r.invited.add(tt);send(tw,{t:'fish-invite',room:r.id,fromNick:c.nick});
  send(ws,{t:'cmd-ok',text:'Приглашение отправлено · '+d.to});return}
 if(a==='accept'){
  const r=fishRooms.get(d.room);
  if(!r||(!r.invited.has(c.token)&&!r.members.has(c.token))){send(ws,{t:'cmd-err',text:'Приглашение устарело'});return}
  if(r.members.size>=4&&!r.members.has(c.token)){send(ws,{t:'cmd-err',text:'Причал заполнен'});return}
  r.invited.delete(c.token);r.members.add(c.token);
  send(ws,{t:'fish-room',room:r.id,members:[...r.members].map(fishMember)});fishSync(r.id);return}
 if(a==='decline'){const r=fishRooms.get(d.room);if(r)r.invited.delete(c.token);return}
 if(a==='leave'){fishLeave(c.token,d.room);return}
 if(a==='state'||a==='catch'){
  const r=fishRooms.get(d.room);if(!r||!r.members.has(c.token))return;
  const me=fishMember(c.token);
  const msg=a==='state'?{t:'fish-state',room:r.id,handle:me.handle,st:String(d.st||'').slice(0,12)}:{t:'fish-catch',room:r.id,handle:me.handle,nick:me.nick,fish:String(d.fish||'').slice(0,24),w:Number(d.w)||0,rar:String(d.rar||'').slice(0,10)};
  for(const t of r.members){if(t===c.token)continue;const tw=tokenWs.get(t);if(tw)send(tw,msg)}
  return}
 return}

if(d.t==='chess'){
 const a=d.a;const me={token:c.token,nick:c.nick};
 if(a==='open'){
  let r=d.room&&chessRooms.get(d.room);
  if(!r||!chIsMember(r,c.token)){const id=uid(5);r={id,p:{w:me,b:null},st:chInit(),invited:new Set(),checkAt:0,created:Date.now()};chessRooms.set(id,r)}
  send(ws,{t:'chess-room',room:r.id,side:chSideOf(r,c.token),st:r.st,players:chPlayers(r)});
  chSync(r.id);return}
 if(a==='invite'){
  const r=chessRooms.get(d.room);if(!r||!chIsMember(r,c.token))return;
  if(r.p.b&&r.p.w){send(ws,{t:'cmd-err',text:'В партии уже двое'});return}
  const tt=tokenByHandle(d.to);if(!tt){send(ws,{t:'cmd-err',text:'Не нашёл пользователя'});return}
  if(chIsMember(r,tt)){send(ws,{t:'cmd-err',text:'Уже в партии'});return}
  const tw=tokenWs.get(tt);if(!tw){send(ws,{t:'cmd-err',text:'Друг сейчас офлайн'});return}
  r.invited.add(tt);send(tw,{t:'chess-invite',room:r.id,fromNick:c.nick});
  send(ws,{t:'cmd-ok',text:'Приглашение отправлено · '+d.to});return}
 if(a==='accept'){
  const r=chessRooms.get(d.room);
  if(!r||(!r.invited.has(c.token)&&!chIsMember(r,c.token))){send(ws,{t:'cmd-err',text:'Приглашение устарело'});return}
  if(!r.p.b)r.p.b=me;else if(!r.p.w)r.p.w=me;
  r.invited.delete(c.token);
  send(ws,{t:'chess-room',room:r.id,side:chSideOf(r,c.token),st:r.st,players:chPlayers(r)});
  chSync(r.id);return}
 if(a==='decline'){const r=chessRooms.get(d.room);if(r)r.invited.delete(c.token);return}
 if(a==='leave'){chLeave(c.token,d.room);return}
 if(a==='sync'){
  const r=chessRooms.get(d.room);if(!r||!chIsMember(r,c.token))return;
  const st=d.st;if(!st||!Array.isArray(st.b)||st.b.length!==64)return;
  r.st=st;chSync(r.id,c.token);return}
 if(a==='admin'){
  const r=chessRooms.get(d.room);if(!r||!c.admin||!chIsMember(r,c.token))return;
  if(d.op==='check'){
   if(Date.now()-r.checkAt<4000){send(ws,{t:'cmd-err',text:'Проверка уже отправлена — подожди пару секунд'});return}
   r.checkAt=Date.now();
   for(const seat of[r.p.w,r.p.b]){if(!seat||seat.token===c.token)continue;const tw=tokenWs.get(seat.token);if(tw)send(tw,{t:'chess-botcheck',room:r.id})}
   send(ws,{t:'cmd-ok',text:'Проверка отправлена сопернику'});
  }
  return}
 if(a==='resign'){
  const r=chessRooms.get(d.room);if(!r||!chIsMember(r,c.token)||r.st.over)return;
  const side=chSideOf(r,c.token);
  r.st.over={winner:side==='w'?'b':'w',reason:'resign'};
  chSync(r.id);return}
 if(a==='rematch'){
  const r=chessRooms.get(d.room);if(!r||!chIsMember(r,c.token))return;
  r.st=chInit();chSync(r.id);return}
 return}

if(d.t==='cmd'){
const chat=typeof d.chat==='string'?d.chat:'orb';
const raw=typeof d.cmd==='string'?d.cmd.trim():'';
const tm2=raw.match(/^\/(tag|untag)\b\s*([\s\S]*)$/i);
if(tm2){
if(!c.admin){send(ws,{t:'cmd-err',text:'Команда только для @HELM77ZX'});return}
const cmd=tm2[1].toLowerCase();
let rest=(tm2[2]||'').trim();
let target=null;
const tmm=rest.match(/^@([A-Za-z0-9_]+)\s*/);
if(tmm){target=tmm[1].toLowerCase();rest=rest.slice(tmm[0].length).trim()}
let color=null,ms=0,name='';
if(cmd==='tag'){
const pm=rest.match(/^(?:"([^"]{1,16})"|'([^']{1,16})'|«([^»]{1,16})»|(\S{1,16}))\s*(?:(#(?:[0-9a-fA-F]{6}|[0-9a-fA-F]{3}))\s*((?:\d+[smhdwy])+)?)?\s*((?:\d+[smhdwy])+)?\s*(#(?:[0-9a-fA-F]{6}|[0-9a-fA-F]{3}))?\s*$/);
if(!pm){send(ws,{t:'cmd-err',text:'Формат: /tag "имя" #HEX 1d · время необязательно'});return}
name=(pm[1]||pm[2]||pm[3]||pm[4]||'').trim();
const hx=pm[5]||pm[8];const dur=pm[6]||pm[7];
if(!hx){send(ws,{t:'cmd-err',text:'Укажи цвет: #A52A2A'});return}
color=hx.length===4?'#'+hx[1]+hx[1]+hx[2]+hx[2]+hx[3]+hx[3]:hx;
color=color.toUpperCase();
if(dur){for(const p of dur.matchAll(/(\d+)([smhdwy])/gi))ms+=parseInt(p[1],10)*UNIT[p[2].toLowerCase()]}
if(ms>10*UNIT.y){send(ws,{t:'cmd-err',text:'Время до 10y'});return}
}else{
rest=rest.replace(/#(?:[0-9a-fA-F]{6}|[0-9a-fA-F]{3})\b/g,'').replace(/\b(?:\d+[smhdwy])+\b/gi,'').trim();
const pm=rest.match(/^(?:"([^"]{1,16})"|'([^']{1,16})'|(\S{1,16}))\s*$/);
if(!pm){send(ws,{t:'cmd-err',text:'Формат: /untag "имя"'});return}
name=(pm[1]||pm[2]||pm[3]||'').trim();
}
name=name.replace(/[<>]/g,'').replace(/\s+/g,' ').trim();
if(!name||name.length>16){send(ws,{t:'cmd-err',text:'Имя тэга: 1–16 символов'});return}
let tt=target?tokenByHandle(target):null;
if(!tt&&chat.indexOf('dm:')===0){const pr=state.dms[chat.slice(3)];if(pr&&pr.tokens.includes(c.token))tt=peerOf(pr,c.token)}
if(!tt){send(ws,{t:'cmd-err',text:target?'Не нашёл @'+target:'Укажи @юзер (в ЛС можно без него)'});return}
const ta=accByToken(tt);if(!ta){send(ws,{t:'cmd-err',text:'Аккаунт не найден'});return}
if(cmd==='tag'&&(ta.username||'').toLowerCase()===ADMIN_UN&&tt!==c.token){send(ws,{t:'cmd-err',text:'Этот аккаунт защищён'});return}
const label='@'+(ta.username||ta.nick);
ta.tags=ta.tags||[];
if(cmd==='untag'){
const before=ta.tags.length;
ta.tags=ta.tags.filter(t=>t.name.toLowerCase()!==name.toLowerCase());
if(ta.tags.length===before){send(ws,{t:'cmd-err',text:'Тэг «'+name+'» не найден'});return}
save();syncAll();
const tws=tokenWs.get(tt);if(tws)send(tws,{t:'tagged',on:false,tag:{name},by:c.nick});
send(ws,{t:'cmd-ok',text:'Тэг «'+name+'» снят · '+label});return}
ta.tags=ta.tags.filter(t=>t.name.toLowerCase()!==name.toLowerCase());
const tag={name,color,until:ms?Date.now()+ms:0,by:c.nick};
ta.tags.push(tag);save();syncAll();
const tws=tokenWs.get(tt);if(tws)send(tws,{t:'tagged',on:true,tag,by:c.nick});
send(ws,{t:'cmd-ok',text:'Тэг ['+name+'] · '+label+' · '+color+(ms?' · '+fmtMs(ms):' · навсегда')});
return}
if(!c.admin){send(ws,{t:'cmd-err',text:'Команды недоступны'});return}
const m=raw.match(/^\/(ban|fik|unban|unfik)\b\s*([\s\S]*)$/i);
if(!m){send(ws,{t:'cmd-err',text:'Команды: /ban 1h "причина" · /fik 30m · /unban · /unfik · /tag'});return}
const cmd=m[1].toLowerCase();let rest=(m[2]||'').trim();
let target=null;
const tm=rest.match(/^@([A-Za-z0-9_]+)\s*/);
if(tm){target=tm[1].toLowerCase();rest=rest.slice(tm[0].length).trim()}
let ms=0;
if(cmd==='ban'||cmd==='fik'){
const dm=rest.match(/^((?:\d+[smhdwy])+)\b\s*/i);
if(!dm){send(ws,{t:'cmd-err',text:'Укажи время: 30s · 10m · 1h · 2d · 1w · 1y (можно 1h30m)'});return}
for(const p of dm[1].matchAll(/(\d+)([smhdwy])/gi))ms+=parseInt(p[1],10)*UNIT[p[2].toLowerCase()];
rest=rest.slice(dm[0].length).trim();
if(!ms||ms>10*UNIT.y){send(ws,{t:'cmd-err',text:'Время от 1s до 10y'});return}
}
let reason=rest.trim();
if((reason[0]==='"'&&reason.endsWith('"'))||(reason[0]==='«'&&reason.endsWith('»'))||(reason[0]==="'"&&reason.endsWith("'")))reason=reason.slice(1,-1).trim();
let tt=target?tokenByHandle(target):null;
if(!tt&&chat.indexOf('dm:')===0){const pr=state.dms[chat.slice(3)];if(pr&&pr.tokens.includes(c.token))tt=peerOf(pr,c.token)}
if(!tt){send(ws,{t:'cmd-err',text:target?'Не нашёл @'+target:'Укажи @юзер (в ЛС можно без него)'});return}
if(tt===c.token){send(ws,{t:'cmd-err',text:'Нельзя применить к себе'});return}
const ta=accByToken(tt);
if(ta&&(ta.username||'').toLowerCase()===ADMIN_UN){send(ws,{t:'cmd-err',text:'Этот аккаунт защищён'});return}
const label=ta?('@'+(ta.username||ta.nick)):'пользователь';
state.restrictions[chat]=state.restrictions[chat]||{};
if(cmd==='unban'||cmd==='unfik'){
const cur=state.restrictions[chat][tt];
if(!cur||(cmd==='unban'&&cur.type!=='ban')||(cmd==='unfik'&&cur.type!=='fik')){send(ws,{t:'cmd-err',text:'Нет активного '+(cmd==='unban'?'бана':'мута')});return}
delete state.restrictions[chat][tt];save();notifyRestr(chat,tt);
send(ws,{t:'cmd-ok',text:(cmd==='unban'?'Бан снят':'Мут снят')+' · '+label});return}
state.restrictions[chat][tt]={type:cmd,until:Date.now()+ms,reason,by:c.nick};
save();notifyRestr(chat,tt);
send(ws,{t:'cmd-ok',text:(cmd==='ban'?'Бан':'Мут')+' · '+label+' · '+fmtMs(ms)+(reason?' · «'+reason+'»':'')});
return}

if(d.t==='profile'){
const acc=accByToken(c.token);if(!acc)return;
const nick=typeof d.nick==='string'?d.nick.trim().replace(/\s+/g,' '):acc.nick;
const username=typeof d.username==='string'?d.username.trim().replace(/^@/,'').replace(/\s+/g,''):(acc.username||'');
if(!NICK_RE.test(nick)||(username&&!UNAME_RE.test(username))){send(ws,{t:'err',code:'bad-nick'});return}
const nh=(username||nick).toLowerCase(),oh=handleOf(acc);
if(nh!==oh&&state.accounts[nh]){send(ws,{t:'err',code:'handle-taken'});return}
acc.nick=nick;acc.username=username;acc.avatar=typeof d.avatar==='string'?d.avatar.slice(0,8):'';acc.desc=typeof d.desc==='string'?d.desc.slice(0,140):'';
if(nh!==oh){delete state.accounts[oh];state.accounts[nh]=acc;state.byToken[c.token]=nh}
c.nick=nick;c.username=username;c.admin=(username||'').toLowerCase()===ADMIN_UN;save();syncAll();
send(ws,{t:'profile-ok',you:youPayload(c,acc)});return}

if(d.t==='msg'){
const chat=typeof d.chat==='string'?d.chat:'';
if(blocked(chat))return;
const hasEnc=d.enc&&typeof d.enc.i==='string'&&typeof d.enc.c==='string';
const text=typeof d.text==='string'?d.text.replace(/\s+$/,''):'';
if(!hasEnc&&(!text||text.length>MAX)){send(ws,{t:'err',code:'bad-text'});return}
if(hasEnc&&d.enc.c.length>8000){send(ws,{t:'err',code:'bad-text'});return}
if(!rate())return;
const acc=accByToken(c.token)||{};
const base={t:'msg',id:uid(8),nonce:typeof d.nonce==='string'?d.nonce.slice(0,40):null,from:{id:c.id,nick:c.nick,username:c.username||'',avatar:acc.avatar||'',pub:acc.pub||null,tags:tagsFor(acc)},ts:Date.now(),chat};
if(hasEnc)base.enc=d.enc;else base.text=text;
deliver(chat,{t:'typing',chat,nick:c.nick,on:false},c.token);
route(base,chat,c.token,true);return}

if(d.t==='msg-edit'){
const chat=typeof d.chat==='string'?d.chat:'';const id=typeof d.id==='string'?d.id:'';
if(blocked(chat))return;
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
if(restrAt(chat,c.token))return;
deliver(chat,{t:'typing',chat,nick:c.nick,on:!!d.on},c.token);return}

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
const kind=d.kind==='group'?'group':'channel';
if(name.length<2||name.length>32){send(ws,{t:'err',code:'bad-name'});return}
if(Object.values(state.channels).some(x=>x.name.toLowerCase()===name.toLowerCase()&&kindOf(x)===kind)){send(ws,{t:'err',code:'ch-taken'});return}
const id=uid(5);state.channels[id]={id,name,kind,owner:c.token,subs:[c.token],pending:[],approval:false,created:Date.now()};
save();syncAll();send(ws,{t:'ch-open',id});return}
if(d.t==='ch-sub'){
const ch=state.channels[d.id];if(!ch)return;
if(ch.subs.includes(c.token)){send(ws,{t:'ch-open',id:ch.id});return}
if(ch.approval){
if(!ch.pending.includes(c.token)){ch.pending.push(c.token);save();
const ow=tokenWs.get(ch.owner);if(ow)send(ow,{t:'ch-pending',id:ch.id,name:ch.name,nick:c.nick,username:c.username||''});
syncAll()}
send(ws,{t:'ch-pending-ack',name:ch.name});return}
ch.subs.push(c.token);save();syncAll();send(ws,{t:'ch-open',id:ch.id});return}
if(d.t==='ch-unsub'){
const ch=state.channels[d.id];if(!ch)return;
if(ch.owner===c.token){send(ws,{t:'err',code:'owner-cant-unsub'});return}
ch.subs=ch.subs.filter(x=>x!==c.token);ch.pending=ch.pending.filter(x=>x!==c.token);save();syncAll();return}
if(d.t==='ch-del'){
const ch=state.channels[d.id];if(!ch||ch.owner!==c.token)return;
delete state.channels[d.id];save();bcast({t:'ch-removed',id:d.id,name:ch.name});syncAll();return}
if(d.t==='ch-cfg'){
const ch=state.channels[d.id];if(!ch||ch.owner!==c.token)return;
ch.approval=!!d.approval;save();syncAll();
send(ws,{t:'cmd-ok',text:ch.approval?'Вход по одобрению включён':'Вход свободный'});return}
if(d.t==='ch-invite'){
const ch=state.channels[d.id];if(!ch||ch.owner!==c.token)return;
const tt=tokenByHandle(d.handle);
if(!tt){send(ws,{t:'cmd-err',text:'Не нашёл пользователя'});return}
if(ch.subs.includes(tt)){send(ws,{t:'cmd-err',text:'Уже участник'});return}
const ta=accByToken(tt);if(!ta)return;
if(!ta.invites)ta.invites=[];
if(!ta.invites.some(x=>x.id===ch.id)){ta.invites.push({id:ch.id,ts:Date.now(),fromNick:c.nick});save()}
const tw=tokenWs.get(tt);
if(tw)send(tw,{t:'invite',id:ch.id,name:ch.name,kind:kindOf(ch),fromNick:c.nick});
send(ws,{t:'cmd-ok',text:'Приглашение отправлено · '+ta.nick});return}
if(d.t==='ch-accept'){
const ch=state.channels[d.id];const acc=accByToken(c.token);if(!acc)return;
acc.invites=(acc.invites||[]).filter(x=>x.id!==d.id);
if(ch){if(!ch.subs.includes(c.token))ch.subs.push(c.token);ch.pending=ch.pending.filter(x=>x!==c.token);save();syncAll();send(ws,{t:'ch-open',id:ch.id})}
else save();return}
if(d.t==='ch-decline'){
const acc=accByToken(c.token);if(!acc)return;
acc.invites=(acc.invites||[]).filter(x=>x.id!==d.id);save();return}
if(d.t==='ch-approve'||d.t==='ch-reject'){
const ch=state.channels[d.id];if(!ch||ch.owner!==c.token)return;
const tt=tokenByHandle(d.handle);if(!tt)return;
ch.pending=ch.pending.filter(x=>x!==tt);
if(d.t==='ch-approve'){if(!ch.subs.includes(tt))ch.subs.push(tt);const tw=tokenWs.get(tt);if(tw)send(tw,{t:'ch-approved',id:ch.id,name:ch.name})}
else{const tw=tokenWs.get(tt);if(tw)send(tw,{t:'ch-rejected',name:ch.name})}
save();syncAll();return}
if(d.t==='ch-kick'){
const ch=state.channels[d.id];if(!ch||ch.owner!==c.token)return;
const tt=tokenByHandle(d.handle);if(!tt||tt===ch.owner)return;
ch.subs=ch.subs.filter(x=>x!==tt);save();
const tw=tokenWs.get(tt);if(tw)send(tw,{t:'ch-kicked',id:ch.id,name:ch.name});
syncAll();return}
});
});

function fmtMs(ms){
const u=[['y',UNIT.y],['w',UNIT.w],['d',UNIT.d],['h',UNIT.h],['m',UNIT.m],['s',UNIT.s]];
let out=[],left=ms;
for(const[k,v]of u){const n=Math.floor(left/v);if(n){out.push(n+k);left-=n*v}}
return out.join(' ')||'0s';
}
function doJoin(ws,c,acc,token,nick,username){
for(const[ows,oc]of clients){if(ows!==ws&&oc.token===token){drop(ows);try{ows.close(4000,'replaced')}catch(e){}break}}
let silent=false;const p=leaves.get(token);
if(p){clearTimeout(p.timer);leaves.delete(token);if(p.nick===nick)silent=true;else event('leave',p.nick)}
c.id=uid(6);c.nick=nick;c.username=username;c.token=token;c.admin=(username||'').toLowerCase()===ADMIN_UN;c.buckets=10;c.refill=Date.now();
tokenWs.set(token,ws);
state.verified[token]=Date.now();save();
const hist={};for(const d of Object.values(state.dms))if(d.tokens.includes(token)&&state.dmTail[d.id])hist[d.id]=state.dmTail[d.id];
const joined={t:'joined',token,you:youPayload(c,acc),users:usersFor(token),dms:dmsFor(token),channels:channelsFor(token),restr:restrFor(token),hist};
if(acc.pub)joined.keyBackup={pub:acc.pub,priv:acc.priv};
send(ws,joined);
const inv=(acc.invites||[]).map(x=>{const ch=state.channels[x.id];return ch?{id:ch.id,name:ch.name,kind:kindOf(ch),fromNick:x.fromNick}:null}).filter(Boolean);
if(inv.length)send(ws,{t:'invites',list:inv});
const q=queue.get(token);if(q&&q.length){queue.delete(token);for(const m of q)send(ws,m)}
if(!silent)event('join',nick);
syncAll();log('join: '+nick+(username?' @'+username:'')+(c.admin?' [owner]':'')+' (online: '+tokenWs.size+')')}

function route(base,chat,senderToken,isMsg){
if(chat==='orb'){deliver(chat,base);return}
if(chat.indexOf('dm:')===0){
const pr=state.dms[chat.slice(3)];
if(!pr||!pr.tokens.includes(senderToken)){send(tokenWs.get(senderToken),{t:'err',code:'no-dm'});return}
if(isMsg)tailPush(chat,base);
const pt=peerOf(pr,senderToken),pw=tokenWs.get(pt);
const pb=restrAt(chat,pt);
const peerBlocked=pb&&pb.type==='ban';
if(pw&&!peerBlocked){send(pw,Object.assign({},base,{dl:true}));send(tokenWs.get(senderToken),Object.assign({},base,{dl:true}))}
else if(isMsg){let q=queue.get(pt);if(!q){q=[];queue.set(pt,q)}q.push(Object.assign({},base,{dl:true}));if(q.length>QCAP)q.shift();send(tokenWs.get(senderToken),Object.assign({},base,{dl:false}))}
else send(tokenWs.get(senderToken),Object.assign({},base,{dl:true}));
return}
if(chat.indexOf('ch:')===0){
const ch=state.channels[chat.slice(3)];if(!ch)return;
if(isMsg){
if(kindOf(ch)==='group'){if(!ch.subs.includes(senderToken)){send(tokenWs.get(senderToken),{t:'err',code:'not-member'});return}}
else if(ch.owner!==senderToken){send(tokenWs.get(senderToken),{t:'err',code:'not-owner'});return}
}
deliver(chat,Object.assign({},base,{dl:true}));
return}}

const hb=setInterval(()=>{for(const[ws,c]of clients){if(!c.alive){try{ws.terminate()}catch(e){}continue}c.alive=false;try{ws.ping()}catch(e){}}bcast({t:'hb',ts:Date.now()})},25000);
const rex=setInterval(()=>{
const now=Date.now();let changed=false;
for(const chat in state.restrictions){
for(const t in state.restrictions[chat]){
const r=state.restrictions[chat][t];
if(r.until<=now){delete state.restrictions[chat][t];notifyRestr(chat,t);changed=true}
}
if(!Object.keys(state.restrictions[chat]).length)delete state.restrictions[chat];
}
for(const a of Object.values(state.accounts)){
if(!a.tags||!a.tags.length)continue;
const before=a.tags.length;
a.tags=a.tags.filter(t=>!t.until||t.until>now);
if(a.tags.length!==before)changed=true;
}
for(const[id,r]of fishRooms){for(const t of[...r.invited]){if(!tokenWs.has(t))r.invited.delete(t)}if(!r.members.size)fishRooms.delete(id)}
for(const[id,r]of chessRooms){for(const t of[...r.invited]){if(!tokenWs.has(t))r.invited.delete(t)}if((!r.p.w&&!r.p.b)||now-r.created>7200000)chessRooms.delete(id)}
if(changed){save();syncAll()}
},5000);
server.listen(PORT,()=>log('Helm7Caht v0.60 → http://0.0.0.0:'+PORT));
function shutdown(){clearInterval(hb);clearInterval(rex);for(const p of leaves.values())clearTimeout(p.timer);for(const r of reqs.values())clearTimeout(r.timer);saveNow();for(const ws of clients.keys()){try{ws.close(1001,'shutdown')}catch(e){}}server.close(()=>process.exit(0));setTimeout(()=>process.exit(0),1500)}
process.on('SIGINT',shutdown);process.on('SIGTERM',shutdown);
