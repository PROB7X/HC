/* Helm7Caht v4.0 — relay-only. Без админок. Профили + реакции. */
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = Number(process.env.PORT) || 3434;
const INDEX = path.join(__dirname, 'index.html');
const STATE_FILE = path.join(__dirname, 'state.json');
const NICK_RE = /^[A-Za-zА-Яа-яЁё0-9_\-. ]{2,24}$/;
const UNAME_RE = /^[A-Za-z0-9_]{3,20}$/;
const MAX = 1500, QCAP = 300;

let state = { users: {}, usernames: {}, profiles: {}, channels: {}, dms: {} };
try {
  const s = JSON.parse(fs.readFileSync(STATE_FILE, 'utf8'));
  if (s && typeof s === 'object') state = { users: s.users || {}, usernames: s.usernames || {}, profiles: s.profiles || {}, channels: s.channels || {}, dms: s.dms || {} };
} catch (e) {}
let saveT = null;
function save(){ clearTimeout(saveT); saveT = setTimeout(saveNow, 400) }
function saveNow(){ clearTimeout(saveT); try { fs.writeFileSync(STATE_FILE, JSON.stringify(state)) } catch (e) { log('save error:', e.message) } }

const clients = new Map();
const tokenWs = new Map();
const leaves = new Map();
const reqs = new Map();
const queue = new Map();

const uid = (n = 8) => crypto.randomBytes(n).toString('hex');
const hue = s => { let h = 0; s = s.toLowerCase(); for (let i = 0; i < s.length; i++) h = (h * 31 + s.charCodeAt(i)) >>> 0; return h % 360 };
const color = s => 'hsl(' + hue(s) + ' 85% 65%)';
const log = (...a) => console.log(new Date().toISOString(), ...a);
const send = (ws, o) => { if (ws && ws.readyState === 1) ws.send(JSON.stringify(o)) };
const bcast = (o, except) => { const s = JSON.stringify(o); for (const [ws, c] of clients) if (ws !== except && c.nick && ws.readyState === 1) ws.send(s) };
const dmIdFor = (a, b) => crypto.createHash('sha1').update([a, b].sort().join('|')).digest('hex').slice(0, 12);
const peerOf = (d, t) => d.tokens[0] === t ? d.tokens[1] : d.tokens[0];
const profOf = t => state.profiles[t] || { avatar: '', desc: '' };

function usersFor(vt){
  const out = [];
  for (const c of clients.values()) if (c.nick){
    const id = dmIdFor(vt, c.token);
    const p = profOf(c.token);
    out.push({ id: c.id, nick: c.nick, username: c.username || '', avatar: p.avatar || '', desc: p.desc || '', dm: state.dms[id] ? id : null });
  }
  return out;
}
function dmsFor(t){
  return Object.values(state.dms).filter(d => d.tokens.includes(t)).map(d => {
    const p = peerOf(d, t);
    return { id: d.id, peerNick: state.users[p] || '?', peerOnline: tokenWs.has(p) };
  });
}
function channelsFor(t){
  return Object.values(state.channels).map(ch => ({
    id: ch.id, name: ch.name, ownerNick: state.users[ch.owner] || '?',
    subs: ch.subs.length, sub: ch.subs.includes(t), mine: ch.owner === t
  }));
}
function syncOne(ws){ const c = clients.get(ws); if (!c || !c.nick) return;
  send(ws, { t: 'sync', users: usersFor(c.token), dms: dmsFor(c.token), channels: channelsFor(c.token) }) }
function syncAll(){ for (const ws of clients.keys()) syncOne(ws) }
const event = (kind, nick) => bcast({ t: 'event', kind, nick });

function drop(ws){
  const c = clients.get(ws); if (!c) return;
  clients.delete(ws); if (!c.nick) return;
  if (tokenWs.get(c.token) === ws) tokenWs.delete(c.token);
  bcast({ t: 'typing', chat: 'orb', nick: c.nick, on: false });
  const prev = leaves.get(c.token); if (prev) clearTimeout(prev.timer);
  const nick = c.nick, token = c.token;
  const timer = setTimeout(() => { leaves.delete(token); event('leave', nick); log('leave: ' + nick) }, 6000);
  leaves.set(c.token, { timer, nick });
}

const server = http.createServer((req, res) => {
  const url = (req.url || '/').split('?')[0];
  if (url === '/' || url === '/index.html'){
    fs.readFile(INDEX, (err, data) => {
      if (err){ res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' }); res.end('index.html не найден'); return }
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      res.end(data);
    });
    return;
  }
  if (url === '/healthz'){
    let q = 0; for (const arr of queue.values()) q += arr.length;
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(JSON.stringify({ ok: true, v: '4.0', online: tokenWs.size, channels: Object.keys(state.channels).length, dms: Object.keys(state.dms).length, queued: q, uptime: Math.round(process.uptime()) }));
    return;
  }
  if (url === '/favicon.ico'){ res.writeHead(204); res.end(); return }
  res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('404');
});

const wss = new WebSocketServer({ server, path: '/ws', maxPayload: 16 * 1024 });

wss.on('connection', ws => {
  clients.set(ws, { nick: null, username: null, id: null, token: null, color: null, alive: true, buckets: 8, refill: Date.now() });
  ws.on('pong', () => { const c = clients.get(ws); if (c) c.alive = true });
  ws.on('error', () => {});
  ws.on('close', () => { const c = clients.get(ws); const had = c && c.nick; drop(ws); if (had) syncAll() });

  ws.on('message', buf => {
    let d; try { d = JSON.parse(buf.toString()) } catch (e) { return }
    if (!d || typeof d.t !== 'string') return;
    const c = clients.get(ws); if (!c) return;

    if (d.t === 'join'){
      if (c.nick) return;
      const nick = typeof d.nick === 'string' ? d.nick.trim().replace(/\s+/g, ' ') : '';
      const username = typeof d.username === 'string' ? d.username.trim().replace(/^@/, '').replace(/\s+/g, '') : '';
      const token = typeof d.token === 'string' && /^[\w-]{8,64}$/.test(d.token) ? d.token : null;
      if (!NICK_RE.test(nick) || !token){ send(ws, { t: 'err', code: 'bad-nick' }); return }
      if (username && !UNAME_RE.test(username)){ send(ws, { t: 'err', code: 'bad-username', username }); return }
      for (const [ows, oc] of clients){
        if (ows !== ws && oc.token === token){ drop(ows); try { ows.close(4000, 'replaced') } catch (e) {} break }
      }
      let silent = false;
      const p = leaves.get(token);
      if (p){ clearTimeout(p.timer); leaves.delete(token);
        if (p.nick === nick) silent = true; else event('leave', p.nick) }
      const nickTaken = Object.entries(state.users).some(([t, n]) => t !== token && n.toLowerCase() === nick.toLowerCase());
      if (nickTaken){ send(ws, { t: 'err', code: 'nick-taken' }); return }
      if (username){
        const unameTaken = Object.entries(state.usernames).some(([t, u]) => t !== token && u.toLowerCase() === username.toLowerCase());
        if (unameTaken){ send(ws, { t: 'err', code: 'username-taken', username }); return }
      }
      state.users[token] = nick;
      if (username) state.usernames[token] = username; else delete state.usernames[token];
      if (typeof d.avatar === 'string' || typeof d.desc === 'string'){
        const pr = state.profiles[token] || (state.profiles[token] = { avatar: '', desc: '' });
        if (typeof d.avatar === 'string') pr.avatar = d.avatar.slice(0, 8);
        if (typeof d.desc === 'string') pr.desc = d.desc.slice(0, 140);
      }
      save();
      c.id = uid(6); c.nick = nick; c.username = username; c.token = token; c.color = color(nick);
      c.buckets = 8; c.refill = Date.now();
      tokenWs.set(token, ws);
      const pr = profOf(token);
      send(ws, { t: 'joined', you: { id: c.id, nick, username, avatar: pr.avatar, desc: pr.desc }, users: usersFor(token), dms: dmsFor(token), channels: channelsFor(token) });
      const q = queue.get(token);
      if (q && q.length){ queue.delete(token); for (const m of q) send(ws, m); log('flush ' + q.length + ' → ' + nick) }
      if (!silent) event('join', nick);
      syncAll(); log('join: ' + nick + (username ? ' @' + username : '') + ' (online: ' + tokenWs.size + ')');
      return;
    }

    if (!c.nick) return;

    function rateCheck(){
      const now = Date.now();
      c.buckets = Math.min(8, c.buckets + (now - c.refill) / 700); c.refill = now;
      if (c.buckets < 1){ send(ws, { t: 'err', code: 'rate' }); return false }
      c.buckets -= 1; return true;
    }

    if (d.t === 'profile'){
      const nick = typeof d.nick === 'string' ? d.nick.trim().replace(/\s+/g, ' ') : c.nick;
      const username = typeof d.username === 'string' ? d.username.trim().replace(/^@/, '').replace(/\s+/g, '') : (c.username || '');
      const avatar = typeof d.avatar === 'string' ? d.avatar.slice(0, 8) : '';
      const desc = typeof d.desc === 'string' ? d.desc.slice(0, 140) : '';
      if (!NICK_RE.test(nick)){ send(ws, { t: 'err', code: 'bad-nick' }); return }
      if (username && !UNAME_RE.test(username)){ send(ws, { t: 'err', code: 'bad-username', username }); return }
      const nickTaken = Object.entries(state.users).some(([t, n]) => t !== c.token && n.toLowerCase() === nick.toLowerCase());
      if (nickTaken){ send(ws, { t: 'err', code: 'nick-taken' }); return }
      if (username){
        const unameTaken = Object.entries(state.usernames).some(([t, u]) => t !== c.token && u.toLowerCase() === username.toLowerCase());
        if (unameTaken){ send(ws, { t: 'err', code: 'username-taken', username }); return }
      }
      if (c.username && state.usernames[c.token] === c.username) delete state.usernames[c.token];
      state.users[c.token] = nick;
      if (username) state.usernames[c.token] = username;
      state.profiles[c.token] = { avatar, desc };
      c.nick = nick; c.username = username; c.color = color(nick);
      save(); syncAll();
      send(ws, { t: 'profile-ok', you: { id: c.id, nick, username, avatar, desc } });
      log('profile: ' + nick);
      return;
    }

    if (d.t === 'msg'){
      const text = typeof d.text === 'string' ? d.text.replace(/\s+$/, '') : '';
      const chat = typeof d.chat === 'string' ? d.chat : '';
      if (!text || text.length > MAX){ send(ws, { t: 'err', code: 'bad-text' }); return }
      if (!rateCheck()) return;
      const nonce = typeof d.nonce === 'string' ? d.nonce.slice(0, 40) : null;
      const pr = profOf(c.token);
      const base = { t: 'msg', id: uid(8), nonce, from: { id: c.id, nick: c.nick, username: c.username || '', avatar: pr.avatar || '' }, text, ts: Date.now(), chat };
      bcast({ t: 'typing', chat, nick: c.nick, on: false });
      routeMsg(base, chat, c.token, true);
      return;
    }

    if (d.t === 'msg-edit'){
      const text = typeof d.text === 'string' ? d.text.replace(/\s+$/, '') : '';
      const chat = typeof d.chat === 'string' ? d.chat : '';
      const id = typeof d.id === 'string' ? d.id : '';
      const nonce = typeof d.nonce === 'string' ? d.nonce.slice(0, 40) : null;
      if (!text || !id || text.length > MAX){ send(ws, { t: 'err', code: 'bad-edit' }); return }
      if (!rateCheck()) return;
      const base = { t: 'msg-edit', id, nonce, from: { id: c.id, nick: c.nick }, text, ts: Date.now(), chat };
      routeMsg(base, chat, c.token, false);
      return;
    }

    if (d.t === 'msg-delete'){
      const id = typeof d.id === 'string' ? d.id : '';
      const chat = typeof d.chat === 'string' ? d.chat : '';
      if (!id){ send(ws, { t: 'err', code: 'bad-delete' }); return }
      const base = { t: 'msg-delete', id, from: { id: c.id, nick: c.nick }, chat };
      routeMsg(base, chat, c.token, false);
      return;
    }

    if (d.t === 'react'){
      const id = typeof d.id === 'string' ? d.id : '';
      const chat = typeof d.chat === 'string' ? d.chat : '';
      const emoji = typeof d.emoji === 'string' ? d.emoji.slice(0, 8) : '';
      if (!id || !emoji) return;
      const base = { t: 'react', id, nonce: typeof d.nonce === 'string' ? d.nonce : null, emoji, on: !!d.on, from: { id: c.id, nick: c.nick }, chat };
      routeMsg(base, chat, c.token, false);
      return;
    }

    if (d.t === 'typing'){
      const chat = typeof d.chat === 'string' ? d.chat : 'orb';
      const m = { t: 'typing', chat, nick: c.nick, on: !!d.on };
      if (chat === 'orb'){ bcast(m, ws); return }
      if (chat.indexOf('dm:') === 0){
        const pr = state.dms[chat.slice(3)];
        if (pr && pr.tokens.includes(c.token)){ const pw = tokenWs.get(peerOf(pr, c.token)); if (pw) send(pw, m) }
        return;
      }
      if (chat.indexOf('ch:') === 0){
        const ch = state.channels[chat.slice(3)];
        if (ch && ch.owner === c.token)
          for (const st of ch.subs){ if (st !== c.token){ const sw = tokenWs.get(st); if (sw) send(sw, m) } }
      }
      return;
    }

    if (d.t === 'dm-req'){
      const to = typeof d.to === 'string' ? d.to : '';
      let tws = null, tc = null;
      for (const [w2, c2] of clients) if (c2.id === to && c2.nick){ tws = w2; tc = c2; break }
      if (!tws || tc.token === c.token) return;
      const ex = state.dms[dmIdFor(c.token, tc.token)];
      if (ex){ send(ws, { t: 'dm-open', id: ex.id, peerNick: tc.nick }); return }
      const rid = uid(5);
      const timer = setTimeout(() => { reqs.delete(rid); send(ws, { t: 'dm-res', ok: false, nick: tc.nick, reason: 'expire' }) }, 60000);
      reqs.set(rid, { from: ws, to: tws, ft: c.token, tt: tc.token, fn: c.nick, tn: tc.nick, timer });
      send(tws, { t: 'dm-req', reqId: rid, fromNick: c.nick });
      return;
    }

    if (d.t === 'dm-acc' || d.t === 'dm-dec'){
      const r = reqs.get(d.reqId); if (!r || r.to !== ws) return;
      clearTimeout(r.timer); reqs.delete(d.reqId);
      if (d.t === 'dm-dec'){ send(r.from, { t: 'dm-res', ok: false, nick: r.tn, reason: 'declined' }); return }
      const id = dmIdFor(r.ft, r.tt);
      if (!state.dms[id]){ state.dms[id] = { id, tokens: [r.ft, r.tt] }; save() }
      send(r.from, { t: 'dm-open', id, peerNick: r.tn });
      send(r.to, { t: 'dm-open', id, peerNick: r.fn });
      syncAll(); log('dm: ' + r.fn + ' <-> ' + r.tn);
      return;
    }

    if (d.t === 'ch-new'){
      const name = typeof d.name === 'string' ? d.name.trim().replace(/\s+/g, ' ') : '';
      if (name.length < 2 || name.length > 32){ send(ws, { t: 'err', code: 'bad-name' }); return }
      if (Object.values(state.channels).some(x => x.name.toLowerCase() === name.toLowerCase())){ send(ws, { t: 'err', code: 'ch-taken' }); return }
      const id = uid(5);
      state.channels[id] = { id, name, owner: c.token, subs: [c.token], created: Date.now() };
      save(); syncAll(); send(ws, { t: 'ch-open', id });
      log('channel: ' + name + ' by ' + c.nick);
      return;
    }
    if (d.t === 'ch-sub'){
      const ch = state.channels[d.id]; if (!ch) return;
      if (!ch.subs.includes(c.token)){ ch.subs.push(c.token); save() }
      syncAll(); send(ws, { t: 'ch-open', id: ch.id });
      return;
    }
    if (d.t === 'ch-unsub'){
      const ch = state.channels[d.id]; if (!ch) return;
      if (ch.owner === c.token){ send(ws, { t: 'err', code: 'owner-cant-unsub' }); return }
      ch.subs = ch.subs.filter(x => x !== c.token); save(); syncAll();
      return;
    }
    if (d.t === 'ch-del'){
      const ch = state.channels[d.id]; if (!ch || ch.owner !== c.token) return;
      delete state.channels[d.id]; save();
      bcast({ t: 'ch-removed', id: d.id, name: ch.name }); syncAll();
      log('channel deleted: ' + ch.name);
      return;
    }
  });
});

function routeMsg(base, chat, senderToken, isText){
  if (chat === 'orb'){ bcast(base); return }
  if (chat.indexOf('dm:') === 0){
    const pr = state.dms[chat.slice(3)];
    if (!pr || !pr.tokens.includes(senderToken)){ send(tokenWs.get(senderToken), { t: 'err', code: 'no-dm' }); return }
    const pt = peerOf(pr, senderToken), pw = tokenWs.get(pt);
    if (pw){ send(pw, Object.assign({}, base, { dl: true })); send(tokenWs.get(senderToken), Object.assign({}, base, { dl: true })) }
    else if (isText){
      let q = queue.get(pt); if (!q){ q = []; queue.set(pt, q) }
      q.push(Object.assign({}, base, { dl: true }));
      if (q.length > QCAP) q.shift();
      send(tokenWs.get(senderToken), Object.assign({}, base, { dl: false }));
    } else send(tokenWs.get(senderToken), Object.assign({}, base, { dl: true }));
    return;
  }
  if (chat.indexOf('ch:') === 0){
    const ch = state.channels[chat.slice(3)];
    if (!ch) return;
    if (isText && ch.owner !== senderToken){ send(tokenWs.get(senderToken), { t: 'err', code: 'not-owner' }); return }
    const m = Object.assign({}, base, { dl: true });
    for (const st of ch.subs){ const sw = tokenWs.get(st); if (sw) send(sw, m) }
    return;
  }
}

const hb = setInterval(() => {
  for (const [ws, c] of clients){
    if (!c.alive){ try { ws.terminate() } catch (e) {} continue }
    c.alive = false;
    try { ws.ping() } catch (e) {}
  }
  bcast({ t: 'hb', ts: Date.now() });
}, 25000);

server.listen(PORT, () => log('Helm7Caht v4.0 запущена → http://0.0.0.0:' + PORT));

function shutdown(){
  clearInterval(hb);
  for (const p of leaves.values()) clearTimeout(p.timer);
  for (const r of reqs.values()) clearTimeout(r.timer);
  saveNow();
  for (const ws of clients.keys()){ try { ws.close(1001, 'shutdown') } catch (e) {} }
  server.close(() => process.exit(0));
  setTimeout(() => process.exit(0), 1500);
}
process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);
