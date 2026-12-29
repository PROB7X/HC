/* ОРБИТА — relay-only сервер мессенджера.
   Сообщения НЕ хранятся на сервере: только ретрансляция в WebSocket.
   История переписки живёт в localStorage браузера. */
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = Number(process.env.PORT) || 3434;
const INDEX_PATH = path.join(__dirname, 'index.html');
const NICK_RE = /^[\p{L}\p{N}_\-. ]{2,24}$/u;
const MAX_TEXT = 1500;

const clients = new Map();        // ws -> meta
const nickIndex = new Map();      // lowerNick -> ws
const pendingLeaves = new Map();  // token -> {timer, user} (анти-дребезг при реконнекте)

const log = (...a) => console.log(new Date().toISOString(), ...a);
const uid = (b = 6) => crypto.randomBytes(b).toString('hex');
function hue(n){ let h = 0; for (const c of n.toLowerCase()) h = (h * 31 + c.codePointAt(0)) >>> 0; return h % 360; }
const colorOf = n => `hsl(${hue(n)} 84% 64%)`;
const users = () => [...clients.values()].filter(c => c.joined).map(c => ({ id: c.id, nick: c.nick, color: c.color }));
function send(ws, obj){ if (ws.readyState === 1) ws.send(JSON.stringify(obj)); }
function broadcast(obj, except){
  const s = JSON.stringify(obj);
  for (const ws of clients.keys()) if (ws !== except && ws.readyState === 1 && clients.get(ws).joined) ws.send(s);
}
const broadcastPresence = event => broadcast({ type: 'presence', users: users(), event: event || null });

function detach(ws){
  const m = clients.get(ws);
  if (!m) return null;
  if (m.joined && nickIndex.get(m.nick.toLowerCase()) === ws) nickIndex.delete(m.nick.toLowerCase());
  clients.delete(ws);
  if (m.joined){
    broadcast({ type: 'typing', id: m.id, nick: m.nick, isTyping: false });
    const prev = pendingLeaves.get(m.token);
    if (prev) clearTimeout(prev.timer);
    const user = { id: m.id, nick: m.nick, color: m.color };
    const timer = setTimeout(() => {
      pendingLeaves.delete(m.token);
      broadcastPresence({ kind: 'leave', user });
      log(`leave: ${m.nick}`);
    }, 8000);
    pendingLeaves.set(m.token, { timer, user });
  }
  return m;
}

/* ---------- HTTP: отдаём index.html ---------- */
const server = http.createServer((req, res) => {
  const url = (req.url || '/').split('?')[0];
  if (url === '/' || url === '/index.html'){
    fs.readFile(INDEX_PATH, (err, data) => {
      if (err){ res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' }); res.end('index.html не найден рядом с server.js'); return; }
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store', 'X-Content-Type-Options': 'nosniff' });
      res.end(data);
    });
    return;
  }
  if (url === '/healthz'){
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(JSON.stringify({ ok: true, online: users().length, uptime: process.uptime() }));
    return;
  }
  if (url === '/favicon.ico'){ res.writeHead(204); res.end(); return; }
  res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('404');
});

/* ---------- WebSocket ---------- */
const wss = new WebSocketServer({ server, path: '/ws', maxPayload: 8 * 1024 });

wss.on('connection', ws => {
  clients.set(ws, { joined: false, isAlive: true, id: null, nick: null, color: null, token: null, tokens: 8, lastRefill: Date.now() });
  ws.on('pong', () => { const m = clients.get(ws); if (m) m.isAlive = true; });
  ws.on('error', () => {});
  ws.on('close', () => {
    const m = detach(ws);
    if (m && m.joined) broadcastPresence(null);
  });

  ws.on('message', buf => {
    let d; try { d = JSON.parse(buf.toString()); } catch (e) { return; }
    if (!d || typeof d.type !== 'string') return;
    const m = clients.get(ws);
    if (!m) return;

    if (d.type === 'join'){
      if (m.joined) return;
      const nick = typeof d.nick === 'string' ? d.nick.trim().replace(/\s+/g, ' ') : '';
      const token = typeof d.token === 'string' && /^[\w-]{8,64}$/.test(d.token) ? d.token : null;
      if (!NICK_RE.test(nick) || !token){ send(ws, { type: 'join-error', code: 'invalid' }); return; }

      // та же сессия (вкладка/рефреш) — вытесняем старое соединение
      for (const [ows, om] of clients){
        if (om.token === token){
          detach(ows); broadcastPresence(null);
          try { ows.close(4000, 'replaced'); } catch (e) {}
          break;
        }
      }
      // тихий реконнект в течение 8с — без системных строк
      let silent = false;
      const pend = pendingLeaves.get(token);
      if (pend){
        clearTimeout(pend.timer); pendingLeaves.delete(token);
        if (pend.user.nick === nick) silent = true;
        else broadcastPresence({ kind: 'leave', user: pend.user });
      }
      if (nickIndex.has(nick.toLowerCase())){ send(ws, { type: 'join-error', code: 'nick-taken' }); return; }

      m.id = uid(); m.nick = nick; m.color = colorOf(nick); m.token = token; m.joined = true;
      m.tokens = 8; m.lastRefill = Date.now();
      nickIndex.set(nick.toLowerCase(), ws);
      send(ws, { type: 'joined', you: { id: m.id, nick: m.nick, color: m.color }, users: users(), serverTime: Date.now() });
      broadcastPresence(silent ? null : { kind: 'join', user: { id: m.id, nick: m.nick, color: m.color } });
      log(`join: ${nick} (online: ${users().length})`);
      return;
    }

    if (!m.joined) return;

    if (d.type === 'msg'){
      const text = typeof d.text === 'string' ? d.text.replace(/\s+$/, '') : '';
      if (!text || text.length > MAX_TEXT){ send(ws, { type: 'error', code: 'bad-text' }); return; }
      const now = Date.now();
      m.tokens = Math.min(8, m.tokens + (now - m.lastRefill) / 700);
      m.lastRefill = now;
      if (m.tokens < 1){ send(ws, { type: 'error', code: 'rate' }); return; }
      m.tokens -= 1;
      broadcast({ type: 'typing', id: m.id, nick: m.nick, isTyping: false });
      broadcast({
        type: 'msg', id: uid(8),
        nonce: typeof d.nonce === 'string' ? d.nonce.slice(0, 40) : null,
        from: { id: m.id, nick: m.nick, color: m.color },
        text, ts: now
      });
      return;
    }

    if (d.type === 'typing'){
      broadcast({ type: 'typing', id: m.id, nick: m.nick, isTyping: !!d.isTyping }, ws);
    }
  });
});

/* heartbeat: пинг + hb-кадр для watchdog на клиенте */
const hb = setInterval(() => {
  for (const [ws, m] of clients){
    if (!m.isAlive){ try { ws.terminate(); } catch (e) {} continue; }
    m.isAlive = false;
    try { ws.ping(); } catch (e) {}
  }
  broadcast({ type: 'hb', ts: Date.now() });
}, 25000);

server.listen(PORT, () => log(`ОРБИТА запущена → http://0.0.0.0:${PORT} (relay-only, без хранения сообщений)`));

function shutdown(){
  clearInterval(hb);
  for (const p of pendingLeaves.values()) clearTimeout(p.timer);
  for (const ws of clients.keys()){ try { ws.close(1001, 'server shutdown'); } catch (e) {} }
  server.close(() => process.exit(0));
  setTimeout(() => process.exit(0), 1500);
}
process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);
