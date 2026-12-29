/* ОРБИТА v2 — relay-only: сообщения НЕ хранятся на сервере,
   только ретрансляция в WebSocket. История — в localStorage браузера. */
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = Number(process.env.PORT) || 3434;
const INDEX = path.join(__dirname, 'index.html');
const NICK_RE = /^[A-Za-zА-Яа-яЁё0-9_\-. ]{2,24}$/;
const MAX = 1500;

const clients = new Map();   // ws -> meta
const nicks = new Map();     // lowerNick -> ws
const leaves = new Map();    // token -> {timer, nick} (тихий реконнект 6с)

const uid = (n = 8) => crypto.randomBytes(n).toString('hex');
const hue = s => { let h = 0; s = s.toLowerCase(); for (let i = 0; i < s.length; i++) h = (h * 31 + s.charCodeAt(i)) >>> 0; return h % 360 };
const color = s => 'hsl(' + hue(s) + ' 85% 65%)';
const list = () => [...clients.values()].filter(c => c.nick).map(c => ({ id: c.id, nick: c.nick, color: c.color }));
const send = (ws, o) => { if (ws.readyState === 1) ws.send(JSON.stringify(o)) };
const bcast = (o, except) => { const s = JSON.stringify(o); for (const [ws, c] of clients) if (ws !== except && c.nick && ws.readyState === 1) ws.send(s) };
const presence = ev => bcast({ t: 'users', list: list(), event: ev || null });
const log = (...a) => console.log(new Date().toISOString(), ...a);

function drop(ws){
  const c = clients.get(ws);
  if (!c) return;
  clients.delete(ws);
  if (!c.nick) return;
  if (nicks.get(c.nick.toLowerCase()) === ws) nicks.delete(c.nick.toLowerCase());
  bcast({ t: 'typing', nick: c.nick, on: false });
  const prev = leaves.get(c.token);
  if (prev) clearTimeout(prev.timer);
  const nick = c.nick;
  const timer = setTimeout(() => { leaves.delete(c.token); presence({ kind: 'leave', nick }); log('leave: ' + nick) }, 6000);
  leaves.set(c.token, { timer, nick });
}

/* HTTP */
const server = http.createServer((req, res) => {
  const url = (req.url || '/').split('?')[0];
  if (url === '/' || url === '/index.html'){
    fs.readFile(INDEX, (err, data) => {
      if (err){ res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' }); res.end('index.html не найден рядом с server.js'); return }
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      res.end(data);
    });
    return;
  }
  if (url === '/healthz'){
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(JSON.stringify({ ok: true, v: 2, online: list().length, uptime: Math.round(process.uptime()) }));
    return;
  }
  if (url === '/favicon.ico'){ res.writeHead(204); res.end(); return }
  res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('404');
});

/* WebSocket */
const wss = new WebSocketServer({ server, path: '/ws', maxPayload: 8 * 1024 });

wss.on('connection', ws => {
  clients.set(ws, { nick: null, id: null, token: null, color: null, alive: true, buckets: 8, refill: Date.now() });
  ws.on('pong', () => { const c = clients.get(ws); if (c) c.alive = true });
  ws.on('error', () => {});
  ws.on('close', () => { const c = clients.get(ws); const had = c && c.nick; drop(ws); if (had) presence(null) });

  ws.on('message', buf => {
    let d; try { d = JSON.parse(buf.toString()) } catch (e) { return }
    if (!d || typeof d.t !== 'string') return;
    const c = clients.get(ws);
    if (!c) return;

    if (d.t === 'join'){
      if (c.nick) return;
      const nick = typeof d.nick === 'string' ? d.nick.trim().replace(/\s+/g, ' ') : '';
      const token = typeof d.token === 'string' && /^[\w-]{8,64}$/.test(d.token) ? d.token : null;
      if (!NICK_RE.test(nick) || !token){ send(ws, { t: 'err', code: 'bad-nick' }); return }

      // та же сессия в другой вкладке — вытесняем
      for (const [ows, oc] of clients){
        if (ows !== ws && oc.token === token){
          drop(ows); presence(null);
          try { ows.close(4000, 'replaced') } catch (e) {}
          break;
        }
      }
      // тихий реконнект в течение 6с — без системных строк
      let silent = false;
      const p = leaves.get(token);
      if (p){
        clearTimeout(p.timer); leaves.delete(token);
        if (p.nick === nick) silent = true;
        else presence({ kind: 'leave', nick: p.nick });
      }
      if (nicks.has(nick.toLowerCase())){ send(ws, { t: 'err', code: 'nick-taken' }); return }

      c.id = uid(6); c.nick = nick; c.color = color(nick); c.token = token;
      c.buckets = 8; c.refill = Date.now();
      nicks.set(nick.toLowerCase(), ws);
      send(ws, { t: 'joined', you: { id: c.id, nick: c.nick, color: c.color }, list: list() });
      presence(silent ? null : { kind: 'join', nick });
      log('join: ' + nick + ' (online: ' + list().length + ')');
      return;
    }

    if (!c.nick) return;

    if (d.t === 'msg'){
      const text = typeof d.text === 'string' ? d.text.replace(/\s+$/, '') : '';
      if (!text || text.length > MAX){ send(ws, { t: 'err', code: 'bad-text' }); return }
      const now = Date.now();
      c.buckets = Math.min(8, c.buckets + (now - c.refill) / 700);
      c.refill = now;
      if (c.buckets < 1){ send(ws, { t: 'err', code: 'rate' }); return }
      c.buckets -= 1;
      bcast({ t: 'typing', nick: c.nick, on: false });
      bcast({
        t: 'msg', id: uid(8),
        nonce: typeof d.nonce === 'string' ? d.nonce.slice(0, 40) : null,
        from: { id: c.id, nick: c.nick, color: c.color },
        text, ts: now
      });
      return;
    }

    if (d.t === 'typing'){
      bcast({ t: 'typing', nick: c.nick, on: !!d.on }, ws);
    }
  });
});

/* heartbeat */
const hb = setInterval(() => {
  for (const [ws, c] of clients){
    if (!c.alive){ try { ws.terminate() } catch (e) {} continue }
    c.alive = false;
    try { ws.ping() } catch (e) {}
  }
  bcast({ t: 'hb', ts: Date.now() });
}, 25000);

server.listen(PORT, () => log('ОРБИТА v2 запущена → http://0.0.0.0:' + PORT + ' (relay-only)'));

function shutdown(){
  clearInterval(hb);
  for (const p of leaves.values()) clearTimeout(p.timer);
  for (const ws of clients.keys()){ try { ws.close(1001, 'shutdown') } catch (e) {} }
  server.close(() => process.exit(0));
  setTimeout(() => process.exit(0), 1500);
}
process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);
