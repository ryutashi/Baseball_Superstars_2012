/* Runs the game (ARM engine + all speed-ups) on its own thread, so a slow frame never blocks touches, sound
   or the screen on the page. The page sends input and settings; this thread sends back frames, sounds,
   saves and the game's requests (text input, purchase, exit). Same game code and order of events as the
   single-thread version in index.html. */
'use strict';
importScripts('fflate.min.js', 'zipread.js', 'armvm.js', 'simd.js', 'certhash.js', 'bbgame.js', 'blithle.js', 'mybonus.js', 'mathhle.js', 'perfhle.js', 'fixhle.js', 'jit.js');

let game = null, bonus = null, running = false, timer = 0, next = 0, fatal = false;
const pool = [];                                  // frame buffers the page has handed back
const post = (m, t) => self.postMessage(m, t || []);
const crash = e => { fatal = true; running = false; clearTimeout(timer); post({ type: 'crash', message: String(e && e.message || e), stack: String(e && e.stack || '') }); };

function sendFrame(work, n) {
  const f = game.frameView();
  if (!f || !f.fresh || f.w !== 800 || f.h !== 480 || (f.data & 1)) { post({ type: 'tick', work, n }); return; }
  const buf = pool.pop() || new ArrayBuffer(768000);
  new Uint16Array(buf).set(new Uint16Array(game.vm.m16.buffer, f.data, 384000));
  post({ type: 'frame', buf, work, n }, [buf]);
}
function tick() {
  timer = 0;
  if (!running || fatal) return;
  const interval = 1000 / Math.max(1, Math.min(60, game.fps || 14));
  const t0 = performance.now();
  let n = 0;
  try {
    while (t0 >= next && n < 2) { game.frame(); next += interval; n++; }
  } catch (e) { crash(e); return; }
  const t1 = performance.now();
  if (t1 - next > interval * 3) next = t1;
  if (n) sendFrame(t1 - t0, n);
  timer = setTimeout(tick, Math.max(0, next - performance.now()));
}
function start() { if (running || fatal) return; running = true; next = performance.now(); tick(); }
function stop() { running = false; if (timer) clearTimeout(timer); timer = 0; }
const call = fn => { if (!game || fatal) return; try { fn(); } catch (e) { crash(e); } };

self.onmessage = async ev => {
  const m = ev.data;
  switch (m.type) {
    case 'boot': {
      try {
        const zip = openZip(await m.blob.arrayBuffer());
        const so = zip.read('lib/armeabi-v7a/libgameDSO.so');
        if (typeof OffscreenCanvas === 'undefined') throw new Error('no OffscreenCanvas');
        const probe = new OffscreenCanvas(8, 8).getContext('2d');
        if (!probe || !probe.measureText) throw new Error('no 2d OffscreenCanvas');
        const o = m.opts;
        game = new BBGame(Object.assign({}, o, {
          so, saves: m.files,
          createCanvas: (w, h) => new OffscreenCanvas(w, h),
          readAsset: p => zip.read('assets/' + p),
          assetSize: p => zip.size('assets/' + p),
          now: () => Date.now(),
          onSave: (k, d) => { const c = d ? d.slice() : null; post({ type: 'save', k, d: c }, c ? [c.buffer] : []); },
          onSound: (id, vol, loop) => post({ type: 'snd', id, vol, loop }),
          onUIStatus: s => {
            if (s === 16 || s === 26) post({ type: 'input', kind: s === 26 ? 'number' : 'text', value: (s === 26 ? game.numberInputed : game.textInputed) || '', max: s === 26 ? game.maxNumber : game.maxText });
            else if (s === 104) { stop(); post({ type: 'exit' }); }
          },
          onIAP: () => post({ type: 'iap' }),
          onExit: () => { stop(); post({ type: 'exit' }); },
          onHelp: () => {},
          onSensor: enabled => post({ type: 'sensor', enabled }),
          log: s => { if (/unhandled|unimplemented|\?/.test(s)) console.warn(s); },
        }));
        self.__blit = installBlitHLE(game.vm);
        self.__math = installMathHLE(game.vm, {});
        self.__perf = installPerfHLE(game.vm, {});
        self.__fix = installFixHLE(game.vm, {});
        if (m.jit) { try { self.__jit = installJIT(game.vm, {}); } catch (e) { console.warn('jit', e); } }
        bonus = installMyBonus(game.vm, { enabled: m.bonus });
        game.boot(800, 480);
        post({ type: 'ready' });
      } catch (e) { post({ type: 'bootFail', message: String(e && e.message || e) }); }
      break;
    }
    case 'run': start(); break;
    case 'halt': stop(); break;
    case 'pause': stop(); call(() => game.pause()); post({ type: 'paused' }); break;
    case 'resume': call(() => game.resume()); start(); break;
    case 'touch': call(() => game.touch(m.a, m.x, m.y)); break;
    case 'back': call(() => game.back()); break;
    case 'orient': if (game && !fatal) game.orientation(m.a, m.p, m.r); break;
    case 'inputDone': call(() => { if (m.kind === 'number') game.numberDone(m.v); else game.textDone(m.v); }); break;
    case 'bonus': if (bonus) bonus.enabled = m.on; break;
    case 'buf': if (pool.length < 4) pool.push(m.buf); break;
    case 'stats': post({ type: 'stats', id: m.id, v: JSON.parse(JSON.stringify({ jit: self.__jit && self.__jit.stats, perfhle: self.__perf && self.__perf.memo, math: self.__math, sensor: game && game.sensor, plt: game && game.vm.pltPatched, worker: true })) }); break;
  }
};
