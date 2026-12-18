// Offline cache for the player files (the APK itself stays in IndexedDB on the device).
const VERSION = 'bs2012-player-17';
const FILES = ['./', 'index.html', 'manifest.webmanifest', 'fflate.min.js', 'armvm.js', 'simd.js', 'certhash.js', 'bbgame.js', 'blithle.js', 'mybonus.js', 'mathhle.js', 'perfhle.js', 'fixhle.js', 'jit.js', 'zipread.js', 'gameworker.js', 'icon-180.png', 'icon-192.png', 'icon-512.png'];
self.addEventListener('install', e => { e.waitUntil(caches.open(VERSION).then(c => c.addAll(FILES)).then(() => self.skipWaiting())); });
self.addEventListener('activate', e => { e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k !== VERSION).map(k => caches.delete(k)))).then(() => self.clients.claim())); });
self.addEventListener('fetch', e => {
  if (e.request.method !== 'GET') return;
  // network first so updates pushed to GitHub show up; cache when offline
  e.respondWith(fetch(e.request).then(r => { const c = r.clone(); caches.open(VERSION).then(x => x.put(e.request, c)); return r; }).catch(() => caches.match(e.request, { ignoreSearch: true })));
});
