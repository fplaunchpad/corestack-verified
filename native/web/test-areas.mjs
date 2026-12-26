// The areas from the browser code against those of the native program, for every
// watershed and year. Usage: node test-areas.mjs SITE ELLIPSOID.csv
import fs from 'node:fs';
import {load} from './bridge.js';
const [site, csv] = process.argv.slice(2);
const k = await load(fs.readFileSync(`${site}/areas.wasm`));
const m = JSON.parse(fs.readFileSync(`${site}/pixels.json`)), bin = fs.openSync(`${site}/pixels.bin`);
const want = new Map(fs.readFileSync(csv, 'utf8').trim().split('\n').slice(1).map(l => { const c = l.split(','); return [c[0] + c[1], c.slice(2, 16).map(Number)]; }));
let n = 0, bad = 0, pixels = 0; const t = performance.now();
for (const w of m.windows) {
  const size = w.width * w.ground.length, b = new Uint8Array(size * m.years.length);
  fs.readSync(bin, b, 0, b.length, w.at);
  m.years.forEach((y, i) => {
    const raw = b.subarray(i * size, (i + 1) * size);
    const got = k.call('areas', [['pixels', raw], ['int', w.width], ['ints', w.ground]], ['list', 'int']);
    const r = want.get(w.uid + y); pixels += size;
    got.forEach((v, j) => { n++; if (v !== r[j]) bad++; });
    if (got.length !== 14) bad++;
  });
}
console.log(`${n} areas, ${bad} differ; ${pixels} pixels in ${((performance.now() - t) / 1000).toFixed(1)} s`);
for (const [raw, w, g, why] of [[[8], 2, [1], 'a short array'], [[8], 0, [1], 'no width'], [[8], 1, [-5], 'a negative area'], [[8], 1, [3e9], 'an area too large']]) {
  let refused = false; try { k.call('areas', [['ints', raw], ['int', w], ['ints', g]], ['list', 'int']); } catch (e) { refused = /refused/.test(e.message); }
  console.log(refused ? 'refused' : 'ACCEPTED', why); if (!refused) bad++;
}
process.exit(bad ? 1 : 0);
