// Runs the whole chain and writes figures for check_chain.py.
// Usage: node test-chain.mjs SITE INPUTS OUT.json
import fs from 'node:fs';
import {stages} from './stages.js';
import {chain, arrays} from './chain.js';
const [site, dir, out] = process.argv.slice(2);
const manifest = JSON.parse(fs.readFileSync(`${dir}/manifest.json`)), px = JSON.parse(fs.readFileSync(`${site}/pixels.json`));
const inputs = arrays(manifest.arrays, Object.fromEntries(Object.entries(manifest.arrays).map(([n, e]) => { const b = fs.readFileSync(`${dir}/${e.file}`); return [n, b.buffer.slice(b.byteOffset, b.byteOffset + b.length)]; })));
const c = chain(await stages(f => fs.readFileSync(`${site}/${f}`)), inputs), bin = fs.openSync(`${site}/pixels.bin`);
const time = {land: 0, water: 0, drought: 0}, all = {};
const timed = (what, f) => { const t = performance.now(), r = f(); time[what] += performance.now() - t; return r; };
for (const w of px.windows) {
  const i = manifest.watersheds.indexOf(w.uid); if (i < 0) throw new Error(w.uid);
  const b = new Uint8Array(w.width * w.ground.length * px.years.length); fs.readSync(bin, b, 0, b.length, w.at);
  const land = timed('land', () => c.land(w, b));
  const on = timed('water', () => c.water(i, true)), off = timed('water', () => c.water(i, false));
  all[w.uid] = {...land, on: on.periods, off: off.periods, daily: [on.runoff, off.runoff], lost: on.lost, drought: timed('drought', () => c.drought(i, land.areas))};
}
fs.writeFileSync(out, JSON.stringify(all));
console.log(Object.entries(time).map(([k, v]) => `${k} ${(v / 1000).toFixed(1)} s`).join(', '));
