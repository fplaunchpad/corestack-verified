// The code of the page on a folder of arrays without maps, for test_missing.py. It takes
// the arguments and writes the answers of ../join/run.ml, whose TIMES and WORKERS it
// ignores. Class areas are the sums of the parts of land.
// Usage: node run.mjs SITE INPUTS TIMES WORKERS OUT.json
import fs from 'node:fs';
import {stages} from './stages.js';
import {chain} from './chain.js';
const [site, dir, , , out] = process.argv.slice(2), inputs = {};
for (const f of fs.readdirSync(dir).filter(f => f.endsWith('.bin'))) {
  const b = fs.readFileSync(`${dir}/${f}`), a = b.buffer.slice(b.byteOffset, b.byteOffset + b.length);
  inputs[f.slice(0, -4)] = {data: f === 'unit_area.bin' ? new BigInt64Array(a) : new Int32Array(a)};
}
const c = chain(await stages(f => fs.readFileSync(`${site}/${f}`)), inputs), start = inputs.unit_start.data, rows = (r, ...names) => r.map(o => names.map(n => Number(o[n])));
const period = ['first', 'days', 'rain', 'runoff', 'et', 'known', 'change', 'storageKnown', 'storage'];
const all = [];
for (let i = 0; i < start.length - 1; i++) {
  const areas = Array.from({length: 9}, () => new Array(14).fill(0));
  for (let u = start[i]; u < start[i + 1]; u++) { const g = inputs.unit_kind.data[3 * u] || 14; areas.forEach((a, j) => { a[g - 1] += Number(inputs.unit_area.data[9 * u + j]); }); }
  const year = c.season(areas); year.total.forEach((t, j) => { if (t !== areas[j].reduce((x, v) => x + v, 0)) throw new Error('all land differs'); });
  const on = c.water(i, true), off = c.water(i, false);
  all.push({no_data: on.noData, ok: [true, true, true], daily: [on.runoff, off.runoff], on: rows(on.periods, ...period), off: rows(off.periods, ...period), crops: rows(year.crops, 'sown', 'kharif', 'cropped', 'intensity', 'ofLargest', 'perLargest'),
    drought: c.drought(i, areas).map(d => ({ok: true, onset: d.onset, labels: d.labels, windows: d.windows, spell: d.drySpell}))});
}
fs.writeFileSync(out, JSON.stringify(all));
