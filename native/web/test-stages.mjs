// Runs the cases of the native tests in WebAssembly and compares with the exact
// answers. Usage: node test-stages.mjs SITE CASES, after `make stages-test runoff-check`.
import fs from 'node:fs';
import {stages} from './single.js';
const [site, dir] = process.argv.slice(2);
const k = await stages(f => fs.readFileSync(`${site}/${f}`));
// Numbers that a double cannot hold stay exact.
const read = f => JSON.parse(fs.readFileSync(`${dir}/${f}.json`, 'utf8'), (key, v, c) => typeof v === 'number' && !Number.isSafeInteger(v) ? BigInt(c.source) : v);
const flat = v => Array.isArray(v) ? v.flatMap(flat) : typeof v === 'object' ? Object.values(v).flatMap(flat) : [typeof v === 'boolean' ? +v : v];
const run = {
  crops: c => k.crops(...c), balance: c => k.balance(...c),
  drought: c => { const r = k.drought(...c); return [r.drySpell, r.labels, r.windows]; },
  runoff: ([kind, ...c]) => kind === 'unit' ? k.unitRunoff(...c) : kind === 'watershed' ? k.watershedRunoff(...c) : k.retentions(...c),
};
let bad = 0;
for (const f of Object.keys(run)) {
  const [cases, want] = read(f); let refused = 0, wrong = 0;
  cases.forEach((c, i) => {
    let got; try { got = [1, ...flat(run[f](c))]; } catch (e) { if (!/^refused/.test(e.message)) throw e; got = [0]; refused++; }
    if (got.join() !== want[i].join()) { if (!wrong++) console.log(f, JSON.stringify(c, (k, v) => typeof v === 'bigint' ? `${v}` : v).slice(0, 300), '\n got', got.join().slice(0, 200), '\nwant', want[i].join().slice(0, 200)); }
  });
  console.log(`${f}: ${cases.length} cases in WebAssembly, ${refused} refused, ${wrong} differ`); bad += wrong;
}
process.exit(bad ? 1 : 0);
