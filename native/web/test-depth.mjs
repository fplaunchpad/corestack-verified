// How long a series and how large a watershed can be with the stack that this Node
// gives. Usage: node [--stack-size=KB] test-depth.mjs SITE [INPUTS], where INPUTS is for
// the largest watershed. The page needs 3,300 days, 234 fortnights and 1,496 parts of land.
import fs from 'node:fs';
import {stages} from './stages.js';
import {stages as singles} from './single.js';
const [site, dir] = process.argv.slice(2), read = f => fs.readFileSync(`${site}/${f}`), k = await singles(read), page = await stages(read);
const most = (f, step, top) => { let n = 0; while (n < top) { const m = Math.min(n + step, top); try { f(m); n = m; } catch (e) { if (!/stack/.test(e.message)) throw e; break; } } return n; };
const five = n => new Int32Array(n).fill(5);
const days = most(n => k.unitRunoff(five(n), [1, 1, 1]), 1000, 40000);
const periods = most(n => k.balance(five(n), five(n), five(n), 1, 0), 1000, 40000);
console.log(`stages by themselves: at least ${days} days of runoff and ${periods} periods of a balance`);
// The join takes at most 80 years. The balance of them has 2,087 fortnights.
const land = (parts, years) => ({kind: five(parts).map((_, i) => i % 14), soil: five(parts).fill(2), gradient: five(parts), area: five(parts * years)});
const joined = (parts, years, fortnights) => { const r = page.water(land(parts, years), years, true, five(14 * fortnights + 5), five(fortnights)); if (r.periods.length !== fortnights || r.runoff.length !== 14 * fortnights) throw new Error('a short answer'); };
const fortnights = most(n => joined(14, 80, n), 100, 2087);
const parts = most(n => joined(n, 9, 26), 1000, 30000);
console.log(`joined: at least ${fortnights} fortnights in 80 years, and ${parts} parts of land in a watershed`);
let refused = 0;
for (const n of [2088, 2801]) try { joined(1, 80, n); } catch (e) { if (!/^refused/.test(e.message)) throw e; refused++; }
const season = most(n => { const a = five(14 * n), of = m => five(m * n); page.crops(a, n); if (n >= 8) page.drought(a, {rain: of(52), normal: of(52), spi: of(22), known: of(22).fill(1), vci: of(22), mai: of(22), onset: of(1)}, n); }, 8, 80);
console.log(`${refused} of 2 series that are too long refused; crops and drought of ${season} years`);
let ok = days >= 6000 && periods >= 1000 && fortnights === 2087 && parts >= 3000 && refused === 2 && season === 80;
if (dir) {
  const all = n => { const b = fs.readFileSync(`${dir}/${n}.bin`); return new Int32Array(b.buffer.slice(b.byteOffset, b.byteOffset + b.length)); };
  const start = all('unit_start'), sizes = [...start.slice(1)].map((v, i) => v - start[i]), big = Math.max(...sizes); joined(big, 9, 234);
  console.log(`the largest watershed of the inputs has ${big} parts: worked out with 234 fortnights`);
}
process.exit(ok ? 0 : 1);
