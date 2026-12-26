// How long a series can be with the usual stack. The page needs 3,300 days and 240 periods.
import fs from 'node:fs';
import {stages} from './stages.js';
const k = await stages(f => fs.readFileSync(`${process.argv[2]}/${f}`));
const most = f => { let n = 1000; while (n < 40000) { try { f(n + 1000); n += 1000; } catch (e) { if (!/stack/.test(e.message)) throw e; break; } } return n; };
const days = most(n => k.unitRunoff(new Array(n).fill(5), [1, 1, 1]));
const periods = most(n => { const a = new Array(n).fill(5); return k.balance(a, a, a, 1, 0); });
console.log(`usual stack: at least ${days} days of runoff and ${periods} periods of a balance`);
process.exit(days >= 6000 && periods >= 1000 ? 0 : 1);
