"""Deliberate mistakes in the water balance stage."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent.parent))
from breaks_of import run

run('balance', {
 'adds runoff': ('kernel', 'r - q - e', 'r + q - e'),
 'forgets evapotranspiration': ('kernel', 'r - q - e', 'r - q'),
 'reads rain for runoff': ('kernel', 'let q = sum runoff a k 0 0', 'let q = sum rain a k 0 0'),
 'takes evapotranspiration of the next period': ('kernel', 'let e = of_period et p', 'let e = of_period et (p + 1)'),
 'skips the first day': ('kernel', 'let r = sum rain a k 0 0', 'let r = sum rain (a + 1) k 0 0'),
 'skips the last day': ('kernel', 'if i = k then t\n', 'if i = k || i = k - 1 then t\n'),
 'reads one day late': ('kernel', '(day s (a + i))', '(day s (a + i + 1))'),
 'fills a missing day with 0': ('kernel', 'then v else -1\n  else -1\n\nlet (of_period', 'then v else 0\n  else -1\n\nlet (of_period'),
 'fills a missing period with 0': ('kernel', 'v <= 1_000_000_000 then v else -1\n', 'v <= 1_000_000_000 then v else 0\n'),
 'leaves a missing day out of the sum': ('kernel', 'if a < 0 || b < 0 then -1 else a + b', 'if a < 0 then -1 else if b < 0 then a else a + b'),
 'calls a period without evapotranspiration known': ('kernel', 'let g = 0 <= r && 0 <= q && 0 <= e in', 'let g = 0 <= r && 0 <= q in'),
 'restarts the total at each period': ('kernel', 'if s then w + c else 0', 'if s then c else 0'),
 'keeps the total going over a gap': ('kernel', 'let s = ok && g in', 'let s = ok in'),
 'starts again after a gap': ('kernel', 'let s = ok && g in', 'let s = g in'),
 'drops the days left at the end': ('kernel', '  if a < n then\n    let x', '  if a + len <= n then\n    let x'),
 'overlaps periods by a day': ('kernel', 'let b = if a + len < n then a + len else n in', 'let b = if a + len < n && 1 < len then a + len - 1 else n in'),
 'gives the last period full length': ('kernel', 'let k = if a + len < n then len else n - a in', 'let k = len in'),
 'claims that days are in no period or one': ('laws', '= (if a <= d && d < n then 1 else 0)}', '= (if a <= d && d < n - 1 then 1 else 0)}'),
 'claims rain adds up without the last day': ('laws', '= total rain a (n - a)}', '= total rain a (n - a - 1)}'),
 'claims the end is the last change': ('laws', '= w + sum_change (periods', '= sum_change (periods'),
 'definition drops the days left at the end': ('spec', '  if a < n then\n    let x', '  if a + len <= n then\n    let x'),
 'definition fills gaps with 0': ('spec', 'if a < 0 || b < 0 then -1 else a + b', 'if a < 0 then b else if b < 0 then a else a + b'),
 'definition goes on after a gap': ('spec', 'storage_known = ok && g; storage = if ok && g', 'storage_known = g; storage = if g'),
})
