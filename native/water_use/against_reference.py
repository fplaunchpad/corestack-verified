"""Compares the program with reference/water_use, which another author wrote from the rule alone.
usage: against_reference.py [SEED] [COUNT]
g has to lie within 1 of the exact G, and to be 0 where G is 0. All later figures have to be the ones that the
reference gets from the g of the program. This is a test, not a proof."""
import pathlib, sys
from collections import Counter
here = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parents[1] / 'reference/water_use')]
import made_up, water_use
from pixels import M, numbers, run
seed, count = (int(sys.argv[i]) if len(sys.argv) > i else d for i, d in ((1, 1), (2, 1000)))
cases = [(c, a) for c, a in made_up.cases(seed, count)]
got = run([numbers(c['first'], c['years'], **c['args']) for c, _ in cases])
seen, worst = Counter(), 0
for n, ((c, answer), mine) in enumerate(zip(cases, got)):
    def same(what, a, b):
        seen['figures'] += len(a) if isinstance(a, list) else 1
        if a != b: sys.exit(f'case {n}, {what}: {a} and {b}')
    if 'refused' in answer or mine is None:
        same('refusal', mine is None, 'refused' in answer); seen['refused'] += 1; continue
    given = [y['g'] for y in mine['years']]
    for g_row, y in zip(given, answer['years']):
        for g, (rounded, G, _) in zip(g_row, y['detail']):
            if G is None: same('g missing', g, M); continue
            worst = max(worst, abs(g - G)); seen['g'] += 1; seen['g other than rounded'] += g != rounded
            same('g', abs(g - G) <= 1 and (G != 0 or g == 0), True)
    exact = water_use.whole_rule(c['first'], c['years'], given=given, **c['args'])
    same('period', mine['return_period'], exact['return period']); same('intensity', mine['intensity'], exact['intensity'])
    same('years', len(mine['years']), len(exact['years']))
    for i, (a, b) in enumerate(zip(mine['years'], exact['years'])):
        same('year', a['year'], c['first'] + i)
        for k in ('aet', 'pet'): same(k, a[k], b[k])
        for k in ('gpp', 'mai', 'rwdi', 'wue'): same(k, a[k], b['months'][k]); same(k + ' mean', a[k + '_mean'], b['means'][k])
print(f'seed {seed}: {count} pixels agree;', dict(seen), f'largest |g - G| {float(worst):.6f}')
