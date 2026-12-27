"""Random records against second.py: python3 test.py [cases] [program]"""
import random, sys, tempfile, collections
import second as S
from data import *
n = int(sys.argv[1]) if len(sys.argv) > 1 else 250
program = sys.argv[2] if len(sys.argv) > 2 else OUT / 'run'
rnd = random.Random(20261227)
def record():
    P, C = rnd.choice([1, 2, 4]), rnd.choice([1, 2, 3]); year = rnd.choice([1999, 2000, 2001, 2023, 2024, 2100])
    a, b, c = year - rnd.choice([0, 1, 2, 5]), year - rnd.choice([0, 1]), year - rnd.choice([1, 2, 4, 15, 16])
    gap = rnd.choice([0, 0, .02, .2]); wide = rnd.choice([3, 30, 12000]); dry = rnd.choice([0, .3, .9])
    def series(count, size, f): return [[] if rnd.random() < gap else [f() for _ in range(size)] for _ in range(count)]
    v = lambda: rnd.choice([-1000000, 10001, -10001]) if rnd.random() < gap else rnd.randint(-wide, wide)
    et = lambda: rnd.choice([-1, 32701, 32766]) if rnd.random() < gap / 4 else rnd.choice([0, 7, 32700, rnd.randint(0, 500)])
    top = rnd.choice([1, 1, 3]); low = rnd.choice([0, 0, 1])
    years = lambda first: year - first + 1
    # wet and dry seasons, so that whole windows can be dry
    rain = []
    for y in range(years(c)):
        off = rnd.random() < dry; whole = rnd.choice([1, 1000, 5])
        for d in range(366): rain.append([] if rnd.random() < gap / 60 else [0 if off or rnd.random() < .7 else whole * rnd.randint(0, 40) for _ in range(C)])
    return dict(first_green=a, green_pixels=P, ndvi=series(23 * years(a), P, v), ndwi=series(23 * years(a), P, v),
        clear=series(23 * years(a), P, lambda: rnd.choice([0, 0, 1, 1, 1, 1, 2, -1]) if wide != 30 else rnd.choice([0, 0, 0, 0, 0, 1])), first_water=b, water_pixels=P,
        et=[[e // top for e in i] for i in (series(23 * years(b), P, et))], pet=[[p * low if p < 32701 else p for p in i] for i in series(23 * years(b), P, et)] if rnd.random() < .2 else series(23 * years(b), P, et),
        first_rain=c, rain_cells=C, rain=rain), year
def task(r, year):
    lo = [rnd.choice([0, 66000000, 66807201, 66807202, 5 * 10**8, 10**9, rnd.randint(0, 10**8)]) for _ in range(22)]
    hi = [min(10**9, g + rnd.choice([0, 0, 1, 10**6, 10**9])) for g in lo]
    return dict(year=year, crop=[rnd.randrange(r['green_pixels']) for _ in range(rnd.choice([0, 1, 3, 7]))], cells=[rnd.randrange(r['rain_cells']) for _ in range(rnd.choice([1, 2, 5]))],
        g_low=lo, g_high=hi, cloudy_years=rnd.random() < .5, least=rnd.choice([1, 1, 2, 4]), onset=rnd.choice([-1, 0, 0, 0, 2, 24]), sown=rnd.choice([-1, 0, 75, 80, 85, 10**17]), usual=rnd.choice([-1, 0, 100, 100, 100]))
def spoil(r, t):
    k = rnd.randrange(12)
    if k < 3: x = r[rnd.choice(['ndvi', 'ndwi', 'clear', 'et', 'pet', 'rain'])]; rnd.choice([lambda: x.pop(), lambda: x.append([]), lambda: x[rnd.randrange(len(x))].append(0)])()
    elif k == 3: t['crop'] = t['crop'] + [rnd.choice([-1, r['green_pixels']])]
    elif k == 4: t['cells'] = rnd.choice([[], [-1], [r['rain_cells']]])
    elif k == 5: t['g_low'] = [10**9 + 1] * 22; t['g_high'] = [10**9 + 1] * 22
    elif k == 6: t['g_low'][3] = 5; t['g_high'][3] = 4
    elif k == 7: t['g_low'].pop()
    elif k == 8: t['least'] = 0
    elif k == 9: t['onset'] = rnd.choice([-2, 25])
    elif k == 10: t[rnd.choice(['sown', 'usual'])] = rnd.choice([-2, 10**17 + 1])
    else: r['first_rain'] = t['year']
cases = []
for _ in range(n):
    r, year = record(); t = task(r, year)
    if rnd.random() < .15: spoil(r, t)
    cases.append((r, t))
# a record that goes on after the season, of which the runner takes the first years
later = [rnd.random() < .2 and t['year'] < 2099 for _, t in cases]
def longer(r):
    return dict(r, **{k: r[k] + [[rnd.randint(0, 1) for _ in range(r[s])] for _ in range(n)] for k, n, s in (('ndvi', 23, 'green_pixels'), ('ndwi', 23, 'green_pixels'),
        ('clear', 23, 'green_pixels'), ('et', 23, 'water_pixels'), ('pet', 23, 'water_pixels'), ('rain', 366, 'rain_cells'))})
with tempfile.NamedTemporaryFile(dir=OUT, suffix='.cases') as f:
    for (r, t), l in zip(cases, later): write_record(f, longer(r) if l and S.good(r, t) else r); write_task(f, t, int(l and S.good(r, t)))
    f.flush(); got = answers(f.name, program)
want = [S.season(r, t) for r, t in cases]; bad = collections.Counter(); seen = collections.Counter()
for g, w in zip(got, want):
    if g is None or w is None: seen['refused'] += w is None; bad['refused'] += (g is None) != (w is None); continue
    for k, _ in PARTS:
        for a, b in zip(g[k], w[k]):
            seen[k, b if k == 'labels' else 'missing' if b in (-1, -10**6) else 'open' if b == -2 * 10**6 else 'value'] += 1; bad[k] += a != b
print(n, 'records;', dict(seen), '; longer records', sum(later)); print('differ:', {k: v for k, v in bad.items() if v} or 'none')
sys.exit(any(bad.values()))
