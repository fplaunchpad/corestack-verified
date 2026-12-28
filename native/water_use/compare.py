"""Random pixels, run, against the rule written a second time in exact fractions, with exp to 40 places. usage: compare.py [PIXELS] [SEED]
g is compared with G, and the later steps with those that follow from the g of the program. Many values are at an end of
their range, at a limit of the rule or missing. This is a test, not a proof."""
import random, sys
from decimal import Decimal, getcontext
from fractions import Fraction as F
from pixels import M, numbers, run
getcontext().prec = 45; n = int(sys.argv[1]) if len(sys.argv) > 1 else 3000; random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
TABLE = {1: (962, -800, 831, 650, 4600), 2: (1268, -800, 909, 800, 3100), 3: (1086, -800, 1044, 650, 2300), 4: (1165, -600, 994, 650, 1650), 5: (1051, -700, 950, 650, 2400),
    6: (1281, -800, 861, 650, 4700), 7: (841, -800, 880, 650, 4800), 8: (1239, -800, 1139, 650, 3200), 9: (1206, -800, 1139, 650, 3100), 10: (860, -800, 1202, 650, 5300),
    12: (1044, -800, 1202, 650, 4300), 14: (1044, -800, 1202, 650, 4300)}
def R(a, b): return (F(a) / b + F(1, 2)).__floor__()
def cut(x): return min(max(x, F(0)), F(1))
def fill(l):
    out = []
    for i, x in enumerate(l):
        near = [y for y in l[max(i - 1, 0):i] + l[i + 1:i + 2] if y != M]
        out.append(x if x != M else R(sum(near), len(near)) if near else M)
    return out
def growth(sun, ndvi, warm, cold, damp, press, c):
    e, tl, th, vl, vh = c; t = F(warm, 1000) - F('273.15'); x = F('17.67') * t / (t + F('243.5')); d = Decimal(x.numerator) / Decimal(x.denominator)
    es = F('611.2') * F(d.exp()); q = F(damp, 10**8); V = max(es - press * q / (F('0.622') + F('0.378') * q), F(0))
    return (10**6 * F(max(sun, 0), 1000) * F('0.0864') * F('0.45') * cut(F('1.24') * ndvi / 10**6 - F('0.168')) * F(e, 1000)
        * cut((F(cold, 1000) - F('273.15') - F(tl, 100)) / F(th - tl, 100)) * cut((vh - V) / (vh - vl)))
def mean(l, least): p = [x for x in l if x != M]; return R(sum(p), len(p)) if len(p) >= least else M
def total(l, y, months):
    leap = (y + 1) % 4 == 0 and ((y + 1) % 100 != 0 or (y + 1) % 400 == 0); p = [x for x in l if x != M]
    if len(p) == 12: return sum(a * b for a, b in zip(l, (31, 31, 30, 31, 30, 31, 31, 29 if leap else 28, 31, 30, 31, 30)))
    return R(365 * sum(p), len(p)) if len(p) >= months else M
some = random.choice; between = random.randint
def value(lo, hi, usual, edges, gaps):
    r = random.random()
    return M if r < gaps else some([lo, hi, *edges]) if r < gaps + 0.08 else between(lo, hi) if r < gaps + 0.15 else between(*usual)
def year():
    gaps = some((0, 0, 0.05, 0.3, 0.8)); row = lambda k, *a: [value(*a, gaps) for _ in range(k)]
    return dict(aet=row(12, 0, 100_000, (0, 6000), (1,)), pet=row(12, 0, 100_000, (500, 9000), (1, 3)), ndvi=row(14, -10**6, 10**6, (50_000, 960_000), (135_483, 135_484, 941_935, 941_936)),
        sun=row(14, -100_000, 2_000_000, (90_000, 300_000), (0, 1, -1)), warm=row(14, 180_000, 340_000, (265_000, 310_000), (273_149, 273_150, 273_151)),
        cold=row(14, 180_000, 340_000, (264_000, 290_000), (265_150, 265_151, 285_170, 267_150)), damp=row(14, 0, 10**7, (200_000, 2_500_000), (1,)), press=row(14, 40_000, 110_000, (70_000, 103_000), ()),
        kind=some([M, 0, 11, 13, 15, 16, 17, 255, *range(1, 18), *range(1, 18)]))
asked = []
for _ in range(n):
    season = random.sample(range(1, 13), some((1, 2, 4, 4, 12, between(1, 12))))
    a = dict(again=between(0, 1), land=between(0, 1), months=some((1, 6, 12)), least=some((1, 5, 12)), season=season, limit=some((500_000, 500_000, 0, 10**9, between(0, 1_500_000))),
        dry=between(1, some((1, len(season)))), need=between(1, len(season)), blank=between(0, 1))
    asked.append((some((1900, 2100, 1998, 1999, 2099, between(1900, 2100))), [year() for _ in range(some((1, 2, 5, 12)))], a))
worst, counted = F(0), 0
def same(what, a, b, case):
    global counted; counted += len(a) if isinstance(a, list) else 1
    if a != b: print('WRONG', what, a, b); print(' '.join(map(str, numbers(case[0], case[1], **case[2])))); sys.exit(1)
for case, r in zip(asked, run([numbers(f, y, **a) for f, y, a in asked])):
    first, years, a = case; states = []; assert r and len(r['years']) == len(years)
    for i, (y, s) in enumerate(zip(years, r['years'])):
        same('year', s['year'], first + i, case); nd = fill(y['ndvi']); c = None if y['kind'] == M or (a['land'] and y['kind'] not in TABLE) else TABLE.get(y['kind'], TABLE[10])
        for k in range(14):
            v = [y['sun'][k], nd[k], y['warm'][k], y['cold'][k], y['damp'][k], y['press'][k]]; g = s['g'][k]
            if M in v or c is None: same('no growth', g, M, case); continue
            G = growth(*v, c); worst = max(worst, abs(g - G)); same('growth', abs(g - G) <= 1 and 0 <= g <= 99_610_560 and (G != 0 or g == 0), True, case)
        redo = fill if a['again'] else list; gpp = redo(s['g'])[1:13]; same('gpp', s['gpp'], gpp, case)
        mai = redo([M if M in (p, q) or q == 0 else R(10**6 * p, q) for p, q in zip(y['aet'], y['pet'])]); same('mai', s['mai'], mai, case)
        rwdi = [M if m == M else max(0, 10**6 - m) for m in mai]; same('rwdi', s['rwdi'], rwdi, case)
        wue = redo([M if M in (g, p) or p == 0 else R(1000 * g, p) for g, p in zip(gpp, y['aet'])]); same('wue', s['wue'], wue, case)
        for name, l in (('gpp', gpp), ('mai', mai), ('rwdi', rwdi), ('wue', wue)): same(f'{name}_mean', s[f'{name}_mean'], mean(l, a['least']), case)
        for name in ('aet', 'pet'): same(name, s[name], total(y[name], first + i, a['months']), case)
        there = [mai[(m - 7) % 12] for m in a['season'] if mai[(m - 7) % 12] != M]
        states.append(None if len(there) < a['need'] else R(sum(there), len(there)) if sum(m <= a['limit'] for m in there) >= a['dry'] else 'none')
    d = [s for s in states if isinstance(s, int)]; N = len(years) if a['blank'] else sum(s is not None for s in states)
    same('drought', (r['return_period'], r['intensity']), (R(1000 * N, len(d)), R(sum(d), len(d))) if d else (M, M), case)
print(f'{n} pixels, {counted} figures the same; |g - G| is at most {float(worst):.6f}')
