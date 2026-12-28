"""The examples of the rule and values on both sides of every limit, as lines of the input with the line that has to come out. Written by hand
from the rule. [second] is the rule once more in Python, on fractions; runner_test.py compares it with the program on made-up lines."""
from fractions import Fraction as F
from math import isqrt, floor
M = -1_000_000_000_000
NAMES = 'way edge spread start stop end reach fill latest always least'.split()
def pixel(index, tree=None, green=None, **a):
    """The arguments of the code for fire unless named, with `stop` and `end` the last year."""
    n = len(index); tree = [1] * n if tree is None else tree; green = [500_000] * (n + 1) if green is None else green
    d = dict(way=0, edge=1000, spread=0, start=1, stop=min(n, 21), end=n, reach=2, fill=0, latest=0, always=0, least=1) | a
    return [1, *(d[k] for k in NAMES), len(index), *index, len(tree), *tree, len(green), *green]
def water(years, rain, pet): return [2, years, len(rain), *rain, len(pet), *pet]
def fires(blank, power, days): return [3, blank, len(power), *power, len(days), *days]
def parts(out, y, e):
    """The numbers of an answer to a pixel by name."""
    l = list(map(int, out.split())); k = y + e
    assert len(l) == y + 6 * e + 7, out
    return dict(z=l[:y], forest=l[y:k], period=l[k:k + 3], base=l[k + 3:k + 5], years=[l[k + 5 + 5 * t:k + 10 + 5 * t] for t in range(e)], means=l[-2:], states=[l[k + 5 + 5 * t] for t in range(e)], classes=[l[k + 8 + 5 * t:k + 10 + 5 * t] for t in range(e)])
NONE = [M] * 4
A = dict(way=1, edge=10)          # examples 8 to 13
E = []                            # name, numbers, what has to be in the answer
def ex(name, line, **want): E.append((name, line, want))
def no(why, line, name=''): E.append((name or f'refused {why}', line, why))
# 1 to 4: z
ex('1', pixel([0, 0, 0, 10]), z=[-577, -577, -577, 1732], states=[2, 2, 2, 4])
ex('1, spread 1', pixel([0, 0, 0, 10], spread=1), z=[-500, -500, -500, 1500], states=[2, 2, 2, 4])
ex('2', pixel([0, 10, 0, 10]), z=[-1000, 1000, -1000, 1000], states=[2] * 4, base=[M, 0], means=[M, M])
ex('3', pixel([0, 0, 0, 10, 100, M], stop=4), z=[-577, -577, -577, 1732, 22517, M], states=[2, 2, 2, 4, 4, 1])
ex('4', pixel([7, 7, 7, 7, 900], stop=4), z=[M] * 5, states=[1] * 5)
ex('4, one value', pixel([M, M, M, 4]), z=[M] * 4, states=[1] * 4)
ex('4, no value', pixel([M, M, M, 4], stop=3), z=[M] * 4, states=[1] * 4)
ex('z after end', pixel([0, 0, 0, 10], end=2), z=[-577, -577, -577, 1732], states=[2, 2])
ex('edge 577, below z', pixel([0, 0, 0, 10], edge=577), states=[2, 2, 2, 3], base=[M, 0])
ex('edge 578, above z', pixel([0, 0, 0, 10], edge=578), states=[2, 2, 2, 4], base=[500_000, 3])
ex('edge 1732, below 1732.05', pixel([0, 0, 0, 10], edge=1732), states=[2, 2, 2, 4])
ex('edge 1733', pixel([0, 0, 0, 10], edge=1733), states=[2] * 4, base=[500_000, 4])
# 5: the other ways
ex('5, wind', pixel([15_000, 15_001], way=1, edge=15_000), z=[M, M], states=[2, 4])
ex('5, drought', pixel([-1_000_000, -1_000_001], way=2, edge=-1_000_000), z=[M, M], states=[2, 4])
ex('5, way 3', pixel([1_000_001, 1_000_000, 999_999, -999_999, -1_000_000], way=3, edge=1_000_000), states=[4, 2, 2, 2, 2], base=[500_000, 2])
# 6 and 7: forest
def wood(name, tree, period, **a): ex(name, pixel([0] * len(tree), tree, **(A | a)), period=period)
wood('6, gap of four', [1, 0, 0, 0, 0, 1], [6, 1, 6]); wood('6, gap of five', [1, 0, 0, 0, 0, 0, 1], [3, 5, 7])
wood('6, fill 1', [1, 0, 0, 0, 0, 1], [1, 6, 6], fill=1); wood('6, gap of two', [1, 0, 0, 1], [4, 1, 4], fill=1)
ex('fill 1, gap of three', pixel([0] * 5, [1, 0, 0, 0, 1], **A, fill=1), forest=[1, 0, 1, 0, 1])
wood('7, cut', [1, 1, 1, 0, 0], [5, 1, 5]); wood('7, lost', [1, 1, 1, 0, 0, 0], [0, 0, 0]); wood('7, latest 1', [1, 1, 1, 0, 0, 0], [5, 1, 5], latest=1)
wood('7, missing', [1, M, 1], [3, 1, 3]); wood('no trees', [0, 0], [0, 0, 0], latest=1); wood('reach 0', [1, 0, 1], [1, 3, 3], reach=0)
ex('trees after end', pixel([0] * 3, [1, 0, 1], **A, end=2, reach=1), forest=[1, 1]); ex('trees after end count nothing', pixel([0] * 3, [0, 0, 1], **A, end=2), forest=[0, 0], states=[0, 0])
ex('reach 10', pixel([0] * 12, [1] + [0] * 11, **A, reach=10), forest=[1] * 11 + [0])
# 8 and 9: an event
for g, h, *want in [(400_000, 450_000, -5000, -2000, 1, 2), (400_000, 400_000, -5000, -1000, 1, 1), (400_000, 500_000, -5000, 100_000_000, 1, 4), (474_999, 475_000, -19_999, -1000, 1, 3), (0, 525_000, -1000, 20_000, 1, 5),
        (475_000, 1, -20_000, M, 2, 0), (500_000, 0, 500_000_000, M, 3, 0), (525_000, 0, 20_000, M, 4, 0), (400_000, M), (M, 400_000),
        (400_000, 474_999, -5000, -4000, 1, 2), (400_000, 499_999, -5000, -100_000_000, 1, 3), (400_000, 524_999, -5000, 4000, 1, 4), (499_999, 0, -500_000_000, M, 2, 0), (524_999, 0, 20_001, M, 3, 0), (400_000, 400_001, -5000, -1000, 1, 2)]:
    ex(f'8, {g} {h}', pixel([0, 0, 20], None, [400_000, 600_000, g, h], **A), base=[500_000, 2], years=[[2] + NONE, [2] + NONE, [4] + want if want else [3] + NONE])
ex('9', pixel([0, 0, 0, 20], None, [500_000, 500_001, 500_001, 500_000, 500_000], **A), base=[500_001, 3], years=[[2] + NONE] * 3 + [[4, -500_000_667, M, 2, 0]])
# 10 to 13
FARM = [0, 0, 0, 0, 20], [0, 0, 0, 1, 1], [200_000, 200_000, 500_000, 500_000, 450_000, 500_000]
ex('10', pixel(*FARM, **A, reach=0), base=[500_000, 1], years=[[0] + NONE] * 3 + [[2] + NONE, [4, -10_000, 50_000_000, 1, 4]])
ex('10, always 1', pixel(*FARM, **A, reach=0, always=1), base=[350_000, 4], years=[[0] + NONE] * 3 + [[2] + NONE, [4, 3500, M, 4, 0]])
ex('11, only events', pixel([20, 20], **A), states=[3, 3], base=[M, 0]); ex('11, S = 0', pixel([0, 20], None, [0, 5, 5], **A), states=[2, 3], base=[M, 1])
ex('11, least 3', pixel([0, 0, 20], None, [400_000, 600_000, 1, 1], **A, least=3), states=[2, 2, 3], base=[M, 2]); ex('least 2', pixel([0, 0, 20], None, [400_000, 600_000, 1, 1], **A, least=2), states=[2, 2, 4])
ex('12', pixel([0, 20, 20, 20, M, 0], None, [500_000, 400_000, 400_000, 490_000, 500_000, 500_000, 500_000], **A), states=[2, 4, 4, 4, 1, 2], classes=[[M, M], [1, 1], [1, 3], [2, 0], [M, M], [M, M]], means=[1, 2])
ex('13, classes 1 and 4', pixel([0, 20, 20], None, [500_000, 400_000, 500_000, 1], **A), classes=[[M, M], [1, 4], [3, 0]], means=[2, 4])
ex('13, half up', pixel([0, 20, 20, 0], None, [500_000, 400_000, 480_000, 500_000, 500_000], **A), classes=[[M, M], [1, 3], [2, 0], [M, M]], means=[2, 3])
ex('13, class 3 alone', pixel([0, 20], None, [500_000, 500_000, 1], **A), means=[3, 0]); ex('13, no event', pixel([0, 0], **A), means=[M, M])
# the baseline and `end`
ex('normal years after end', pixel([20, 0, 0], None, [1, 1, 400_000, 1], **A, end=1, always=1), base=[200_001, 2]); ex('the same with always 0', pixel([20, 0, 0], None, [1, 1, 400_000, 1], **A, end=1), base=[M, 0], states=[3])
ex('baseline from start on', pixel([0, 0, 20], None, [1, 500_000, 1, 1], **A, start=2), base=[500_000, 1]); ex('baseline to stop', pixel([20, 0, 0], None, [1, 500_000, 1, 1], **A, stop=2), base=[500_000, 1])
ex('the year after end', pixel([0, 20, 0], None, [500_000, 400_000, 450_000, 1], **A, end=2), years=[[2] + NONE, [4, -5000, -2000, 1, 2]])
# 15 and the limits of what is refused: each value outside, and next to it the last one inside
ONE = dict(way=1, edge=10)
no(3, pixel([], stop=1, end=1), '15, no years'); no(3, pixel([0] * 61, **ONE)); ex('60 years', pixel([0] * 60, **ONE), period=[60, 1, 60]); no(4, pixel([0, 0], [1])); no(5, pixel([0, 0], None, [1, 1]), '15, green too short')
no(6, pixel([0], way=4)); no(6, pixel([0], way=-1)); no(7, pixel([0], edge=0)); no(7, pixel([0], edge=10_001)); ex('edge 1', pixel([0], edge=1)); ex('edge 10,000', pixel([0], edge=10_000))
for w in (1, 2):
    for e in (-10**8, 10**8): ex(f'way {w}, edge {e}', pixel([0], way=w, edge=e)); no(7, pixel([0], way=w, edge=e + (1 if e > 0 else -1)))
no(7, pixel([0], way=3, edge=0)); ex('way 3, edge 1', pixel([0], way=3, edge=1)); no(7, pixel([0], way=3, edge=10**8 + 1)); ex('way 3, highest edge', pixel([0], way=3, edge=10**8))
no(8, pixel([0], spread=2, **ONE), 'spread 2 has no effect and is refused'); no(8, pixel([0], spread=-1)); no(9, pixel([0], start=0)); no(9, pixel([0, 0], start=2, stop=1)); no(9, pixel([0, 0], stop=3), '15, stop above Y')
no(10, pixel([0], end=0)); no(10, pixel([0], end=2)); no(11, pixel([0], reach=-1)); no(11, pixel([0], reach=11)); no(12, pixel([0], fill=2)); no(13, pixel([0], latest=2)); no(14, pixel([0], always=2))
no(12, pixel([0], fill=-1)); no(13, pixel([0], latest=-1)); no(14, pixel([0], always=-1))
no(15, pixel([0], least=0)); no(15, pixel([0], least=61)); ex('least 60', pixel([0], least=60, **ONE), base=[M, 1]); no(16, pixel([-1]), '15, negative'); no(16, pixel([10**7 + 1])); ex('highest index', pixel([0, 10**7])); no(16, pixel([10**8 + 1], **ONE)); no(16, pixel([-10**8 - 1], **ONE))
ex('index of wind at its limits', pixel([-10**8, 10**8], **ONE), states=[2, 4]); no(17, pixel([0], [2])); no(17, pixel([0], [-1])); no(18, pixel([0], None, [0, -1])); no(18, pixel([0], None, [10**6 + 1, 0])); ex('green at its limits', pixel([0], None, [0, 10**6]))
# 7 and 8
ex_water = [12_500, 0, M, 100_000] + [0] * 14, [140_000, 96_000, 50_000, M] + [0] * 14
RAW = [('section 7', water(1, *ex_water), [-127_500, -96_000, M, M] + [0] * 14), ('at the limits', water(1, [10**7, 0] + [0] * 16, [0, 10**7] + [0] * 16), [10**7, -10**7] + [0] * 16),
    ('section 8', fires(1, [0, 1000, M, 351], [0, 3, M, 1]), [33_775, 1000, 1000]), ('section 8, blank 0', fires(0, [0, 1000, M, 351], [0, 3, M, 1]), [45_033, 1000, 1333]),
    ('no fire data', fires(1, [M], [M]), [M, M, M]), ('days alone', fires(0, [M, M], [M, 1]), [M, M, 1000]), ('counted apart', fires(0, [10, M], [1, 1]), [1000, 10, 1000]), ('fires at the limits', fires(1, [10**7], [366]), [10**9, 10**7, 366_000])]
no(30, water(0, [0] * 6, [0] * 6)); no(30, water(61, [0] * 738, [0] * 738)); RAW.append(('60 years of water', water(60, [1] * 726, [0] * 726), [1] * 726)); no(31, water(1, [0] * 17, [0] * 18)); no(32, water(1, [0] * 18, [0] * 19))
no(33, water(1, [-1] + [0] * 17, [0] * 18)); no(33, water(1, [10**7 + 1] + [0] * 17, [0] * 18)); no(34, water(1, [0] * 18, [0] * 17 + [-1])); no(34, water(1, [0] * 18, [0] * 17 + [10**7 + 1]))
no(40, fires(1, [], [])); no(40, fires(1, [0] * 61, [0] * 61)); RAW.append(('60 years of fire', fires(1, [0] * 60, [0] * 60), [0, 0, 0])); no(41, fires(1, [0, 0], [0])); no(42, fires(2, [0], [0])); no(42, fires(-1, [0], [0])); no(43, fires(1, [-1], [0])); no(43, fires(1, [10**7 + 1], [0])); no(44, fires(1, [0], [367])); no(44, fires(1, [0], [-1]))
# texts that are no numbers, or numbers that are no question
TEXTS = [('', 2), ('x', 1), ('1 2 x', 1), ('4 1 2', 2), ('1', 2), ('- 3', 1), ('1.5', 1), ('3 1 2 0', 2), ('3 1 -1 0', 2), ('3 1 1 0 1 0 9', 2), ('3 1 99 0', 2), ('3,1', 1), ('+3', 1), ('--3', 1), ('3-1', 1)]
SAME = [('\t3  1 1 05 1 -0 \r', '500 5 0')]   # tabs, returns, zeros in front and more blanks are accepted

# {1 The rule once more} on lines that are accepted
def near(x): return floor(x + F(1, 2))
def second(p):
    a = dict(zip(NAMES, p[1:12])); y = p[12]; X, T, G = p[13:13 + y], p[14 + y:14 + 2 * y], p[15 + 2 * y:]
    e = a['end']; edge = a['edge']; way = a['way']; base_years = range(a['start'] - 1, a['stop'])
    known = [X[t] for t in base_years if X[t] != M]; n = len(known); z = [M] * y; mean = F(sum(known), n) if n else 0; var = sum((x - mean) ** 2 for x in known)
    if way == 0:
        good = var > 0; v = var / (n - a['spread']) if good else 1
        def above(x, k): d = x - mean; return (d >= 0 and k < 0) or ((d * 1000) ** 2 > k * k * v if d >= 0 and k >= 0 else d < 0 and k < 0 and (d * 1000) ** 2 < k * k * v)
        def r(x):
            """The largest k with 2 k <= 2000 z + 1."""
            sign = 1 if x >= mean else -1; q = (2000 * (x - mean)) ** 2 / v; w = isqrt(floor(q))   # |2000 z| lies from w on, below w + 1
            if sign > 0: return (w + 1) // 2
            c = w if w * w == q else w + 1; return (1 - c) // 2
        if good: z = [M if x == M else r(x) for x in X]
        kind = ['unknown' if x == M or not good else 'event' if above(x, edge) else 'normal' if above(x, -edge) and above(2 * mean - x, -edge) else 'neither' for x in X]
    else: kind = ['unknown' if x == M else 'event' if (x < edge if way == 2 else x > edge) else 'normal' if way != 3 or -edge < x < edge else 'neither' for x in X]
    trees = {t for t in range(e) if T[t] == 1}
    def wood(t):
        b = any(t - i in trees for i in range(1, a['reach'] + 1)); f = any(t + i in trees for i in range(1, a['reach'] + 1)); return t in trees or (b and f if a['fill'] else b or f)
    W = [wood(t) for t in range(e)]; until = e - 1 if not a['latest'] else max((t for t in range(e) if W[t]), default=-1); run = set(); t = until
    while t >= 0 and W[t]: run.add(t); t -= 1
    B = [G[t] for t in base_years if kind[t] == 'normal' and G[t] != M and (a['always'] or t in run)]; base = F(sum(B), len(B)) if len(B) >= a['least'] and sum(B) else None
    out = []; rows = []
    for t in range(e):
        s = 0 if t not in run else 1 if kind[t] == 'unknown' else 2 if kind[t] != 'event' else 3 if base is None or M in (G[t], G[t + 1]) else 4
        if s < 4: rows.append([s] + NONE); continue
        g, h = G[t], G[t + 1]; level = lambda v: 0 if v < base * F(95, 100) else 1 if v < base else 2 if v < base * F(105, 100) else 3
        dg, dh = g - base, h - base; hold = 1 + level(g); res = near(1000 * base / max(abs(dg), 1)) * (1 if dg >= 0 else -1)
        rows.append([4, res, near(1000 * max(abs(dg), 1) / max(abs(dh), 1)) * (1 if dh >= 0 else -1), 1, (2 if h > g else 1) if level(h) == 0 else level(h) + 2] if hold == 1 else [4, res, M, hold, 0])
    hits = [r for r in rows if r[0] == 4]; back = [r[4] for r in hits if r[4]]
    means = [near(F(sum(r[3] for r in hits), len(hits))), near(F(sum(back), len(back))) if back else 0] if hits else [M, M]
    return [*z, *map(int, W), len(run), min(run) + 1 if run else 0, max(run) + 1 if run else 0, near(base) if base is not None else M, len(B), *(v for r in rows for v in r), *means]
def second_map(sheds, last, cells):
    """[cells]: watershed, area, and state and both classes of each year. The numbers of the output."""
    out = []
    for k in range(1, sheds + 1):
        mine = [c for c in cells if c[0] == k]
        for t in range(last):
            def total(want): return near(F(sum(c[1] for c in mine if want(*c[2][t])), 10_000)) if mine else M
            out.append([k, t + 1, *(total(lambda s, h, a: s == 4 and h == i) for i in range(1, 5)), *(total(lambda s, h, a: s == 4 and a == i) for i in range(1, 6)), *(total(lambda s, h, a: s == i) for i in range(5))])
    return out
