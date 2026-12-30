"""How often a rounding between two steps gives another answer, on made-up numbers, and how large the numbers of section 8 get. Nothing here is real."""
import random, sys, time, pathlib
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
from rule import *
rng = random.Random(1); near = nearest; E6 = 10**6
def landsat(v): return round(v * 2**27), 27
sensors = [([16], [('forth', 1, 0, 1)], [('forth', 1, 0, 1)], M), ([16], [OLI['near']], [OLI['red']], M), ([3072], [UNIT4, MSI['near']], [UNIT4, MSI['red']], M)]
def scene(t, base):
    s = rng.randint(1, 3); red = rng.uniform(.03, .2); nir = min(.7, red * (1 + base) / (1 - base) * rng.uniform(.8, 1.2)); f = (lambda v: round(v * 10**4)) if s == 3 else landsat; return t, s, (rng.choice([0, 0, 0, 3072 if s == 3 else 16]),), f(nir), f(red)
N = 1000; count = {'median': 0, 'mean': 0, 'kernel': 0, 'of means': 0}
for _ in range(N):
    im = [scene(i, rng.uniform(.1, .7)) for i in range(rng.randint(2, 8))]
    for what in count:
        ans = figures(('one', 0, 1), sensors, im, what)[0][0]
        if what == 'of means':
            c = [bands(i, sensors) for i in im]; p = [near(x[0] * E6) for x in c if x[0] is not M]; q = [near(x[1] * E6) for x in c if x[1] is not M]
            v = near(F(near(F(sum(p), len(p))) - near(F(sum(q), len(q))), near(F(sum(p), len(p))) + near(F(sum(q), len(q)))) * E6) if p and q else M
        else:
            v = [near(x * E6) if what != 'kernel' else kernel([x * x], E6, 1) for i in im for x in [index(*bands(i, sensors))] if x is not M]
            v = M if not v else near(median(v)) if what != 'mean' else near(F(sum(v), len(v)))
        count[what] += v != ans
print(f'of {N} pixels with 2 to 8 images, answers in millionths that change when each step is rounded to millionths:', count)
c = 0
for _ in range(N):
    im = [(8 * i, 8, [rng.randint(100, 600) for _ in range(4)]) for i in range(4)]; place = rng.randrange(10**9), rng.randrange(10**9); w4 = shares(*place)
    c += evaporation(('one', 0, 31), place, im, a=100)[0][0] != near(F(sum(near(between(i[2], w4, 'leave') / 8) for i in im), 4) * 100)
print(f'36: of {N} months, answers in thousandths of a mm per day that change when each image is rounded to tenths of a mm, the unit of the source: {c}')
D365 = [15000 + 16 * k for k in range(23)]; most = 0; change = 0; start = time.time(); T = 60
for _ in range(T):
    base = [.15 + .5 * max(0, 1 - abs(k - rng.uniform(4, 12)) / 6) for k in range(23)]; im = [scene(D365[k] * DAY + j, base[k]) for k in range(23) for j in range(rng.choice([0, 1, 2, 3]))]
    mod = [(D365[k] * DAY, round(base[k] * 10**4 * rng.uniform(.8, 1.1)), rng.choice([0, 0, 1, 3])) for k in range(23)]; centres = [(rng.choice([8, 9, 10, 11]), [rng.randint(100000, 800000) for _ in range(23)]) for _ in range(37)]
    cs = [(k, [(x * 2**20 // E6, 20) for x in w]) for k, w in centres]; ans, told = kind(D365[0], D365[0] + 364, 16, 16, 'cut', sensors, im, mod, cs); v = [x[0] for x in told]
    if M not in v: s = [(sum((F(x, E6) - number(y))**2 for x, y in zip(v, w)), k, cl) for k, (cl, w) in enumerate(cs, 1)]; change += min(s)[2] != ans[0]
print(f'93: {T} made-up years with 37 centres, {(time.time() - start) / T:.2f} s each in Python; classes that change when the series is rounded to millionths: {change}')
