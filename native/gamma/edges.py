"""Made-up windows: shapes from 0.05 to 200,000, windows from nothing to thousands of means, years that are alike, dry or missing.
The bounds have to hold the number of scipy, and to be there where they are expected. Needs build.sh and Python with scipy. usage: edges.py [RUNNER], and with a runner only
a part of the windows, for breaks.py"""
import sys, numpy as np
from scipy.special import gammainc, gammaincinv
from real import run, line, verdict
program = sys.argv[1] if len(sys.argv) > 1 else None
rng = np.random.default_rng(5); OPEN = (0, 10**9)
def G(p, x):
    p = np.array([v for v in p if v > 0], float); m = p.mean(); A = np.mean(-np.log1p((p - m) / m) if p.max() < 2 * p.min() else np.log(m / p))
    a = (1 + np.sqrt(1 + 4 * A / 3)) / (4 * A); return gammainc(a, a * x / m) * 1e9, a
cases = []                                               # past, x, the widest answer allowed
for a in (.5, 8, 40) if program else (.05, .2, .5, 1, 2, 4, 8, 15, 40, 150, 1000):
    for n in (3, 7, 44) + (() if program else (100, 200)):
        p = [int(v) + 1 for v in rng.gamma(a, 1e11 / a, n)]; m = sum(p) / n; y = G(p, 1)[1]
        for f in (.02, .3, .7, 1, 1.4, 3, 40): cases.append((p, max(1, int(f * m)), 200 if y > .3 else 10**9))
        for h in (.0668072 - 1e-7, .0668072 + 1e-7):     # as near to the limit as a millionth allows
            cases.append((p, max(1, int(gammaincinv(y, h) / y * m)), 60 if y > .5 else 10**9))
cases += [([1, 2, 3], 1, 60), ([1, 2, 3], 10**6, 60), ([1, 2, 3], 10**15, 60), ([5000, 5010, 4990, 5020], 4900, 10**9), ([10**15, 1, 7], 10**14, 10**9), ([5, 0, 0, 9, 0, 7], 6, 60), ([5, -4, 9, 7], 6, 60),
          ([2**62 - 1, 2**61, 2**60], 2**60, 60), ([100] * 40 + [101], 99, 10**9), ([1] * 43 + [10**12], 10**9, 10**9)]
got = [tuple(map(int, l.split())) for l in run('bounds', [line(p, x) for p, x, _ in cases], *([program] if program else []))]
wide = given = 0
for (p, x, most), (a, b) in zip(cases, got):
    g, shape = G(p, x); wide = max(wide, b - a if most < 10**9 and 1e5 < g < 1e9 - 1e5 else 0); given += (a, b) != OPEN
    assert 0 <= a <= b <= 10**9 and a - 1e-3 - 1e-6 * shape <= g <= b + 1e-3 + 1e-6 * shape, (p, x, a, b, g)
    if shape > 200: most = max(most, shape)
    if len(p) > 44: most = max(most, 5000)               # the logarithm is of a product over all years
    if g < 1e5: most = max(most, 6 * 10**7)              # far below or above the limit it is enough to know that
    if g > 1e9 - 1e5: most = max(most, 6 * 10**8)
    assert b - a <= most, ('too wide', p, x, shape, a, b, g)
near = [verdict(p, x, a, b) for (p, x, most), (a, b) in zip(cases, got) if most == 60 and len(p) in (3, 7, 44) and abs(G(p, x)[0] - 66807200) < 200 and G(p, x)[1] < 200]
assert len(near) >= (12 if program else 40) and set(near) == {-1501, -1500}, (len(near), set(near))
# far below the mean: 1 dry year in 15 leaves room for G up to 0.00014 only, and a rate near 0 needs many steps
far = [([0] + [28 * (100 + 2 * j) for j in range(14)], 1400, -1501), ([278000, 188, 402, 370, 596000, 1630, 208000, 398, 2280, 412000, 2000, 470000, 532, 2050, 364000, 2100], 152, -1500)]
for (p, x, side), l in zip(far, run('bounds', [line(p, x) for p, x, _ in far], *([program] if program else []))): assert verdict(p, x, *map(int, l.split())) == side, ('too wide', p, x, l)
# The driest windows: after ordinary years any side but low would hide a drought.
years, some = [9000, 21000, 4000, 38000, 15000, 2500, 52000, 11000, 700, 30000, 6000, 45000], [9000, 21000, 400, 38000, 15000, 2500, 52000, 1100, 70, 30000, 600, 45000]
driest = [(p, x) for p in (years, some) for x in (1, 5, 10, 20)] + [([v * 10**6 for v in years], x) for x in (1, 10**3, 10**6)]
for (p, x), l in zip(driest, run('bounds', [line(*c) for c in driest], *([program] if program else []))): assert verdict(p, x, *map(int, l.split())) == -1501, ('too wide, so dry is open', p, x, l)
# Very uneven years, with a shape from 0.1 to 1, and windows from a thousandth of the mean up or near the limit: 3 to 200 years. Open is allowed for a shape under 0.34 only.
uneven = []
while len(uneven) < (40 if program else 300):
    a = 10 ** rng.uniform(-1, 0); n = int(rng.choice([3, 5, 10, 14, 30, 60, 100, 200])); p = [int(v) for v in rng.gamma(a, 10 ** rng.uniform(3, 12) / a, n)]
    wet = [v for v in p if v > 0]; q = (.0668072 * n - n + len(wet)) / max(1, len(wet))
    if len(wet) < 3 or min(wet) == max(wet): continue
    m = sum(wet) / len(wet); x = int(m * 10 ** rng.uniform(-3, 1)) if q <= 0 or rng.random() < .5 else int(gammaincinv(G(p, 1)[1], q * (1 + rng.choice([-1, 1]) * 10 ** rng.uniform(-4, -.5))) / G(p, 1)[1] * m)
    if x > 0: uneven.append((p, x))
left = []
for (p, x), l in zip(uneven, run('bounds', [line(*c) for c in uneven], *([program] if program else []))):
    a, b = map(int, l.split()); g, shape = G(p, x); assert a - .1 <= g <= b + .1, ('uneven years', p, x, a, b, g)
    if verdict(p, x, a, b) == -2 * 10**6: left.append(shape)
assert all(s < .34 for s in left) and len(left) <= len(uneven) // 10, ('open', left)
# no shape, no rain in the window, no years: 0 and 1
none = [([5, 5, 5], 5), ([0, 0, 0], 5), ([], 5), ([1, 2, 3], 0), ([1, 2, 3], -7), ([0, 4, 4], 4), ([7], 7), ([-1, -2, -9], 3),
        ([10**9 + k % 3 for k in range(40)], 10**9)]
assert all(tuple(map(int, l.split())) == OPEN for l in run('bounds', [line(*c) for c in none], *([program] if program else [])))
print(f'{len(uneven)} windows after very uneven years: {len(left)} open, with a shape up to {max(left, default=0):.2f}')
print(f'{len(cases) + len(far) + len(driest) + len(none)} windows: bounds for {given}, the widest where they have to be narrow {wide} billionths, {len(near)} within a ten-millionth of the limit decided')
