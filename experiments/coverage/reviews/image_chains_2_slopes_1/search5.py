"""search5.py SECONDS: looks for a question whose x^2/K lies within 1e-40 of c = cos^2 of the latitude, so that the program could answer reason 5.
For random latitude, per, degree, x and y it takes the limit top/under (both <= 1e9) whose x^2/K is nearest to c, by the convergents and semiconvergents
of the ideal limit, and keeps the nearest found. Exact fractions; c from mine.py to 1e-120."""
import random, sys, time, signal
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
import mine
getcontext().prec = 130; signal.alarm(int(sys.argv[1]) + 30); R = random.Random(5); G = 10**9; end = time.time() + int(sys.argv[1])
def approximants(v, bound):
    """convergents and semiconvergents p/q of a positive Fraction v with p, q <= bound"""
    h0, h1, k0, k1 = 0, 1, 1, 0; x = v; out = []
    while True:
        a = x.numerator // x.denominator
        for t in range(max(1, a // 2), a + 1) if a > 1 else [a]:
            h, k = t * h1 + h0, t * k1 + k0
            if h <= bound and k <= bound and k > 0: out.append((h, k))
        h0, h1, k0, k1 = h1, a * h1 + h0, k1, a * k1 + k0
        if h1 > bound or k1 > bound or x == a or len(out) > 400: return out
        x = 1 / (x - a)
best = (D(1), None); n = 0
while time.time() < end:
    lat = R.randint(1, 60 * G)
    if lat in mine.EXACT: continue
    cd = mine.cos2(lat); c = F(cd).limit_denominator(10**70)          # c to about 1e-130
    per = R.choice([1, 2, 3, 1200, 3600, R.randint(1, 10**6)]); deg = R.randint(1, 112 * 10**6); x = R.randint(1, 11000); y = R.choice([0, R.randint(0, 11000)])
    s2 = F(2 * deg, 1000 * per) ** 2; tstar = (x * x / c + y * y) / s2      # c K = x^2 at this t
    if tstar <= 0: continue
    n += 1
    for top, under in approximants(tstar, G):
        K = F(top, under) * s2 - y * y
        if K <= 0: continue
        q = F(x * x) / K; d = abs(D(q.numerator) / D(q.denominator) - cd)
        if d < best[0]: best = (d, (lat, per, deg, x, y, top, under)); print(f'{d:.3e}', best[1], flush=True)
print(n, 'cells tried; nearest x^2/K to c:', f'{best[0]:.3e}', best[1])
