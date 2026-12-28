"""The examples of rule_2.md, worked out by rule_2.py, and how near a double comes to the exact GPP."""
import math, random
from rule_2 import *
print('1', [place(m) for m in (7, 12, 1, 6)])
print('2', fill([5, M, 8, M, M, M, 4]), fill([M, M]), fill([M, 3]))
print('3', mean([1, 2, M], 1), mean([1, 2, M], 3), mean([M], 1))
a = [3000] * 12
print('4', total(a, 2022, 1), total(a, 2023, 1), total([3000] * 6 + [M] * 6, 2023, 1), total([3000] * 6 + [M] * 6, 2023, 12), total([M] * 12, 2023, 1), total([4000] * 6 + [M] * 3 + [1000] * 3, 2022, 1), sum(x * days(2022, i) for i, x in enumerate([4000] * 6 + [1000] * 6)))
w = (230000, 297500, 289500, 1200000, 92000)
g = lambda w=w, n=600000, k=12, land=0: gpp(w, n, line(k, land))
print('5', g(), 'es', float(vapour(297500)), 'ea', 92000 * .012 / (.622 + .378 * .012), float(gpp_exact(*w, 600000, line(12, 0))))
print('6', 'ndvi', g(n=135000), g(n=135484), g(n=135485), g(n=941935), g(n=941936), g(n=1000000), g(n=M))
print('7', 'cold', g((230000, 272150, 265150, 300000, 92000)), g((230000, 272150, 265160, 300000, 92000)), 'at 12.02', g((230000, 297500, 285170, 1200000, 92000)), 'sun', g((-5000,) + w[1:]))
print('8', 'dry air', g((230000, 312150, 298150, 300000, 92000)), 'humid', g((230000, 297500, 289500, 1900000, 92000)), 'zero C', g((230000, 273150, 270150, 200000, 92000)), float(vapour(273150)))
print('9', 'class', g(k=17), g(k=17, land=1), g(k=255), g(k=255, land=1), g(k=10, land=1), g(k=M))
print('10', ratio(2500, 5000, 10**6), ratio(2, 3, 10**6), ratio(6000, 5000, 10**6), ratio(5, 0, 10**6), ratio(0, 5000, 10**6), max(0, 10**6 - 1200000), max(0, 10**6 - 666667))
print('11', ratio(5000000, 2500, 1000), ratio(5000000, 0, 1000), ratio(0, 2500, 1000))
hi, lo = 800000, 500000
yr = lambda *k: list(k) + [900000] * 8
A = yr(800000, 700000, 600000, 700000); B = yr(500000, 700000, 600000, 700000); C = yr(500001, 700000, 600000, 700000); E = yr(M, M, M, M); F_ = yr(M, 300000, M, 400001)
print('12', drought([A, B, C]), drought([A, C]), drought([A, B, E]), drought([A, B, E], blank=0), drought([E]), drought([B, F_]), drought([B, F_], dry=2), drought([A, B, F_], need=3, blank=0))
y = year(2021, [1500, M, M, 2500] + [2500] * 8, [5000] * 12, [500000] * 14, [w] * 14, 12)
z = year(2021, [1500, M, M, 2500] + [2500] * 8, [5000] * 12, [500000] * 14, [w] * 14, 12, again=0)
print('13', y['mai'][:4], z['mai'][:4], y['rwdi'][:4], y['mai_mean'], z['mai_mean'])
nd = [300000, M, M, M, M, 700000] + [500000] * 8
print('14', year(2021, a, a, nd, [w] * 14, 12)['gpp'][:5], year(2021, a, a, nd, [w] * 14, 12, again=0)['gpp'][:5])
rng = random.Random(1); worst = 0
for _ in range(20000):
    t = rng.randint(180000, 340000); W = (rng.randint(0, 600000), t, t - rng.randint(0, 9000), rng.randint(0, 4000000), rng.randint(40000, 110000)); n = rng.randint(0, 1000000); k = rng.randint(1, 17); r = line(k, 0)
    c = W[1] / 1000 - 273.15; q = W[3] / 1e8; v = max(0, 611.2 * math.exp(17.67 * c / (c + 243.5)) - W[4] * q / (.622 + .378 * q))
    cl = lambda x: max(0, min(1, x))
    d = W[0] / 1000 * .0864 * .45 * cl(1.24 * n / 1e6 - .168) * r[0] / 1000 * cl((W[2] / 1000 - 273.15 - r[1] / 100) / ((r[2] - r[1]) / 100)) * cl((r[4] - v) / (r[4] - r[3])) * 1e6
    worst = max(worst, abs(d - float(gpp_exact(*W, n, r))))
print('double against exact, millionths:', worst)
print('largest GPP', 2000000 / 1000 * .0864 * .45 * 1.281, 'gC; change for 1 Pa, at most', 2000 * .0864 * .45 * max(r[0] / 1000 / (r[4] - r[3]) for r in list(TABLE.values()) + [GRASS]))
print('neighbours:', {(max(1, 0), min(d), max(d)) for d in [[(__import__('datetime').date(y + (m + k - 1) // 12, (m + k - 1) % 12 + 1, 16) - __import__('datetime').date(y, m, 16)).days for y in range(2000, 2030) for m in range(1, 13)] for k in (1, 2)]})
