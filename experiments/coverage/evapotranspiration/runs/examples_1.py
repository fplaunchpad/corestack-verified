"""The examples of rule_1.md, worked out by rule_1.py."""
import datetime as dt
from rule_1 import *
D = dt.date
h = {i: [1000, 0] for i in range(24)}
print('1', day_rain(h, 0, 0), day_rain(h, 0, 1))
g = dict(h); del g[5]
print('2', day_rain(g, 0, 0), day_rain(g, 0, 0, need=20), day_rain(g, 0, 0, need=23))
two = {i: [1000 if i < 24 else 5000] for i in range(48)}
print('3', [day_rain(two, k, 0) for k in (0, 1)], day_rain(two, 0, 0, begin=3), day_rain(two, 1, 0, begin=3))
want = [D(2020, 7, 1), D(2020, 7, 2)]; gr = (780, 140, 10, 10, 3, 2); ar = (780, 120, 810, 140)
print('4', archive([[5, 0], [0, 0]], want, want, 0, gr, ar), archive([[5, 0], [0, 0]], want, want, 1, gr, ar), archive([[5, 0]], want[:1], want, 1, gr, ar), archive([[5, 0], [M, 1]], want, want, 0, gr, (779, 120, 810, 140)), archive([[5, 0], [M, 1]], want, want, 0, gr, ar), archive([[5, 0], [M, 1]], want, want, 0, gr, ar, strict=1))
ids = [1, 1, 1, 2, 0, 3]; v = [10000, M, 20001, 0, 99, M]
print('5', [daily_mean(ids, v, w) for w in (1, 2, 3, 4)], [daily_mean(ids, v, w, 1) for w in (1, 2, 3, 4)])
f = 34722222   # 3 mm a day
a, b = D(2019, 7, 1), D(2019, 7, 15)
one = lambda v: {a + dt.timedelta(k): [v] for k in range(14)}
pl = ([0], [0], None)
print('6', period_et(a, b, {}, {(2019, 7): [f]}, pl, pl, False), period_et(D(2019, 7, 29), D(2019, 8, 12), {}, {(2019, 7): [f], (2019, 8): [2 * f]}, pl, pl, False))
print('7', period_et(a, b, {}, {(2019, 7): [-5]}, pl, pl, False), period_et(a, b, {}, {(2019, 7): [-5]}, pl, pl, False, low=0), period_et(a, b, one(-5), {}, pl, pl, True))
gap = one(f); 
for k in range(4): gap[a + dt.timedelta(k)] = [M]
print('8', period_et(a, b, gap, {}, pl, pl, True), period_et(a, b, gap, {}, pl, pl, True, gap=1))
some = {k: v for k, v in one(f).items() if k.day > 4}
print('9', period_et(a, b, some, {(2019, 7): [2 * f]}, pl, pl, True), period_et(a, b, some, {}, pl, pl, True))
m = {(2019, 7): [f, 2 * f, M]}
print('10', period_et(a, b, {}, m, pl, ([0], [0, 1], [1, 9]), False), period_et(a, b, {}, m, pl, ([], [0, 1], None), False), period_et(a, b, {}, m, pl, ([], [0, 1], [900000, 100000]), False), period_et(a, b, {}, m, pl, ([2], [0, 2], None), False), period_et(a, b, {}, m, pl, ([2], [2], None), False))
print('11', change(937060, 112350, 732776), change(937060, M, 732776), well(91934, 20000000, 10000), well(-91934, 20000000, 10000), well(91934, 20000000, 4999), well(91934, 20000000, 5000), well(91934, 0, 10000), well(0, 20000000, 10000))
w = [4596700, -2326450, -5352750, 7507500, 10318200, -10526750, M]
print('12', net(w, 0), net(w, 1), net(w, 2), net(w, 3))
print('13', well(1, 666666667, 10000), well(1, 400000000, 10000), well(-1, 400000000, 10000))
