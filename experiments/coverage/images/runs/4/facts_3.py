"""An index that lies exactly on a limit, made from whole reflectances as the project does it: divided by 10,000 and then `normalizedDifference`. And the rounding to a millionth, for all pairs of a limit."""
from made import *
from fractions import Fraction as F
begin(); LIM = {'0.15': F(3, 20), '0.25': F(1, 4), '0.3': F(3, 10), '0.5': F(1, 2)}; out = {}
def pair(q, k): return k * (q.denominator + q.numerator), k * (q.denominator - q.numerator)
for name, q in LIM.items():
    p = [pair(q, k) for k in (1, 3, 7, 11, 29, 37, 50, 97, 101, 113, 131, 149, 151, 163, 199, 211, 223, 239, 251, 263)] if q.denominator > 5 else [pair(q, 37 * k) for k in range(1, 21)]
    i = lambda: ee.Image.cat([row([x for x, _ in p], 'n'), row([y for _, y in p], 'r')]).toInt().toUint16().divide(10000).normalizedDifference(['n', 'r'])
    got = ask_row('exactly ' + name, lambda: ee.Image.cat([i().lt(float(name)).rename('below'), i().gt(float(name)).rename('above')]), 20, ['below', 'above']); print(name, 'below', sum(got[0]), 'above', sum(got[1]), 'of 20')
near = lambda a, s: (2 * a * 10 ** 6 + s) // (2 * s)
bad = [(str(q), a, s) for q in LIM.values() for s in range(1, 100000) for a in range(int(q * s) - 1, int(q * s) + 3) if ((a * q.denominator > q.numerator * s) - (a * q.denominator < q.numerator * s)) != ((near(a, s) > q * 10 ** 6) - (near(a, s) < q * 10 ** 6))]
print('pairs with a sum below 100,000 whose side of a limit the rounding changes', len(bad), bad[:3]); print(total())
