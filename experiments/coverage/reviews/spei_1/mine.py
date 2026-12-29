"""One reviewer's own program for section 5 of rule_8.md, from the words, and a comparison with the runner.
usage: mine.py RUNNER SEED COUNT.  Sums over all pairs and threes by a count of values, N by its series in decimals; it decides by the chance N(e) <= p and not by ln."""
import random, subprocess, sys, tempfile, pathlib
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
getcontext().prec = 90
def d(f): f = F(f); return D(f.numerator) / D(f.denominator)
def arctan_inverse(n):
    t, s, k = D(1) / n, D(0), 0
    while abs(t) > D(10) ** -95: s += t / (2 * k + 1) * (-1) ** k; t /= n * n; k += 1
    return s
PI = 4 * (4 * arctan_inverse(5) - arctan_inverse(239))
def cos_minus(x):  # sin x by halving: sin x = 3 s - 4 s^3 at x / 3
    if x > D('0.001'): s = cos_minus(x / 3); return 3 * s - 4 * s ** 3
    return x - x ** 3 / 6 + x ** 5 / 120 - x ** 7 / 5040 + x ** 9 / 362880 - x ** 11 / 39916800 + x ** 13 / 6227020800 - x ** 15 / 1307674368000 + x ** 17 / 355687428096000 - x ** 19 / D(121645100408832000) + x ** 21 / D(51090942171709440000) - x ** 23 / D(25852016738884976640000) + x ** 25 / D(15511210043330985984000000) - x ** 27 / D(10888869450418352160768000000)
@lru_cache(None)
def odds_of(e):
    """N(e) / N(-e) for a fraction e, by the alternating Taylor series of the integral."""
    if e < 0: return 1 / odds_of(-e)
    getcontext().prec = 150; x = d(e); t, s, k = x, D(0), 0
    while abs(t) > D(10) ** -140 or k < 90: s += t / (2 * k + 1); k += 1; t = -t * x * x / (2 * k)
    h = s / (2 * PI).sqrt(); out = (D('0.5') + h) / (D('0.5') - h); getcontext().prec = 90; return +out
def odds_at(top, under, l1, l2, l3, s):
    """e^E as a decimal, or 0 / None at the ends."""
    y = (s - l1) / l2; t = l3 / l2
    if t == 0: return d(y).exp()
    r = 1 + t * y
    if r <= 0: return D(0) if t > 0 else None
    u = min(abs(t), 1 - abs(t)); return ((PI * d(abs(t)) / cos_minus(PI * d(u)) * d(r)).ln() / d(t)).exp()
def moments(l):
    m = len(l); l2 = sum(abs(l[i] - l[j]) for i in range(m) for j in range(i)); l3 = 0; s = sorted(l)
    if m <= 25:
        for i in range(m):
            for j in range(i + 1, m):
                for k in range(j + 1, m): l3 += s[k] - 2 * s[j] + s[i]
    else:  # each sum is the largest, the middle one and the smallest so many times
        for i, x in enumerate(s): l3 += x * (i * (i - 1) // 2 - 2 * i * (m - 1 - i) + (m - 1 - i) * (m - 2 - i) // 2)
    return F(sum(l), m), F(l2, m * (m - 1)), F(2 * l3, m * (m - 1) * (m - 2))
def answer(q):
    first, a0, a1, least, a, b, far = q[:7]; v = q[7:]; n = len(v)
    if (n - 6) % 12 or not 1 <= (n - 6) // 12 <= 200: return [11]
    if not 0 < first <= 9000 or not 0 < a0 <= 9999 or not 0 < a1 <= 9999 or a0 > a1: return [12]
    if [x for x in v if x is not None and not -10**9 <= x <= 10**9]: return [13]
    if not 4 <= least <= 200: return [14]
    if not 0 < a <= 1000 or not 0 < b <= 1000: return [15]
    if far < 1 or F(far) > F(8 * a, b): return [16]
    Y = n // 12; out = [0]
    def total(i, K):
        if i - K + 1 < 0: return None
        w = v[i - K + 1:i + 1]; return None if None in w else sum(w)
    for K, months in ((1, [12 * y + m for y in range(Y) for m in range(12)]), (3, [12 * y + m for y in range(Y) for m in (2, 5, 8, 11)]), (12, [12 * y + 5 for y in range(1, Y + 1)])):
        kept = {}
        for i in months:
            c = i % 12
            if c not in kept:
                l = [total(12 * (y - first) + c, K) for y in range(max(a0, first), min(a1, first + Y) + 1) if 12 * (y - first) + c < n]; l = [x for x in l if x is not None]
                m = len(l); w = 2 if m < least else 3 if min(l) == max(l) else 4 if len(set(l)) == 2 and 1 in (l.count(min(l)), l.count(max(l))) else 0
                kept[c] = (m, w, moments(l) if not w else None)
            m, w, h = kept[c]; s = total(i, K)
            if s is None: out += [None, 1, 0, m]; continue
            if w: out += [None, w, 0, m]; continue
            o = odds_at(0, 0, *h, s)
            if o is None: out += [far, 0, 1, m]; continue
            if o == 0: out += [-far, 0, 1, m]; continue
            lo, hi = -far - 1, far + 2
            while hi - lo > 1:
                k = (lo + hi) // 2
                if odds_of(F((2 * k - 1) * b, 2 * a)) <= o: lo = k
                else: hi = k
            out += [min(far, max(-far, lo)), 0, int(lo in (-far - 1, far + 1)), m]
    return out
def made(r):
    c = r.choice; Y = c((1, 2, 3, 4, 5, 6, 8, 21, 21, 30)); kind = c('tie few zero edge skew wide lone flat'.split()); G = 10 ** 9; first = c((1, 2001, 2004, 9000))
    f = {'tie': lambda: r.randint(-2, 2), 'few': lambda: c((-7, 0, 0, 3)), 'zero': lambda: 0, 'edge': lambda: c((G, -G, 0)), 'skew': lambda: -r.randint(0, 40) ** 5, 'wide': lambda: r.randint(-G, G), 'lone': lambda: c((0, 0, 0, 0, 0, 1)), 'flat': lambda: 100 + r.randint(0, 1)}[kind]
    v = [f() for _ in range(12 * Y + 6)]
    if kind == 'zero' and Y > 4:  # symmetric references: t = 0; or r = 0 by the reference 0 0 18 90 and -5
        for m in range(12):
            l = c(([-3, -1, 1, 3], [0, 0, 18, 90], [0, 0, -18, -90], [-2, -2, 2, 2], [1, 2, 3, 4], [0, 0, 0, 5])); z = r.randint(1, 10 ** 6)
            for y in range(Y): v[12 * y + m] = z * (l[y] if y < 4 else c((-5, 5, 0, 1, 900, -900)))
    lost = c((0, 0, 0, .01, .1, .5)); v = [None if r.random() < lost else x for x in v]
    a, b, far = c(((100, 1, 800), (100, 1, 300), (100, 1, 1), (200, 2, 150), (1, 1, 8), (1, 8, 1), (10, 1, 80), (1000, 1, 60), (17, 3, 45), (1000, 10, 800), (999, 1000, 7)))
    a0 = max(1, first + c((0, 0, 0, 1, -2, 2))); a1 = max(a0, first + c((3, 3, Y - 1, Y, Y + 9, 0))) if kind != 'zero' else max(a0, first + 3)
    q = [first, a0, min(a1, 9999), c((4, 4, 5, 20)), a, b, far, *v]
    if r.random() < .15:  # two faults at once
        for _ in range(2):
            k = r.randrange(9)
            if k == 7: q[7 + r.randrange(len(q) - 7)] = c((G + 1, -G - 1))
            elif k == 8: q = q[:-1] if len(q) > 20 else q + [0]
            else: q[k] = c((0, -1, 9001, 10000, 3, 201, 1001, 4))
    return q
def line(q): return ' '.join('M' if x is None else str(x) for x in q)
if __name__ == '__main__':
    r = random.Random(int(sys.argv[2])); qs = [made(r) for _ in range(int(sys.argv[3]))]; count = {}; bad = 0
    with tempfile.TemporaryDirectory() as t:
        i, o = pathlib.Path(t) / 'i', pathlib.Path(t) / 'o'; i.write_text(''.join(line(q) + '\n' for q in qs)); subprocess.run([sys.argv[1], i, o], check=True, capture_output=True); got = o.read_text().splitlines()
    assert len(got) == len(qs)
    for q, g in zip(qs, got):
        w = answer(q)
        for j in ([w[0]] if w[0] else []): count[f'refused {j}'] = count.get(f'refused {j}', 0) + 1
        for j in range(1, len(w), 4): x = (w[j + 1], w[j + 2]); count[x] = count.get(x, 0) + 1
        if line(w) != g: bad += 1; print('DIFFERS', line(q)[:200], '\n', [(j, x, y) for j, (x, y) in enumerate(zip(line(w).split(), g.split())) if x != y][:4])
    print(count, bad, 'of', len(qs), 'differ')
