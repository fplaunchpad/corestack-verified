"""The rule from its words, for a comparison: own.py PROGRAM COUNT SEED. Exact fractions, and 90 decimal digits. The chance above an edge comes from the
trapezoidal sum for the complementary error function, which no other program here uses. Reason 5 is taken as right where the rule allows it."""
import random, subprocess, sys, tempfile, pathlib, math, collections
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
getcontext().prec = 90
def d(q): q = F(q); return D(q.numerator) / D(q.denominator)
def pi_():
    a, b, t, p = D(1), 1 / D(2).sqrt(), D(1) / 4, D(1)
    for _ in range(8): n = (a + b) / 2; b = (a * b).sqrt(); t -= p * (a - n) ** 2; a = n; p *= 2
    return (a + b) ** 2 / (4 * t)
PI = pi_()
def sin(x):
    if abs(x) > D('0.01'): s = sin(x / 3); return 3 * s - 4 * s ** 3
    s, u, n = D(0), x, 1
    while abs(u) > D(10) ** -95: s += u; u *= -x * x / ((n + 1) * (n + 2)); n += 2
    return s
H = D(1) / 5
@lru_cache(None)
def big_lambda(e):
    """ln (N / (1 - N)) at a fraction e."""
    if e == 0: return D(0)
    if e < 0: return -big_lambda(-e)
    x = d(e) / D(2).sqrt(); s = 1 / (x * x); k = 1
    while True:
        u = 2 * (-(k * H) ** 2).exp() / ((k * H) ** 2 + x * x); s += u; k += 1
        if u < D(10) ** -95: break
    q = (H * x / PI * (-x * x).exp() * s + 2 / (1 - (2 * PI * x / H).exp())) / 2
    return ((1 - q) / q).ln()
def means(l):
    m = len(l); l1 = F(sum(l), m)
    if m <= 24:
        p = [max(x) - min(x) for x in combinations(l, 2)]; th = [max(x) - 2 * sorted(x)[1] + min(x) for x in combinations(l, 3)]
        return l1, F(sum(p), len(p)) / 2, F(sum(th), len(th)) / 3
    x = sorted(l); b1 = F(sum(i * v for i, v in enumerate(x)), m * (m - 1)); b2 = F(sum(i * (i - 1) * v for i, v in enumerate(x)), m * (m - 1) * (m - 2))
    return l1, 2 * b1 - l1, 6 * b2 - 6 * b1 + l1
def month(s, ref, least, a, b, far, near):
    """index, reason, cut; near is told how close E is to an edge of the rule."""
    if s is None: return None, 1, 0
    if len(ref) < least: return None, 2, 0
    if len(set(ref)) == 1: return None, 3, 0
    x = sorted(ref)
    if x[0] == x[-2] or x[1] == x[-1]: return None, 4, 0
    l1, l2, l3 = means(ref); t = l3 / l2; assert -1 < t < 1
    y = (s - l1) / l2; r = 1 + t * y
    if t and r <= 0: return (-far if t > 0 else far), 0, 1
    E = d(y) if t == 0 else ((PI * d(t) / sin(PI * d(t))).ln() + d(r).ln()) / d(t)
    lo, hi = -far - 1, far + 2; edge = lambda k: big_lambda(F((2 * k - 1) * b, 2 * a))
    while hi - lo > 1:
        k = (lo + hi) // 2; g = edge(k); near.append(abs(g - E))
        if E >= g: lo = k
        else: hi = k
    return max(-far, min(far, lo)), 0, int(not -far <= lo <= far)
def answer(q):
    """The values, and for each entry whether reason 5 is allowed."""
    first, a_, z_, least, a, b, far, *v = q; n = len(v)
    if not any(n == 12 * Y + 6 for Y in range(1, 201)): return [11], []
    if not (0 < first < 9001 and 0 < a_ < 10000 and 0 < z_ < 10000 and a_ <= z_): return [12], []
    if any(x is not None and not -10 ** 9 <= x <= 10 ** 9 for x in v): return [13], []
    if least not in range(4, 201): return [14], []
    if a not in range(1, 1001) or b not in range(1, 1001): return [15], []
    if not 1 <= far <= F(8 * a, b): return [16], []
    Y = (n - 6) // 12; out = [0]; five = []
    date = lambda i: (first + i // 12, i % 12 + 1)
    for K in (1, 3, 12):
        s = {}
        for i in range(n):
            part = [v[j] if j >= 0 else None for j in range(i - K + 1, i + 1)]; s[date(i)] = None if None in part else sum(part)
        shown = [(y, m) for y in range(first, first + Y) for m in range(1, 13) if K == 1 or m % 3 == 0] if K < 12 else [(y, 6) for y in range(first + 1, first + Y + 1)]
        for y, m in shown:
            ref = [s[u, m] for u in range(max(a_, first), min(z_, first + Y) + 1) if s.get((u, m)) is not None]; near = []
            out += [*month(s[y, m], ref, least, a, b, far, near), len(ref)]; five.append(bool(near) and min(near) <= D(10) ** -12)
    return out, five
def fraction(x, most):
    """The best fraction of a decimal with a denominator up to `most`."""
    return F(int(x * 10 ** 60), 10 ** 60).limit_denominator(most)
def questions(n, seed):
    R = random.Random(seed); c = R.choice; G = 10 ** 9
    for i in range(n):
        Y = c((1, 3, 4, 5, 6, 8, 12, 21, 30)); first = c((2001, 2004, 1, 9000)); kind = c(('even', 'few', 'far', 'skew', 'large', 'edge', 'edge', 'zero', 'one'))
        a, b, far = c(((100, 1, 800), (100, 1, 300), (100, 1, 12), (1, 1, 8), (10, 1, 77), (1000, 7, 1142), (3, 2, 12), (1, 8, 1), (500, 5, 800), (999, 1000, 7), (200, 2, 799), (300, 3, 5)))
        pick = {'even': lambda: R.randint(-300, 300), 'few': lambda: R.randint(0, 2), 'far': lambda: c((0, 0, 1, G)) * c((1, 1, -1)), 'skew': lambda: R.randint(1, 30) ** 6, 'large': lambda: R.randint(-G, G), 'zero': lambda: 0, 'one': lambda: c((5,) * 9 + (6,)), 'edge': lambda: R.randint(-5, 5)}[kind]
        v = [pick() for _ in range(12 * Y + 6)]; q = [first, first, first + Y, 4, a, b, far]
        if kind == 'edge' and Y >= 5:
            # t is 0 and the sum p of the last January has E = p / u, near the edge of k.
            k = c((-far, far + 1, 1, 0, R.randint(-far, far))); f = fraction(big_lambda(F((2 * k - 1) * b, 2 * a)), c((10 ** 4, 10 ** 6, 10 ** 8))); u = f.denominator * 2
            for j, w in enumerate((-3 * u // 2, -3 * u // 2, 3 * u // 2, 3 * u // 2)): v[12 * j] = w
            for w in range(4, Y + 1): v[12 * w] = 2 * f.numerator + c((0, 0, 1, -1)) if w == 4 else 0
            q[2] = first + 3
            if max(map(abs, v)) > G: continue
        else:
            q[1] = max(1, first + c((0, 0, 0, 1, -2, 60))); q[2] = max(1, q[1] + c((Y, Y, Y - 1, Y - 2, 200, 0))); q[3] = c((4, 4, 4, 5, 20, 200))
            if Y > 1 and R.random() < .3: j = 12 * R.randrange(Y); w = R.randrange(12); v[w::12] = [v[w]] * len(v[w::12]); v[j + w] += c((0, 1, -1, 7))
            v = [None if R.random() < q_ else x for q_ in (c((0, 0, .02, .4)),) for x in v]
        for _ in range(c((0, 0, 0, 0, 0, 1, 2, 3))):
            w = R.randrange(8)
            if w == 7: v = v[:c((0, 6, 12, len(v) - 1))] if R.random() < .5 else v + [0]
            else: q[w] = c((0, -1, 3, 201, 1001, 10 ** 4, 9001, q[w] + 1, q[w] - 1))
            if v and R.random() < .3: v[R.randrange(len(v))] = c((G + 1, -G - 1, G, -G))
        yield q + v
def main(program, count, seed):
    qs = list(questions(count, seed)); done = collections.Counter(); bad = 0
    with tempfile.TemporaryDirectory() as t:
        i, o = pathlib.Path(t, 'i'), pathlib.Path(t, 'o'); i.write_text(''.join(' '.join('M' if x is None else str(x) for x in q) + '\n' for q in qs)); subprocess.run([program, i, o], check=True, capture_output=True)
        for q, line in zip(qs, o.read_text().split('\n')[:-1], strict=True):
            got = [None if w == 'M' else int(w) for w in line.split()]; want, five = answer(q); done[f'first value {want[0]}'] += 1
            for j, may in enumerate(five):
                e = 1 + 4 * j; done[f'reason {got[e + 1]}'] += 1; done['5 is allowed'] += may; done['cut'] += got[e + 2]
                if got[e + 1] == 5 and may: got[e:e + 4] = want[e:e + 4]
            if got != want: bad += 1; print('DIFFERS', q[:7], len(q) - 7, [(j, x, y) for j, (x, y) in enumerate(zip(got, want)) if x != y][:3])
    print(dict(sorted(done.items())), len(qs), 'questions', bad, 'differ'); return bad
if __name__ == '__main__': sys.exit(main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3])) > 0)
