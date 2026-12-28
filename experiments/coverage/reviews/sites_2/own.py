"""own.py: figures, classes and directions with gaps by our own reading, on made-up numbers with the values that a program could treat specially."""
import inputs, random, struct
from fractions import Fraction as F
from exact import want
from inputs import M, run, good
r = random.Random(11); bad = n = 0
def up(q): return (2*q.numerator + q.denominator)//(2*q.denominator)
special = [0, -1, 1, -9999, -9_999_000_000, -999_000_000, -32768_000000, 255, 65535, 4294967295, 100_001, 10**13, -10**13, M]
for size in [1, 2, 3, 5, 9]*60 + [99_999, 100_000, 100_001, 100_002, 999_999, 1_000_000, 1_000_001]:
    v = [r.choice(special) if r.random() < .5 else r.randint(-10**7, 10**7) for _ in range(size)]; w = [r.choice([1, 2, 10**12, r.randint(1, 10**6)]) for _ in v]; zero = r.randint(0, 1); p = r.randint(0, 100)
    k = sorted((a, b) for a, b in zip(v, w) if a != M and (a or not zero)); W = sum(w); K = sum(b for _, b in k)
    if k:
        t = F(p*(len(k)-1), 100); q = t.numerator//t.denominator; hi = k[min(q+1, len(k)-1)][0]
        want_ = [len(k), up(F(K*10**6, W)), up(F(sum(a*b for a, b in k), K*100)), k[0][0], up((k[q][0] + (t-q)*(hi-k[q][0]))/100)]
    else: want_ = [0, 0, '-', '-', '-']
    got = run(good, [1, zero, p*10**6, size] + v + w); n += 1
    if got != ['0'] + [str(x) for x in want_]: bad += 1; print('WRONG figures', size, zero, p, v[:5], w[:5], got, want_) if bad < 5 else None
for size in [1, 2, 3, 6]*60 + [100_000, 100_001, 1_000_001]:
    t = r.randint(1, 6); v = [r.choice([0, 1, 2, 3, 7, 8, 13, 14, -1, -9999, M, 1000, 10**6]) for _ in range(size)]; w = [r.choice([1, 1, 2, 10**12]) for _ in v]; zero, after = r.randint(0, 1), r.randint(0, 1)
    codes = {1: range(1, 4), 2: range(1, 14), 3: range(1, 8), 4: range(0, 7), 5: range(1, 8), 6: range(1, 8)}[t]; s = {}
    for a, b in zip(v, w):
        if a != M and (a or not zero) and (after or a in codes): s[a] = s.get(a, 0) + b
    x = min(s, key=lambda a: (-s[a], a)) if s else None; x = '-' if x is None or x not in codes else str(x)
    got = run(good, [2, zero, t, after, size] + v + w); n += 1
    if got != ['0', x]: bad += 1; print('WRONG class', size, t, zero, after, v[:6], got, x)
for _ in range(400):
    h, w = r.randint(1, 5), r.randint(1, 5); H = [r.choice([0, -9999, -1, 1, M, M, r.randint(-10**5, 10**6)]) for _ in range(h*w)]; e = [r.randint(1000, 10**6) for _ in range(h)]; s = [r.randint(1000, 10**6) for _ in range(h)]
    got = run(good, [7, h, w, h, h, h, w] + e + s + H); g = lambda a, b: H[a*w+b] if 0 <= a < h and 0 <= b < w else M
    for i in range(h):
        for j in range(w):
            def way(a, b, side):
                c = g(i, j)
                return (a-b, 2*side) if a != M and b != M else (a-c, side) if a != M else (c-b, side) if b != M else None
            x, y = way(g(i, j-1), g(i, j+1), e[i]), way(g(i+1, j), g(i-1, j), s[i]); q = got[i*w+j]; n += 1
            if g(i, j) == M or not x or not y: ok = q == (9, 2, 4294967295)
            elif x[0] == y[0] == 0: ok = q == (8, 2, 4294967295)
            else: d = want(x[0]*y[1], y[0]*x[1]); ok = q == (d[0], 1, d[1])
            if not ok: bad += 1; print('WRONG direction', h, w, i, j, q)
print(n, 'answers,', bad, 'other than ours')
