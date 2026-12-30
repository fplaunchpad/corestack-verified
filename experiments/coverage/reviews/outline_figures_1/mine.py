"""The reviewer's own program for sections 2 and 3 of rule_3.md, from the words of the rule, and a maker of questions.
mine.py ask SEED COUNT FILE   writes questions;  mine.py answer FILE   prints the answers;  mine.py compare FILE OUT  compares with what the program gave."""
import sys, random
from fractions import Fraction as F
from math import isqrt
from decimal import Decimal as D, getcontext, ROUND_FLOOR
getcontext().prec = 140
class mp:
    """sine, cosine, atanh and pi in decimals, by their series"""
    @staticmethod
    def acot(n):
        t = s = D(1)/n; k = 1; g = 1
        while abs(t) > D(10)**-138: t = t/(n*n); k += 2; g = -g; s += g*t/k
        return s
    @staticmethod
    def ser(x, t, k):
        s = t
        while abs(t) > D(10)**-138: t = -t*x*x/((k + 1)*(k + 2)); k += 2; s += t
        return s
    sin = staticmethod(lambda x: mp.ser(x, x, 1)); cos = staticmethod(lambda x: mp.ser(x, D(1), 0)); sqrt = staticmethod(lambda x: x.sqrt())
    atanh = staticmethod(lambda x: ((1 + x)/(1 - x)).ln()/2); mpf = D; floor = staticmethod(lambda v: v.to_integral_value(rounding=ROUND_FLOOR))
mp.pi = 4*(4*mp.acot(5) - mp.acot(239))
U = 10**15
def nearest(v): return (2*v.numerator + v.denominator)//(2*v.denominator) if isinstance(v, F) else v
def near_mp(v): return int(mp.floor(v + mp.mpf(1)/2))
a_ = mp.mpf(6378137000); f_ = 1/mp.mpf('298.257223563'); e2 = f_*(2 - f_); e_ = mp.sqrt(e2)
def scales(lat9):
    p = mp.mpf(lat9)/10**9*mp.pi/180; w = 1 - e2*mp.sin(p)**2
    return near_mp(mp.pi/180*a_*mp.cos(p)/mp.sqrt(w)), near_mp(mp.pi/180*a_*(1 - e2)/(w*mp.sqrt(w)))
Kc = {}
def K(j):
    if j not in Kc:
        def z(d): t = mp.sin(mp.mpf(d)/100*mp.pi/180); return (t/(1 - e2*t*t) + mp.atanh(e_*t)/e_)/2
        Kc[j] = near_mp(10**4*(mp.pi/180000)*mp.mpf(6378137)**2*(1 - e2)*(z(j + 1) - z(j)))
    return Kc[j]
def moments(o):
    T = [0, 0, 0]
    for part in o:
        for h, ring in enumerate(part):
            A = X = Y = 0
            for i, (x, y) in enumerate(ring):
                u, v = ring[(i + 1) % len(ring)]; t = x*v - u*y; A += t; X += (x + u)*t; Y += (y + v)*t
            s = (A > 0) - (A < 0); s = -s if h else s
            T[0] += s*A; T[1] += s*X; T[2] += s*Y
    return T
def centre(o):
    A, X, Y = moments(o)
    return None if A <= 0 else (F(X, 3*A), F(Y, 3*A))
def edges(r): return [(r[i], r[(i + 1) % len(r)]) for i in range(len(r))]
def drawn(o):
    """Fraction of cm2. Between two cut latitudes no two edges cross, so the width at the middle times the height is the area there."""
    ps = [[e for r in p for e in edges(r) if e[0][1] != e[1][1]] for p in o]; al = [e for p in ps for e in p]
    if not al: return F(0)
    ys = {F(y) for e in al for y in (e[0][1], e[1][1])}; step = U//100
    lo, hi = min(ys), max(ys); ys |= {F(j*step) for j in range(int(lo//step), int(hi//step) + 2) if lo <= j*step <= hi}
    bx = sorted(((min(p[1], q[1]), max(p[1], q[1]), min(p[0], q[0]), max(p[0], q[0]), p, q) for p, q in set(al)))
    for i, m in enumerate(bx):
        for n in bx[i + 1:]:
            if n[0] >= m[1]: break
            if n[2] > m[3] or m[2] > n[3]: continue
            (x1, y1), (x2, y2) = m[4:]; (x3, y3), (x4, y4) = n[4:]
            d = (x2 - x1)*(y4 - y3) - (y2 - y1)*(x4 - x3)
            if d:
                t = F((x3 - x1)*(y4 - y3) - (y3 - y1)*(x4 - x3), d); y = y1 + t*(y2 - y1)
                if max(m[0], n[0]) < y < min(m[1], n[1]): ys.add(y)
    ys = sorted(ys); tot = F(0)
    for s, n in zip(ys, ys[1:]):
        m = (s + n)/2; iv = []
        for p in ps:
            xs = sorted(x1 + (m - y1)*F(x2 - x1, y2 - y1) for (x1, y1), (x2, y2) in p if min(y1, y2) < m < max(y1, y2))
            iv += zip(xs[::2], xs[1::2])
        iv.sort(); w = F(0); end = None
        for l, r in iv:
            if end is None or l > end: w += r - l; end = r
            elif r > end: w += r - end; end = r
        tot += w*(n - s)*100000*K(int(m//step))
    return tot/U**2
def length(p, q, kx, ky):
    n = 4*10**6*(((q[0] - p[0])*kx)**2 + ((q[1] - p[1])*ky)**2)//U**2
    return (isqrt(n) + 1)//2
PI = mp.floor(mp.pi*mp.mpf(10)**100); PI = int(PI)
def compact(P, A):
    k = 0; lo, hi = 0, 1
    ok = lambda k: (2*k - 1)**2*PI*A*10**6 <= 100*P*P*10**100
    while ok(hi): lo, hi = hi, 2*hi
    while hi - lo > 1:
        m = (lo + hi)//2
        if ok(m): lo = m
        else: hi = m
    return lo
def inr(p): return abs(p[0]) <= 180*U and abs(p[1]) <= 60*U
M = 'M'
def answer(q):
    if q[0] == 2:
        _, axis, ws, pl = q
        if axis not in (0, 1): return [11]
        if not ws: return [12]
        if any(not inr(c) for w in ws for p in w for r in p for c in r) or any(p != M and not inr(p) for p in pl): return [13]
        o = [p for w in ws for p in w]; c = centre(o); out = [0]
        for p in pl:
            if c is None: out += [M, 5]; continue
            if p == M: out += [M, 4]; continue
            ns = (p[1] > c[1]) - (p[1] < c[1]); ew = (p[0] > c[0]) - (p[0] < c[0])
            s = {(1, 0): 1, (1, 1): 2, (0, 1): 3, (-1, 1): 4, (-1, 0): 5, (-1, -1): 6, (0, -1): 7, (1, -1): 8, (0, 0): 0}[ns, ew]
            if axis == 0 and s % 2: s = 0
            out += [s, 0]
        return out + ([M, M] if c is None else [nearest(c[0]/10**6), nearest(c[1]/10**6)])
    _, area, o, st = q
    if area not in (0, 1): return [11]
    cs = [c for p in o for r in p for c in r]
    if any(not inr(c) for c in cs) or (st != M and not 0 <= st <= 10**14): return [13]
    c = centre(o)
    if c is None: return [14]
    c = [nearest(v/10**6) for v in c]
    if abs(c[0]) > 180*10**9 or abs(c[1]) > 60*10**9: return [14]
    if any(max(v) - min(v) > 2*U for v in zip(*cs)): return [14]
    kx, ky = scales(c[1]); P = sum(length(*e, kx, ky) for p in o for r in p for e in edges(r))
    A = st if area == 0 else nearest(drawn(o))
    k = [M, 4] if A == M else [M, 5] if A == 0 else [compact(P, A), 0]
    return [0, *k, nearest(F(P, 1000)), A, *c, kx, ky]
def text(q):
    out = []
    def lst(l, f): out.append(len(l)); [f(x) for x in l]
    pt = lambda p: out.extend([M] if p == M else p); ol = lambda o: lst(o, lambda p: lst(p, lambda r: lst(r, pt)))
    out += q[:2]
    if q[0] == 2: lst(q[2], ol); lst(q[3], pt)
    else: ol(q[2]); out.append(q[3])
    return ' '.join(map(str, out))
def parse(line):
    t = iter(M if w == M else int(w) for w in line.split()); n = lambda: next(t)
    def pt():
        x = n(); return M if x == M else (x, n())
    lst = lambda f: [f() for _ in range(n())]; ol = lambda: lst(lambda: lst(lambda: lst(pt)))
    k, a = n(), n()
    return (k, a, lst(ol), lst(pt)) if k == 2 else (k, a, ol(), n())
# ---- questions as real layers have them
def rect(x, y, w, h): return [(x, y), (x + w, y), (x + w, y + h), (x, y + h)]
def stairs(R, x, y, g, n):
    """the outline of a set of pixels that has no holes: column heights that wander, on a grid of g"""
    lo = [R.randint(-3, 3) for _ in range(n)]; hi = [l + R.randint(1, 9) for l in lo]; r = []
    for i in range(n): r += [(x + i*g, y + lo[i]*g), (x + (i + 1)*g, y + lo[i]*g)]
    for i in reversed(range(n)): r += [(x + (i + 1)*g, y + hi[i]*g), (x + i*g, y + hi[i]*g)]
    return r
def ring(R, x, y, s):
    k = R.randrange(9)
    if k == 0: return rect(x, y, R.randint(1, s), R.randint(1, s))
    if k < 4: g = R.choice([277777777777, 1000000000000, max(1, s//20)]); return stairs(R, x, y, g, R.randint(1, 14))
    if k == 4: return [(x + R.randint(-s, s), y + R.randint(-s, s)) for _ in range(R.randint(3, 9))]
    if k == 5: return [(x, y)]*R.randint(1, 3)
    if k == 6: return [(x, y), (x + R.randint(-s, s), y + R.randint(-s, s))]
    if k == 7: r = rect(x, y, s, R.randint(1, s)); return r + r[:1]
    r = rect(x, y, s, s); return [c for c in r for _ in range(R.randint(1, 3))]
def part(R, x, y, s):
    if R.random() < .5: return [ring(R, x, y, s)] + [ring(R, x + R.randint(-s//4, s), y + R.randint(-s//4, s), max(2, s//R.choice([2, 5, 9]))) for _ in range(R.choice([0, 0, 1, 2]))]
    p = [rect(x, y, s, s)] + [rect(x + s*(2*i + 1)//9, y + s//5, max(1, s//9), s//2) for i in range(R.choice([0, 1, 1, 2, 4]))]
    return [r if R.random() < .7 else r[::-1] for r in p]
def outline(R, x, y, s): return [part(R, x + R.randint(-s, s)*R.choice([0, 1, 1]), y + R.randint(-s, s)*R.choice([0, 1, 1]), s) for _ in range(R.choice([1, 1, 2, 2, 3, 5, 9]))]
def make(seed, count):
    R = random.Random(seed); n = 0
    while n < count:
        big = R.random() < .03
        s = R.choice([1, 2, 9, 1000, 10**7, 10**11, 10**12, 5*10**12, 10**13, 5*10**13, 2*10**14]); x = R.randint(-179*U, 179*U) if R.random() < .3 else R.randint(70*U, 90*U); y = R.randint(-58*U, 58*U) if R.random() < .3 else R.randint(8*U, 35*U)
        if R.random() < .4: g = R.choice([10**13, 10**12]); x -= x % g; y -= y % g
        if big: x = R.choice([-180*U, 180*U - s]); y = R.choice([-60*U, 60*U - s])
        if R.random() < .5:
            ws = [outline(R, x + i*s*R.choice([0, 1]), y, s) if R.random() < .9 else [] for i in range(R.choice([1, 1, 2, 3, 7, 0 if big else 4]))]
            c = centre([p for w in ws for p in w]); pl = []
            for _ in range(R.randint(0, 8)):
                if R.random() < .15: pl.append(M); continue
                d = [R.choice([0, 0, 1, -1, 5, -9, s, -s]) for _ in 'xy']; b = c or (x, y)
                pl.append(tuple(int(v//1) + e for v, e in zip(b, d)) if R.random() < .85 else (x + R.randint(-s, s), y + R.randint(-s, s)))
            q = (2, R.choice([0, 1, 1, 0, 1, 1, 0, 2 if big else 1]), ws, pl)
        else:
            o = outline(R, x, y, s)
            if R.random() < .05: o = [[rect(x, y, 2*U + R.choice([0, 0, 1]), s)]] + o[:0]
            q = (3, 1, o, M)
            z = R.random()
            if z < .55:
                r = answer(q)
                st = R.choice([M, 0, 1, 10**14, 10**14 + 1, -1, R.randint(1, 10**14)])
                if r[0] == 0 and R.random() < .8:       # an area at the limit between two k
                    c = centre(o); kx, ky = r[-2:]; P = sum(length(*e, kx, ky) for p in o for rr in p for e in edges(rr))
                    k = R.choice([1, 2, 60, 113, 200, R.randint(1, 400)]); L = 100*P*P*10**100//((2*k - 1)**2*PI*10**6)
                    st = min(L + R.choice([0, 1, -1, 0, 1]), 10**14); st = max(st, 0)
                q = (3, 0, o, st)
            elif z < .7: q = (3, 1, o, R.choice([M, 0, 5, 10**14, 10**14 + 1, -1]))
        yield q; n += 1
if __name__ == '__main__':
    m, *a = sys.argv[1:]
    if m == 'ask':
        with open(a[2], 'w') as f:
            for q in make(int(a[0]), int(a[1])): f.write(text(q) + '\n')
    elif m == 'answer': [print(*answer(parse(l))) for l in open(a[0])]
    else:
        n = bad = 0; from collections import Counter; C = Counter()
        qs, os_ = open(a[0]).read().splitlines(), open(a[1]).read().splitlines(); assert len(qs) == len(os_), (len(qs), len(os_))
        for l, o in zip(qs, os_):
            w = ' '.join(map(str, answer(parse(l)))); n += 1; C[l.split()[0] + ':' + (w.split()[0] if w[0] != '0' or l[0] == '2' else '0/' + w.split()[2])] += 1
            if w != o.strip(): bad += 1; bad < 6 and print('DIFFERS', l[:600], '\n mine', w[:300], '\n prog', o[:300])
        print(n, 'questions', bad, 'differ', dict(C))
