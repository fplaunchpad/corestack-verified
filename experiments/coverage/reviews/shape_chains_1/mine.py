"""Sections 2 and 3 of rule_2.md, written from the rule alone. Units of 10^-15 degree. None is M."""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from functools import lru_cache
import math
getcontext().prec = 60
U = 10**15
def near(v): return math.floor(F(v) + F(1, 2))
def pi():
    def at(n):
        s = t = D(1)/n; k = 1; q = n*n
        while abs(t) > D(10)**-58:
            t = -t/q; k += 2; s += t/k
        return s
    return 4*(4*at(5) - at(239))
PI = pi()
def sin(x):
    s = t = x; k = 1
    while abs(t) > D(10)**-58:
        t = -t*x*x/((k+1)*(k+2)); k += 2; s += t
    return s
fl = 1/D('298.257223563'); E2 = fl*(2-fl); EE = E2.sqrt()
def z(t): return (t/(1-E2*t*t) + (((1+EE*t)/(1-EE*t)).ln()/2)/EE)/2
@lru_cache(None)
def K(j):
    a = D(6378137)
    v = D(10)**4*(PI/180000)*a*a*(1-E2)*(z(sin(D(j+1)/100*PI/180)) - z(sin(D(j)/100*PI/180)))
    return int((v + D('0.5')).to_integral_value(rounding='ROUND_FLOOR'))
STRIP = U//100
def edges(ring): return [(ring[i], ring[(i+1) % len(ring)]) for i in range(len(ring))]
def area(outline):
    parts = [[e for r in p for e in edges(r) if e[0][1] != e[1][1]] for p in outline]
    al = [e for p in parts for e in p]
    if not al: return F(0)
    ys = {F(p[1]) for e in al for p in e}
    lo, hi = min(ys), max(ys)
    for j in range(int(lo)//STRIP, int(hi)//STRIP + 2):
        if lo < j*STRIP < hi: ys.add(F(j*STRIP))
    for i, (a, b) in enumerate(al):
        for c, d in al[:i]:
            rx, ry, sx, sy = b[0]-a[0], b[1]-a[1], d[0]-c[0], d[1]-c[1]
            q = rx*sy - ry*sx
            if q:
                t = F((c[0]-a[0])*sy - (c[1]-a[1])*sx, q); u = F((c[0]-a[0])*ry - (c[1]-a[1])*rx, q)
                if 0 <= t <= 1 and 0 <= u <= 1: ys.add(a[1] + t*ry)
    ys = sorted(ys); tot = F(0)
    for s, n in zip(ys, ys[1:]):
        m = (s+n)/2; iv = []
        for p in parts:
            xs = sorted(a[0] + (m-a[1])*(b[0]-a[0])/F(b[1]-a[1]) for a, b in p if min(a[1], b[1]) < m < max(a[1], b[1]))
            iv += list(zip(xs[::2], xs[1::2]))
        iv.sort(); w = F(0); end = None
        for l, r in iv:
            if end is None or l > end: w += r-l; end = r
            elif r > end: w += r-end; end = r
        tot += w*(n-s)*100000*K(math.floor(m/STRIP))
    return tot/(U*U)
def inring(p, r):
    c = 0
    for a, b in edges(r):
        if (a[1] > p[1]) != (b[1] > p[1]):
            if a[0] + F((p[1]-a[1])*(b[0]-a[0]), b[1]-a[1]) > p[0]: c ^= 1
    return c
def isin(p, o): return any(sum(inring(p, r) for r in part) % 2 for part in o)
def onedge(p, o):
    for part in o:
        for r in part:
            for a, b in edges(r):
                if (b[0]-a[0])*(p[1]-a[1]) == (b[1]-a[1])*(p[0]-a[0]) and min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]): return True
    return False
def centre(o):
    T = [0, 0, 0]
    for part in o:
        for i, r in enumerate(part):
            A = X = Y = 0
            for a, b in edges(r):
                t = a[0]*b[1] - b[0]*a[1]; A += t; X += (a[0]+b[0])*t; Y += (a[1]+b[1])*t
            if A == 0: continue
            s = (1 if A > 0 else -1)*(1 if i == 0 else -1)
            T[0] += s*A; T[1] += s*X; T[2] += s*Y
    if T[0] <= 0: return None
    return near(F(T[1], 3*T[0]*10**6)), near(F(T[2], 3*T[0]*10**6))
def okpos(p): return abs(p[0]) <= 180*U and abs(p[1]) <= 60*U
def corners(o): return (c for p in o for r in p for c in r)
def large(source, least, outs, stored):
    if source not in ('column', 'each', 'drawn') or not 0 <= least <= 10**17: return 'Argument'
    if len(outs) != len(stored) or len(outs) > 10**6: return 'Size'
    if any(not okpos(c) for o in outs if o is not None for c in corners(o)): return 'Range'
    if any(s is not None and not 0 <= s <= 10**17 for s in stored): return 'Range'
    dr = [None if o is None else area(o) for o in outs]
    known = any(d and s is not None for d, s in zip(dr, stored))
    keep, lines = [], []
    for i, (d, s) in enumerate(zip(dr, stored), 1):
        if d is None: lines.append((1, None)); continue
        if d == 0: lines.append((2, None)); continue
        a = d if source == 'drawn' else (s if s is not None else d) if source == 'each' else (s if known else d)
        if a is None: lines.append((3, None)); continue
        if a <= least: lines.append((4, near(a))); continue
        lines.append((0, near(a))); keep.append(i)
    return keep, lines
def villages(pick, among, sheds, sett, wells):
    if pick not in ('largest', 'first') or among not in ('chosen', 'all'): return 'Argument'
    if any(not 1 <= n <= 10**9 or any(not okpos(c) for c in corners(o)) for n, o in sheds): return 'Range'
    if any(p is not None and not okpos(p) for p in sett+wells): return 'Range'
    reg = {}
    for n, o in sheds: reg.setdefault(n, []).extend(o)
    def place(p, names):
        if p is None: return 3, 0
        c = [n for n in names if (isin(p, reg[n]) or (pick == 'first' and onedge(p, reg[n])))]
        if not c: return 2, 0
        return 1, (c[0] if pick == 'first' else min(c))
    s = [place(p, list(reg)) for p in sett]
    ch = {n for k, n in s if k == 1}
    w = [place(p, [n for n in reg if among == 'all' or n in ch]) for p in wells]
    return s, [(n, centre(reg[n])) for n in sorted(ch)], centre([p for n in reg if n in ch for p in reg[n]]), w
