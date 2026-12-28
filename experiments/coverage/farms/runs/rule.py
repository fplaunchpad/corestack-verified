"""The rules of rule_1.md and rule_2.md in exact fractions. The author of the second program should not open this file.
Arguments have the defaults of CoRE Stack where the rule offers them. Ranges are not checked. None is missing."""
from fractions import Fraction as F
from math import floor
import datetime as dt
DAY = 86400; EPOCH = dt.date(1970, 1, 1)
def near(v): return floor(F(v) + F(1, 2))
def day(y, m, d): return (dt.date(y, m, d) - EPOCH).days

# rule 1, section 2 -------------------------------------------------------------------------------
def edges(shapes):
    for s in shapes:
        for part in s:
            for ring in part:
                for a, b in zip(ring, ring[1:] + ring[:1]): yield a, b
def hull(pts):
    p = sorted(set(pts)); half = []
    for q in (p, p[::-1]):
        h = []
        for c in q:
            while len(h) > 1 and (h[-1][0]-h[-2][0])*(c[1]-h[-2][1]) - (h[-1][1]-h[-2][1])*(c[0]-h[-2][0]) <= 0: h.pop()
            h.append(c)
        half += h[:-1]
    return half
def on(p, a, b):
    return (b[0]-a[0])*(p[1]-a[1]) == (b[1]-a[1])*(p[0]-a[0]) and min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
def in_ring(p, r):
    odd = False
    for a, b in zip(r, r[1:] + r[:1]):
        if (a[1] > p[1]) != (b[1] > p[1]) and a[0] + F((b[0]-a[0])*(p[1]-a[1]), b[1]-a[1]) > p[0]: odd = not odd
    return odd
def inside(p, shapes):
    return any(sum(in_ring(p, r) for r in part) % 2 for s in shapes for part in s) or any(on(p, a, b) for a, b in edges(shapes))
def closed(p, shapes, t):
    """0 outside, 1 in a watershed, 2 in a gap that is closed."""
    if inside(p, shapes): return 1
    if t == 0: return 0
    # is every centre within t of p, along both axes, within t of a point of the watersheds?
    box = (p[0]-t, p[1]-t, p[0]+t, p[1]+t)
    near_ = [e for e in edges(shapes) if max(e[0][0], e[1][0]) >= box[0]-t and min(e[0][0], e[1][0]) <= box[2]+t and max(e[0][1], e[1][1]) >= box[1]-t and min(e[0][1], e[1][1]) <= box[3]+t]
    hexes = [hull([(q[0]+i*t, q[1]+j*t) for q in e for i in (-1, 1) for j in (-1, 1)]) for e in near_]
    lines = [(a, b) for h in hexes for a, b in zip(h, h[1:] + h[:1])] + list(edges(shapes)) + [((x, box[1]), (x, box[3])) for x in (box[0], box[2])]
    ys = {F(box[1]), F(box[3])}
    for a, b in lines: ys |= {F(a[1]), F(b[1])}
    for i, (a, b) in enumerate(lines):
        for c, d in lines[:i]:
            k = (b[0]-a[0])*(d[1]-c[1]) - (b[1]-a[1])*(d[0]-c[0])
            if k:
                u = F((c[0]-a[0])*(d[1]-c[1]) - (c[1]-a[1])*(d[0]-c[0]), k)
                if 0 <= u <= 1: ys.add(a[1] + u*(b[1]-a[1]))
    ys = sorted(y for y in ys if box[1] <= y <= box[3])
    for lo, hi in zip(ys, ys[1:]):
        y = (lo+hi)/2; cut = []
        def xs(r): return sorted(a[0] + F((b[0]-a[0]))*(y-a[1])/(b[1]-a[1]) for a, b in zip(r, r[1:]+r[:1]) if (a[1] > y) != (b[1] > y))
        for h in hexes:
            x = xs(h)
            if x: cut.append((x[0], x[-1]))
        for s in shapes:
            for part in s:
                x = sorted(v for r in part for v in xs(r)); cut += list(zip(x[::2], x[1::2]))
        at = F(box[0])
        for l, r in sorted(cut):
            if l > at: break
            at = max(at, r)
        if at < box[2]: return 0
    return 2

# rule 1, section 3 to 6 --------------------------------------------------------------------------
def high(v): return (1, 0) if v is None else (0, -v)            # larger first, missing last
def records(rs, cut=0, blank='one'):
    """rs: (farm, inside, when, sure, area)."""
    best, many, lost = {}, {}, 0
    for i, (f, ins, w, c, a) in enumerate(rs):
        if cut and not ins: continue
        if f == 0 and blank == 'drop': lost += 1; continue
        k = (high(w), high(c), high(a), i); many[f] = many.get(f, 0) + 1
        if f not in best or k < best[f]: best[f] = k
    keep = {k[3] for k in best.values()}
    return [int(i in keep) for i in range(len(rs))], sum(n > 1 for n in many.values()), lost
def year(s, e, shift=0):
    if e <= s: return None
    best = None
    for y in range(1898, 2102):
        a, b = day(y, 7, 1)*DAY - shift, day(y+1, 7, 1)*DAY - shift
        o = min(e, b) - max(s, a)
        if o > 0 and (best is None or o > best[1]): best = (y, o)
    return best
def crops(ps, shift=0, first='long'):
    """ps: (farm, start, end, crops, confidences)."""
    out = {}
    for i, (f, s, e, c, q) in enumerate(ps):
        if f == 0 or c[0] == 0 or e <= s: continue
        y, o = year(s, e, shift)
        k = (-o, high(q[0]), s, i) if first == 'long' else (high(q[0]), -o, s, i)
        n = out.get((f, y), (None, 0)); out[f, y] = (min(k, n[0]) if n[0] else k, n[1] + 1)
    r = []
    for (f, y), (k, n) in sorted(out.items()):
        p = ps[k[3]]; r.append((f, y, k[3] + 1, p[3], p[4], (p[1]+shift)//DAY, (p[2]+shift)//DAY, year(p[1], p[2], shift)[1], n))
    return r
def series(first, last):
    w = []; s = first
    while s + 364 <= last: w.append((s, s+364, (EPOCH + dt.timedelta(s)).year)); s += 364
    return w, s, [first + 14*j for j in range(26*len(w) + 1)] if w else []

# rule 2 ------------------------------------------------------------------------------------------
MONTHS = [7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6]
def table():
    from decimal import Decimal as D, getcontext
    getcontext().prec = 50; r3 = D(3).sqrt()/2; h = D(1)/2
    sin = [None, h, r3, D(1), r3, h, D(0), -h, -r3, D(-1), -r3, -h, D(0)]
    cos = [None, r3, h, D(0), -h, -r3, D(-1), -r3, -h, D(0), h, r3, D(1)]
    return [None] + [int(((D('0.65') - D('0.0819421836584')*sin[m] - D('0.47')*cos[m])*10**10 + h).to_integral_value('ROUND_FLOOR')) for m in range(1, 13)]
K = table()
def mosaic(zones, low='mark', by='band', mark=-9_999_000_000):
    """zones[k][band][pixel]."""
    ok = lambda v: v is not None and (v > mark if low == 'mark' else v >= 0)
    B, P = len(zones[0]), len(zones[0][0]); val = [[None]*P for _ in range(B)]; src = [[0]*P for _ in range(B)]
    for p in range(P):
        for b in range(B):
            k = next((k for k, z in enumerate(zones) if (ok(z[b][p]) if by == 'band' else any(ok(z[c][p]) for c in range(B)))), None)
            if k is not None and ok(zones[k][b][p]): val[b][p] = zones[k][b][p]; src[b][p] = k + 1
    return val, src
def days(y, m):
    y += m < 7; return (dt.date(y + (m == 12), m % 12 + 1, 1) - dt.date(y, m, 1)).days
def correct(y, aet, x, gaps='skip'):
    """aet from July, in 10^-4 mm a day. Exact values are in 10^-14 mm."""
    c = [None if a is None or x is None else a*10**10 + x*K[m] for a, m in zip(aet, MONTHS)]
    d = [days(y, m) for m in MONTHS]; n = sum(v is not None for v in c)
    s = sum(v*k for v, k in zip(c, d) if v is not None); t = sum(k for v, k in zip(c, d) if v is not None)
    year_ = None if n == 0 or (gaps == 'empty' and n < 12) else F(s*sum(d), t) if gaps == 'scale' else F(s)
    return c, year_, n
def out4(v): return None if v is None else near(F(v)/10**10)
def mai(aet, pet, c, aet_year, pet_year, c_year, water='mixed', decide='rounded', annual='band'):
    m, k, capped = [], [], 0
    for a, p, v in zip(aet, pet, c):
        w = a*10**10 if water == 'raw' and a is not None else None if water == 'raw' else v if v is not None or water == 'only' or a is None else a*10**10
        if w is None or not p: m.append(None); k.append(None); continue
        r = F(w, p*10**10); capped += r > 1; r = min(r, F(1)); q = near(r*10**4)
        z = r*10**4 if decide == 'exact' else q
        m.append(q); k.append(2 if z <= 2500 else 1 if z <= 5000 else 0)
    w = None if aet_year is None and annual == 'band' else aet_year*10**10 if annual == 'band' else c_year
    yr = None if w is None or not pet_year else near(min(F(w)/(pet_year*10**10), F(1))*10**4)
    s = [v for v in m[:4] if v is not None]
    return m, k, yr, near(F(sum(s), len(s))) if s else None, capped
def figures(ys, chosen, n):
    if n == 0: return ('no data', 0, 0, None, None)
    if not chosen: return ('none', n, 0, None, None)
    d = len(chosen); mean = sum(F(sum(v), len(v)) for v in chosen)
    return ('drought', n, d, near(F(100*n, d)), near(mean/d))
def drought(ys, need=1, dry=1, kind='mode'):
    """ys: for each year four values and four classes, July to October."""
    have = []
    for m, k in ys:
        v = [(a, b) for a, b in zip(m, k) if a is not None]
        if len(v) >= need: have.append(v)
    n = len(have); val = lambda h: [[a for a, _ in v] for v in h]
    def type_(v):
        c = [sum(b == j for _, b in v) for j in range(3)]
        return max(b for _, b in v) if kind == 'worst' else max(range(3), key=lambda j: (c[j], j))
    return (figures(ys, val([v for v in have if sum(b > 0 for _, b in v) >= dry]), n),
            *(figures(ys, val([v for v in have if type_(v) == j]), n) for j in (1, 2)))
