"""`evapotranspiration of a day` written from the words of rule_11.md, sections 1 to 6, rule_8.md, section 3, and places, section 2, in exact fractions.
A question is a dict: time, bands (8), place (tuple), block (4), cells, parts, short, a, b, images [(t, [17 lists])], area, zones [(n, outline)], forests [(zone, [tree])].
An outline is a list of parts, a part a list of rings, a ring a list of (x, y). A tree is a list of ('L', v) or ('S', f, limit, i, j), or a text."""
from fractions import Fraction as F
from math import floor
M = None
def within(v, a, b): return a <= v <= b

def position(p):
    if p[0] == 0:
        x, y, u = p[1:]
        if not within(u, 1, 10**18): return M
        lo, la = F(x, u), F(y, u)
    else:
        w, n, s, u, c, r = p[1:]
        if not (within(s, 1, 10**18) and within(u, 1, 10**18) and within(c, 0, 10**7) and within(r, 0, 10**7)): return M
        lo, la = F(2*w + (2*c + 1)*s, 2*u), F(2*n - (2*r + 1)*s, 2*u)
    return (lo, la) if -180 <= lo <= 180 and -60 <= la <= 60 else M

def four(q, lo, la):
    """The four cells with a weight above 0: (column, row, weight)."""
    per = 1 if q['cells'] == 'degree' else 4
    C, L = per*(lo + 180) - F(1, 2), per*(90 - la) - F(1, 2)
    k, r = floor(C), floor(L); right, down = C - k, L - r
    all4 = [(k, r + 1, (1 - right)*down), (k + 1, r + 1, right*down), (k, r, (1 - right)*(1 - down)), (k + 1, r, right*(1 - down))]
    return [c for c in all4 if c[2] > 0]

def inside(b, c, r): return b[0] <= c < b[0] + b[2] and b[1] <= r < b[1] + b[3]
def stored(b, l, c, r): return l[(r - b[1])*b[2] + c - b[0]]

def cell(q, l, c, r):
    b = q['block']
    if q['cells'] == 'quarter': return M if stored(b, l, c, r) is M else F(stored(b, l, c, r))
    top = low = F(0)
    for gr in (0, 2):
        for gc in (0, 2):
            there = [v for v in (stored(b, l, 4*c + gc + i, 4*r + gr + j) for i in (0, 1) for j in (0, 1)) if v is not M]
            if there:
                w = {1: 64, 2: 128, 3: 191, 4: 255}[len(there)] if q['parts'] == 'code' else len(there)
                top += w*F(sum(there), len(there)); low += w
    return top/low if low else M

def quantity(q, near, cells, k):
    top = low = F(0)
    for c, r, w in cells:
        v = [x for x in (cell(q, im[1][k], c, r) for im in near) if x is not M]
        if v: top += w*(sum(v)/len(v)); low += w
        elif q['short'] == 'none': return M
    return top/low if low else M

def edges(ring): return [(ring[i], ring[(i + 1) % len(ring)]) for i in range(len(ring))]
def in_outline(p, o):
    for part in o:
        n = 0
        for ring in part:
            for a, b in edges(ring):
                if (a[1] > p[1]) != (b[1] > p[1]) and a[0] + F((p[1] - a[1])*(b[0] - a[0]), b[1] - a[1]) > p[0]: n += 1
        if n % 2: return True
    return False
def meet(s, t):
    """A point in common of two closed segments, which may be single points: by clipping s to t's line and range."""
    (a, b), (c, d) = s, t
    ux, uy, vx, vy = b[0] - a[0], b[1] - a[1], d[0] - c[0], d[1] - c[1]; det = ux*vy - uy*vx; wx, wy = c[0] - a[0], c[1] - a[1]
    if det:
        p, r = F(wx*vy - wy*vx, det), F(wx*uy - wy*ux, det)
        return 0 <= p <= 1 and 0 <= r <= 1
    # parallel, or one of them a point: they meet exactly when an end of one lies on the other
    on = lambda p, a, b: (b[0]-a[0])*(p[1]-a[1]) == (b[1]-a[1])*(p[0]-a[0]) and min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
    return on(a, c, d) or on(b, c, d) or on(c, a, b) or on(d, a, b)
def touch(o, z):
    eo, ez = ([e for part in s for ring in part for e in edges(ring)] for s in (o, z))
    return any(meet(e, f) for e in eo for f in ez) or any(in_outline(e[0], z) for e in eo) or any(in_outline(e[0], o) for e in ez)

NAMES = '''MSAVI NDMI NDVI NDWI SAVI NDBI NDIIB7 Albedo LST Rainf_tavg RootMoist_inst SoilMoi0_10cm_inst CanopInt_inst AvgSurfT_inst Qair_f_inst Wind_f_inst Psurf_f_inst
SoilTMP0_10cm_inst Qsb_acc Swnet_tavg Lwnet_tavg Qg_tavg Qh_tavg Qle_tavg SWdown_f_tavg Tair_f_inst'''.split()
def of_text(t):
    """Only for texts that were written by text_of below."""
    at = {}; kids = {}
    for line in t[:-1].split('\n'):
        w = line.split(); k = int(w[0][:-1]); star = w[-1] == '*'
        at[k] = (F(w[4] if k == 1 else w[6]), star); kids[k] = None if k == 1 else (NAMES.index(w[1]), F(w[3]))
    order = list(at); place = {k: i for i, k in enumerate(order)}
    return [('L', at[k][0]*10**6) if at[k][1] else ('S', kids[2*k][0], kids[2*k][1]*10**9, place[2*k], place[2*k + 1]) for k in order]

def features(q, ws):
    b1, b2, b3, b4, b5, b6, b7, t = map(F, q['bands'])
    r = lambda u, v: F(0) if u + v == 0 else (u - v)/(u + v)
    return [M, r(b5, b6), r(b5, b4), r(b3, b5), F(3, 2)*(b5 - b4)/(b5 + b4 + F(1, 2)), r(b6, b5), r(b5, b7),
            (F('0.356')*b1 + F('0.130')*b2 + F('0.373')*b3 + F('0.085')*b4 + F('0.072')*b5 - F('0.018'))/F('1.016'), F('0.00341802')*t + 149] + [w/10**9 for w in ws]
def at_most(q, fs, f, limit):
    limit = F(limit, 10**9)
    if f: return fs[f] <= limit
    b4, b5 = q['bands'][3], q['bands'][4]; h = 2*b5 + 1 - 2*limit           # (2 B5 + 1 - root)/2 <= limit  <=>  root >= h
    return h <= 0 or (2*b5 + 1)**2 - 8*(b5 - b4) >= h*h
def leaf(q, fs, tree):
    i = 0
    while tree[i][0] == 'S': i = tree[i][3] if at_most(q, fs, tree[i][1], tree[i][2]) else tree[i][4]
    return tree[i][1]
def tree_ok(t):
    if not within(len(t), 1, 100000): return False
    named = []
    for i, n in enumerate(t):
        if n[0] == 'L':
            if not within(n[1], -10**9, 10**9): return False
        else:
            if not (within(n[1], 0, 25) and within(n[2], -10**18, 10**18) and i < n[3] < len(t) and i < n[4] < len(t)): return False
            named += n[3:5]
    return sorted(named) == list(range(1, len(t)))

def answer(q, more=None):
    corners = [c for o in [q['area']] + [z[1] for z in q['zones']] for part in o for ring in part for c in ring]
    if len(q['images']) > 100 or len(q['zones']) > 100 or len(q['forests']) > 20 or len(corners) > 10**6: return [11]
    if any(b is not M and not within(b, 0, 65535) for b in q['bands']): return [12]
    ts = [i[0] for i in q['images']]
    if not all(within(t, -10**14, 10**14) for t in [q['time']] + ts) or any(a >= b for a, b in zip(ts, ts[1:])): return [13]
    p = position(q['place'])
    if p is M: return [14]
    b = q['block']
    if not (within(b[2], 1, 400) and within(b[3], 1, 400) and 0 <= b[0] and 0 <= b[1] and b[0] + b[2] <= 1440 and b[1] + b[3] <= 600): return [15]
    if any(v is not M and not within(v, -10**18, 10**18) for i in q['images'] for l in i[1] for v in l): return [16]
    cells = four(q, *p)
    need = [(4*c + i, 4*r + j) for c, r, _ in cells for i in range(4) for j in range(4)] if q['cells'] == 'degree' else [(c, r) for c, r, _ in cells]
    if not all(inside(b, *c) for c in need): return [17]
    if not all(within(x, -180*10**15, 180*10**15) and within(y, -60*10**15, 60*10**15) for x, y in corners): return [18]
    for ns in ([z[0] for z in q['zones']], [f[0] for f in q['forests']]):
        if len(set(ns)) < len(ns) or not all(within(n, 1, 100) for n in ns): return [19]
    forests = {z: [of_text(t) if isinstance(t, str) else t for t in ts] for z, ts in q['forests']}
    if not all(within(len(ts), 1, 1000) and all(map(tree_ok, ts)) for ts in forests.values()): return [20]
    if not (within(q['a'], 1, 10**9) and within(q['b'], 1, 10**9)): return [21]
    zone = next((n for n, o in q['zones'] if touch(q['area'], o)), M)
    near = [i for i in q['images'] if q['time'] - 43200000 <= i[0] < q['time'] + 43200000]
    ws = [quantity(q, near, cells, k) for k in range(17)] if near else [M]*17
    if more is not None: more.update(cells=cells, ws=ws, near=len(near))
    if zone is M: return [0, M, 1, M]
    if zone not in forests: return [0, M, 2, zone]
    if M in q['bands']: return [0, M, 3, zone]
    if not near: return [0, M, 4, zone]
    if M in ws: return [0, M, 5, zone]
    fs = features(q, ws); ls = [leaf(q, fs, t) for t in forests[zone]]
    return [0, floor(F(sum(ls), 1)/len(ls)*q['a']/q['b'] + F(1, 2)), 0, zone]

def words(q):
    w = [q['time'], *q['bands'], *q['place'], *q['block'], int(q['cells'] == 'degree'), int(q['parts'] == 'code'), int(q['short'] == 'leave'), q['a'], q['b'], len(q['images'])]
    for t, ls in q['images']:
        w.append(t)
        for l in ls: w += l
    def out(o):
        r = [len(o)]
        for part in o:
            r.append(len(part))
            for ring in part:
                r.append(len(ring))
                for c in ring: r += c
        return r
    w += out(q['area']) + [len(q['zones'])]
    for n, o in q['zones']: w += [n] + out(o)
    w.append(len(q['forests']))
    for z, ts in q['forests']:
        w += [z, len(ts)]
        for t in ts:
            if isinstance(t, str): w += [-1, len(t), *t.encode()]
            else:
                w.append(len(t))
                for n in t: w += [0, n[1]] if n[0] == 'L' else [1, *n[1:]]
    return ' '.join('M' if v is M else str(v) for v in w)
