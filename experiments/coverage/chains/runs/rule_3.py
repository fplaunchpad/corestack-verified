"""rule_3.md in exact Python, by its author: sections 2 to 6. Slow, not verified, and it finds no misreading.
The author of a second program should not open it."""
from fractions import Fraction as Q
from rule_1 import M, CRIT, OPS, BIG, GAPS, Refused, need, R, known, gone, first, row, one, test, every, some
from rule_2 import DEG, TOP, whole, corners, positions, things, ground, scales, places, sites, shapes, zones, degrees, other
T1 = other('report_texts/runs/1/rule.py')
sign = lambda v: (v > 0) - (v < 0)
SIDE = {(0, 0): 0, (1, 0): 1, (1, 1): 2, (0, 1): 3, (-1, 1): 4, (-1, 0): 5, (-1, -1): 6, (0, -1): 7, (1, -1): 8}
PI = Q(31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679, 10**100)

def sides(outline, points, axis):
    """295"""
    need(axis in ('centre', 'single'), 'Argument'); need(things([outline]) <= 10**8 and len(points) <= 10**6, 'Size'); positions(corners(outline) + [p for p in points if p != M])
    c = zones.shape_centre(degrees(outline)); got = []
    for p in points:
        if not c or p == M: got.append(gone(4 if c else 5)); continue
        e, n = (sign(Q(p[i], DEG) - c[i]) for i in (0, 1)); got.append(known(SIDE[(0, 0) if axis == 'centre' and not (n and e) else (n, e)]))
    return dict(sides=got, centre=known((R(c[0] * 10**9), R(c[1] * 10**9))) if c else gone(5))

def compact(outline, stored, area):
    """309"""
    need(area in ('stored', 'drawn'), 'Argument'); need(things([outline]) <= 10**8, 'Size'); positions(corners(outline)); need(stored == M or whole(stored, 0, BIG), 'Range')
    c, kx, ky = scales(outline); P = sum(sites.root(Q((b[0] - a[0])**2 * kx**2 + (b[1] - a[1])**2 * ky**2, DEG**2) * 10**6) for p in outline for r in p for a, b in sites.edges(r))
    A = R(ground(outline)) if area == 'drawn' else stored; k = gone(4) if A == M else gone(5) if not A else None
    if k is None:
        lo, hi = 0, 10 * P + 1                       # halving: the largest k with (2k - 1)^2 pi A 10^6 <= 100 P^2
        while lo < hi:
            j = (lo + hi + 1) // 2; f = [(2 * j - 1)**2 * p * A * 10**6 <= 100 * P * P for p in (PI, PI + Q(1, 10**100))]; assert f[0] == f[1]
            lo, hi = (j, hi) if f[0] else (lo, j - 1)
        k = known(lo)
    return dict(k=k, perimeter=R(P, 1000), exact=P, area=A, centre=c, scales=(kx, ky))

def hull(ps):
    ps = sorted(set(ps)); turn = lambda a, b, c: (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    def half(ps):
        h = []
        for p in ps:
            while len(h) > 1 and turn(h[-2], h[-1], p) <= 0: h.pop()
            h.append(p)
        return h[:-1]
    return half(ps) + half(ps[::-1]) if len(ps) > 1 else ps
def stamp(w, n):
    """the shape D with 4n corners"""
    q = [(R(Q(w * (n * n - j * j), n * n + j * j)), R(Q(2 * w * n * j, n * n + j * j))) for j in range(n)]; out = list(q)
    for _ in range(3): q = [(-y, x) for x, y in q]; out += q
    return hull(out)
def swept(D, a, b): return hull([(x + u, y + v) for x, y in D for u, v in (a, b)])
def wider(o, w, n):
    D = stamp(w, n) if w else []
    return o + ([[swept(D, a, b)] for a, b in sorted({(min(e), max(e)) for p in o for r in p for e in sites.edges(r)})] if w else [])
def closed(h, p): return all((b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0]) >= 0 for a, b in sites.edges(h))
def holds(o, more, p): return places.holds(o, p) or any(closed(q[0], p) for q in more)

def named(outline, polygons, lines, points, w, n, order, least, top, unit):
    """296"""
    need(whole(w, 0, 10**13) and whole(n, 1, 64) and order in ('area', 'list') and whole(least, 1, TOP) and whole(top, 0, 10**6) and whole(unit, 1, 10**9), 'Argument')
    need(max(len(polygons), len(lines), len(points)) <= 10**6 and things([outline] + polygons + [[l] for l in lines]) <= 10**8, 'Size')
    positions(corners(outline) + [p for o in polygons for p in corners(o)] + [p for l in lines for s in l for p in s] + [p for p in points if p != M]); wide = wider(outline, w, n); positions(corners(wide)); more = wide[len(outline):]
    A = [ground(o, wide) for o in polygons]; big = [i for i, a in enumerate(A) if a >= least]
    if order == 'area': big.sort(key=lambda i: (-A[i], i))
    def runs(a, b):
        cut = {Q(0), Q(1)}; d = (b[0] - a[0], b[1] - a[1])
        for c, e in (e for p in wide for r in p for e in sites.edges(r)):
            v = (e[0] - c[0], e[1] - c[1]); k = d[0] * v[1] - d[1] * v[0]
            if k: cut.add(Q((c[0] - a[0]) * v[1] - (c[1] - a[1]) * v[0], k))
            elif d != (0, 0): cut |= {Q((z[0] - a[0]) * d[0] + (z[1] - a[1]) * d[1], d[0]**2 + d[1]**2) for z in (c, e)}
        s = sorted(t for t in cut if 0 <= t <= 1); return d != (0, 0) and any(holds(outline, more, (a[0] + (s0 + s1) / 2 * d[0], a[1] + (s0 + s1) / 2 * d[1])) for s0, s1 in zip(s, s[1:]))
    return dict(chosen=[(i + 1, R(A[i]), R(A[i], unit)) for i in big[:top]], large=len(big), cut=int(order == 'area' and 0 < top < len(big) and A[big[top - 1]] == A[big[top]]), areas=[R(a) for a in A],
                lines=[int(any(runs(a, b) for s in l for a, b in zip(s, s[1:]))) for l in lines], points=[gone(4) if p == M else known(int(holds(outline, more, p))) for p in points], exact=A)

def engine(W, columns, names, lists, values, figures, table, unknown, crit=CRIT):
    """315. columns[c][w][y] a cell; names[c][w] a cell with a text; lists: None or [(watershed, list or M)]; values[v]: None or [(village, number or M)].
    figures: (kind, columns, gaps, limit); table: (counted, [(figure, op, limit)])"""
    cs = lambda f: [f[1]] if isinstance(f[1], int) else f[1]; size = {'mean': 1, 'trend': 1, 'part': 2, 'there': 1, 'village': 1}
    wide = lambda c: len(columns[c][0]) if W else 0
    def fits(f):
        c = cs(f); pool = dict(name=names, village=values).get(f[0], columns)
        if f[0] not in ('mean', 'trend', 'part', 'total', 'years', 'there', 'name', 'village') or f[2] not in GAPS or not 1 <= len(c) <= 20 or len(set(c)) != len(c) and f[0] != 'part' or not all(whole(i, 0, len(pool) - 1) for i in c): return False
        return len(c) == size.get(f[0], len(c)) and (f[0] != 'name' or len(c) == 1 and f[3] in ('aquifer', 'groundwater')) and (f[0] not in ('part', 'years') or len({wide(i) for i in c}) <= 1) and (f[0] != 'there' or not W or wide(c[0]) == 1) and (f[0] != 'years' or whole(f[3], 0, BIG))
    need(whole(W, 0, 10**5) and unknown in ('open', 'fails') and whole(crit, 0, 10**9) and all(map(fits, figures)) and all(k in (0, 1) and op in OPS and whole(f, 0, len(figures) - 1) for k, t in table for f, op, _ in t), 'Argument')
    need(len(figures) <= 1000 and len(table) <= 100 and all(1 <= len(t) <= 20 for _, t in table) and all(1 <= len(r) <= 1000 for c in columns for r in c) and all(len(l) <= 10**4 for _, l in lists or [] if l != M) and all(r or len(v) <= 1000 for n in names for v, r in n), 'Size')
    need(all(r in range(6) and (v == M) == (r != 0) and (r or whole(v, -BIG, BIG)) for c in columns for w in c for v, r in w) and all(v == M or whole(v, -BIG, BIG) for l in values if l for _, v in l) and all(k >= 1 for l in [lists, *values] if l for k, _ in l), 'Range')
    def find(layer, key):
        if layer is None: return gone(1)
        v = [x for k, x in layer if k == key]
        return gone(2) if not v else gone(3) if any(x != v[0] for x in v) else gone(4) if v[0] == M else known(v[0])
    def figure(f, w):
        kind, _, gaps, limit = f; c = cs(f)
        if kind in ('mean', 'trend'): return row(kind, one(columns[c[0]][w]), gaps, crit)[0]
        if kind == 'part':
            e = list(zip(columns[c[0]][w], columns[c[1]][w])); need(all(y[1] or y[0] >= 0 for _, y in e), 'Range'); return row('ratios', e, gaps)[0]
        if kind == 'total': return row('total', one([x for i in c for x in columns[i][w]]), gaps)[0]
        if kind == 'years': return row('total', one([test(row('total', one(y), 'strict')[0], lambda v: v >= limit) for y in zip(*(columns[i][w] for i in c))]), gaps)[0]
        if kind == 'there': r = columns[c[0]][w][0][1]; return known(1) if r in (0, 3, 4) else known(0) if r == 2 else gone(r)
        if kind == 'name': return name(names[c[0]][w], limit)
        l = find(lists, w + 1); return l if l[1] else [find(values[c[0]], v) for v in dict.fromkeys(l[0]) if v >= 1]
    facts = [[figure(f, w) for f in figures] for w in range(W)]; got = [([(s if not s[1] else gone(s[1])) for s in g[0]], *g[1:]) for g in T1.patterns(table, facts, unknown)] if W else []
    return dict(states=[g[0] for g in got], hold=[g[1] for g in got], intensity=[g[2:] for g in got], patterns=[(sum(g[0][i] == (1, 0) for g in got), sum(g[0][i][1] > 0 for g in got)) for i in range(len(table))], facts=facts)
NAMES = dict(aquifer={'hard rock': 0, 'alluvium': 1, 'alluvial': 1}, groundwater={'safe': 0, 'semi critical': 1, 'critical': 2, 'over exploited': 3, 'not assessed': 4, 'not accessed': 4})
def name(c, table):
    if c[1]: return c
    t = ' '.join(''.join(chr(ord(x) + 32) if 'A' <= x <= 'Z' else ' ' if x in '-_\t\n\r' else x for x in c[0]).split(' ')); t = ' '.join(x for x in t.split(' ') if x)
    return gone(4) if t in ('', 'no data') else known(NAMES[table][t]) if t in NAMES[table] else gone(5)

def border(o, fill):
    """The edges of the repaired shape, inside on the left, as pairs of corners."""
    S = [(a, b) for p in o for r in p for a, b in sites.edges(r) if a != b]; pieces = set()
    for a, b in S:
        d = (b[0] - a[0], b[1] - a[1]); cut = {Q(0), Q(1)}
        for c, e in S:
            v = (e[0] - c[0], e[1] - c[1]); k = d[0] * v[1] - d[1] * v[0]
            if k:
                s, t = Q((c[0] - a[0]) * v[1] - (c[1] - a[1]) * v[0], k), Q((c[0] - a[0]) * d[1] - (c[1] - a[1]) * d[0], k)
                if 0 <= s <= 1 and 0 <= t <= 1: cut.add(s)
            elif (c[0] - a[0]) * d[1] == (c[1] - a[1]) * d[0]: cut |= {s for z in (c, e) if 0 <= (s := Q((z[0] - a[0]) * d[0] + (z[1] - a[1]) * d[1], d[0]**2 + d[1]**2)) <= 1}
        at = [(a[0] + s * d[0], a[1] + s * d[1]) for s in sorted(cut)]; pieces |= {(min(x), max(x)) for x in zip(at, at[1:])}
    flip = [[[(y, x) for x, y in r] for r in p] for p in o]; f = shapes.regions(o)[fill]; ways = [[r for p in q for r in p] for q in (o, flip)]; E = set()     # turns change their sign when x and y change places
    def near(rings, s, m):
        west, east = [], []
        for r in rings:
            t = [0, 0]
            for a, b in shapes.edges(r):
                if (a[1] > m[1]) != (b[1] > m[1]):
                    x = a[0] + Q(b[0] - a[0]) * (m[1] - a[1]) / (b[1] - a[1]); up = s if b[1] > a[1] else -s; t[0] += up * (x >= m[0]); t[1] += up * (x > m[0])
            west.append(t[0]); east.append(t[1])
        return bool(f(tuple(west))), bool(f(tuple(east)))
    for a, b in pieces:
        m = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2); level = a[1] == b[1]
        w, e = near(ways[level], -1 if level else 1, m[::-1] if level else m)
        if w == e: continue
        lo, hi = (a, b) if level else sorted((a, b), key=lambda p: p[1])     # east or north
        E.add((lo, hi) if (e if level else w) else (hi, lo))
    while True:
        at = {}
        for e in E: at.setdefault(e[0], []).append(e); at.setdefault(e[1], []).append(e)
        for c, es in at.items():
            if len(es) == 2:
                x, y = (es if es[0][1] == c else es[::-1]); a, b = x[0], y[1]
                if x[1] == c == y[0] and (c[0] - a[0]) * (b[1] - c[1]) == (c[1] - a[1]) * (b[0] - c[0]): E -= {x, y}; E.add((a, b)); break
        else: return sorted(E, key=lambda e: (e[0][1], e[0][0], e[1][1], e[1][0]))
def rings(E):
    """One way to join the edges to rings that pass no corner twice."""
    go = {}; out = []
    for a, b in E: go.setdefault(a, []).append(b)
    while go:
        path = [min(go)]
        while go.get(path[-1]):
            a = path[-1]; b = go[a].pop(); go = {k: v for k, v in go.items() if v}
            if b in path: i = path.index(b); out.append(path[i:]); del path[i + 1:]
            else: path.append(b)
    return out

def repair(outlines, fill):
    """335"""
    need(fill in ('odd', 'round', 'side'), 'Argument'); need(len(outlines) <= 10**6 and things([o for o in outlines if o != M]) <= 10**8, 'Size'); positions([p for o in outlines if o != M for p in corners(o)])
    E = [[] if o == M else border(o, fill) for o in outlines]; return dict(reason=[1 if o == M else 0 if e else 2 for o, e in zip(outlines, E)], edges=E)
