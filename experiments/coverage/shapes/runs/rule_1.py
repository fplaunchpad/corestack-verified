"""rule_1.md in exact Python, slow. The author of a second program should not open it."""
from fractions import Fraction as F
from math import floor
DEG = 10 ** 15; M = None
near = lambda v: floor(F(v) + F(1, 2))
known = lambda v: v is not M

# section 1
def edges(ring): return list(zip(ring, ring[1:] + ring[:1])) if ring else []
def all_edges(o): return [e for p in o for r in p for e in edges(r)]
def turns(ring, p):
    n = 0
    for a, b in edges(ring):
        if (a[1] > p[1]) != (b[1] > p[1]) and a[0] + F((b[0] - a[0]) * (p[1] - a[1]), b[1] - a[1]) > p[0]: n += 1 if b[1] > a[1] else -1
    return n
def inside(o, p): return any(sum(turns(r, p) % 2 for r in part) % 2 for part in o)
def on_edge(e, p):
    (ax, ay), (bx, by) = e
    return (bx - ax) * (p[1] - ay) == (by - ay) * (p[0] - ax) and min(ax, bx) <= p[0] <= max(ax, bx) and min(ay, by) <= p[1] <= max(ay, by)
def belongs(o, p): return inside(o, p) or any(on_edge(e, p) for e in all_edges(o))
def bad_corner(o): return any(abs(x) > 180 * DEG or abs(y) > 60 * DEG for p in o for r in p for x, y in r)
def things(*os): return sum(1 + len(p) + sum(1 + len(r) for r in p) if 0 else 0 for o in os for p in o) + sum(1 + sum(1 + len(r) for r in p) for o in os for p in o) + len(os)
def twice(ring): return sum(a[0] * b[1] - b[0] * a[1] for a, b in edges(ring))

def pieces(rings):
    """Trapezes that no edge cuts: (area in square units, turns of each ring)."""
    E = [(k, a, b) for k, r in enumerate(rings) for a, b in edges(r) if a[1] != b[1]]
    ys = {y for r in rings for _, y in r}
    for i, (_, a, b) in enumerate(E):
        for _, c, d in E[:i]:
            u, v = (b[0] - a[0], b[1] - a[1]), (d[0] - c[0], d[1] - c[1]); D = u[0] * v[1] - u[1] * v[0]
            if D:
                s = F((c[0] - a[0]) * v[1] - (c[1] - a[1]) * v[0], D); t = F((c[0] - a[0]) * u[1] - (c[1] - a[1]) * u[0], D)
                if 0 <= s <= 1 and 0 <= t <= 1: ys.add(a[1] + s * u[1])
    ys = sorted(ys)
    for lo, hi in zip(ys, ys[1:]):
        m = F(lo + hi) / 2; X = sorted((a[0] + (b[0] - a[0]) * (m - a[1]) / (b[1] - a[1]), k, 1 if b[1] > a[1] else -1) for k, a, b in E if min(a[1], b[1]) < m < max(a[1], b[1]))
        t = [0] * len(rings)
        for q in range(len(X) - 1, 0, -1):
            t[X[q][1]] += X[q][2]; w = X[q][0] - X[q - 1][0]
            if w: yield w * (hi - lo), tuple(t)

def regions(o):
    """The three regions of section 2 as functions of the turns of all rings in one list."""
    at = []; k = 0
    for p in o: at.append(range(k, k + len(p))); k += len(p)
    D = [1 if twice(r) > 0 else -1 for p in o for r in p]
    odd = lambda t: any(sum(t[i] % 2 for i in q) % 2 for q in at)
    roun = lambda t: any(len(q) and t[q[0]] and not any(t[i] for i in q[1:]) for q in at)
    side = lambda t: sum(D[i] * t[i] * (1 if i == q[0] else -1) for q in at for i in q) >= 1
    return dict(odd=odd, round=roun, side=side)

LONG = 100_000_000
def repair(o, kx, ky, fill, points):
    if things(o) + len(points) > LONG: return 'Long'
    if not (1 <= kx <= 120_000_000 and 1 <= ky <= 120_000_000): return 'Scale'
    if bad_corner(o): return 'Corner'
    if bad_corner([[points]]): return 'Point'
    rs = regions(o); rings = [r for p in o for r in p]; f, odd = rs[fill], rs['odd']
    ps = list(pieces(rings)); cm = lambda g: near(F(sum(a for a, t in ps if g(t))) * kx * ky / DEG ** 2 / 100)
    return dict(points=[f(tuple(turns(r, p) for r in rings)) for p in points], area=cm(f), lost=cm(lambda t: odd(t) and not f(t)),
                added=cm(lambda t: f(t) and not odd(t)), same=not any(len({g(t) for g in rs.values()}) > 1 for _, t in ps))

def remain(shapes, source, least):
    """shapes: (drawn, stored)"""
    if len(shapes) > 1_000_000: return 'Long'
    if not 0 <= least <= 10 ** 17: return 'Least'
    if any(known(v) and not 0 <= v <= 10 ** 17 for s in shapes for v in s): return 'Area'
    some = any(known(s) for d, s in shapes if d)
    out = []
    for d, s in shapes:
        if d is M: out.append((1, M)); continue
        if d == 0: out.append((2, M)); continue
        a = d if source == 'drawn' else s if source == 'column' and some else s if source == 'each' and known(s) else d
        out.append((3, M) if a is M else (4, a) if a <= least else (0, a))
    return [i + 1 for i, r in enumerate(out) if r[0] == 0], out

def dist2(e, p, kx, ky):
    g = lambda q: (F((q[0] - p[0]) * kx, DEG), F((q[1] - p[1]) * ky, DEG)); a, b = g(e[0]), g(e[1])
    u = (b[0] - a[0], b[1] - a[1]); uu = u[0] ** 2 + u[1] ** 2; h = -(a[0] * u[0] + a[1] * u[1])
    if uu == 0 or h <= 0: return a[0] ** 2 + a[1] ** 2
    if h >= uu: return b[0] ** 2 + b[1] ** 2
    return (a[0] * b[1] - a[1] * b[0]) ** 2 / uu
def distance2(o, p, kx, ky): return 0 if belongs(o, p) else min((dist2(e, p, kx, ky) for e in all_edges(o)), default=M)
def enters(e, box):
    """a point of the edge strictly in the box"""
    (ax, ay), (bx, by) = e; w, s, ea, n = box; lo, hi = F(0), F(1); strict = []
    for a, d, l, h in ((ax, bx - ax, w, ea), (ay, by - ay, s, n)):
        if d == 0:
            if not l < a < h: return False
        else:
            t = sorted((F(l - a, d), F(h - a, d))); strict.append(t)
    # open intervals of the parameter, met with the closed 0..1
    l = max((t[0] for t in strict), default=F(-1)); h = min((t[1] for t in strict), default=F(2))
    return l < h and l < 1 and h > 0
def largest(o, kx, ky, area, grow, small, take, maps):
    """maps: (x0, y0, dx, dy, rows)"""
    if things(o) > LONG or sum(len(m[4]) * len(m[4][0]) for m in maps if m[4]) > 10 ** 9: return 'Long'
    if not (1 <= kx <= 120_000_000 and 1 <= ky <= 120_000_000): return 'Scale'
    if not 0 <= area <= 10 ** 17: return 'Area'
    if bad_corner(o): return 'Corner'
    if not (0 <= grow <= 1_000_000 and 0 <= small <= 10 ** 17): return 'Margin'
    for x0, y0, dx, dy, v in maps:
        if abs(x0) > 180 * DEG or abs(y0) > 60 * DEG or not (1 <= dx <= DEG and 1 <= dy <= DEG): return 'Grid'
    for *_, v in maps:
        if any(len(r) != len(v[0]) for r in v): return 'Map'
    if any(known(c) and abs(c) > 10 ** 15 for *_, v in maps for r in v for c in r): return 'Value'
    g = grow if area < small else 0; out = []; E = all_edges(o)
    for x0, y0, dx, dy, v in maps:
        got = []
        for r, row in enumerate(v):
            for c, z in enumerate(row):
                p = (x0 + F((2 * c + 1) * dx, 2), y0 - F((2 * r + 1) * dy, 2))
                t = inside(o, p)
                if take == 'centre': t = t or g > 0 and any(dist2(e, p, kx, ky) <= g * g for e in E)
                else: t = t or any(enters(e, (x0 + c * dx, y0 - (r + 1) * dy, x0 + (c + 1) * dx, y0 - r * dy)) for e in E)
                if t: got.append(z)
        k = [z for z in got if known(z)]; out.append((max(k) if k else M, len(got), len(k)))
    return out

def common(e, f):
    (a, b), (c, d) = e, f; s = lambda p, q, r: (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0]); g = lambda v: (v > 0) - (v < 0)
    if g(s(a, b, c)) * g(s(a, b, d)) < 0 and g(s(c, d, a)) * g(s(c, d, b)) < 0: return True
    return on_edge(e, c) or on_edge(e, d) or on_edge(f, a) or on_edge(f, b)
def meet(o, q, how):
    if how == 'area':
        A = [r for p in o for r in p]; f, g = regions(o)['odd'], regions(q)['odd']
        return any(f(t[:len(A)]) and g(t[len(A):]) for _, t in pieces(A + [r for p in q for r in p]))
    E, G = all_edges(o), all_edges(q)
    return any(common(e, f) for e in E for f in G) or any(belongs(q, a) for a, _ in E) or any(belongs(o, a) for a, _ in G)
def js(names):
    esc = {'"': '\\"', '\\': '\\\\', '\n': '\\n', '\r': '\\r', '\t': '\\t', '\b': '\\b', '\f': '\\f'}
    return '[' + ','.join('"' + ''.join(esc.get(c, '\\u%04x' % ord(c) if ord(c) < 32 else c) for c in n) + '"' for n in names) + ']'
def names(bodies, sheds, villages, how):
    """sheds: (text, outline); villages: absent M or (name, outline)"""
    v = villages or []
    if things(*bodies, *(o for _, o in sheds), *(o for _, o in v)) > LONG or any(known(t) and len(t) > 10_000 for t, _ in [*sheds, *v]): return 'Long'
    if any(bad_corner(o) for o in [*bodies, *(o for _, o in sheds), *(o for _, o in v)]): return 'Corner'
    if any(t is M for t, _ in sheds): return 'Number'
    out = []
    for i, b in enumerate(bodies):
        s = [t for t, o in sheds if meet(b, o, how)]; uid = '_'.join(s) + '_' + str(i)
        if villages is M: out.append((uid, len(s), M, M, M, M, M)); continue
        h = [t for t, o in v if meet(b, o, how)]; d = sorted({t for t in h if known(t)})
        out.append((uid, len(s), len(h), sum(t is M for t in h), len(d), ', '.join(d) if d else M, js(d)))
    return out

def census(bodies, points, reach, noarea, keep, own, cols):
    """bodies: (outline, area m2, fields); points: (x, y, kx, ky, size or M, fields)"""
    if len(points) > 1_000_000 or things(*(b[0] for b in bodies)) > LONG or len(own) > 1000 or len(cols) > 1000: return 'Long'
    if not 0 <= reach <= 10_000_000: return 'Reach'
    if any(not (1 <= p[2] <= 120_000_000 and 1 <= p[3] <= 120_000_000) for p in points): return 'Scale'
    if any(bad_corner(b[0]) for b in bodies): return 'Corner'
    if any(bad_corner([[[p[:2]]]]) for p in points): return 'Point'
    if any(not 0 <= b[1] <= 10 ** 13 for b in bodies) or any(known(p[4]) and not 0 <= p[4] <= 10 ** 13 for p in points): return 'Area'
    if len(set(own)) < len(own) or len(set(cols)) < len(cols): return 'Names'
    if any(len(b[2]) != len(own) for b in bodies) or any(len(p[5]) != len(cols) for p in points): return 'Fields'
    chose = []
    for x, y, kx, ky, size, _ in points:
        n = []
        for i, b in enumerate(bodies):
            d = distance2(b[0], (x, y), kx, ky)
            if d is not M and d <= reach ** 2: n.append(i)
        if size is M and noarea == 'only': chose.append((n[0], M) if len(n) == 1 else (M, M))
        else:
            z = size or 0; chose.append(min(((abs(bodies[i][1] - z), i) for i in n), default=(M, M))[::-1])
    kept = []
    for i in range(len(bodies)):
        q = [(c[1] is M, c[1] or 0, j) if keep == 'closest' else (0, 0, j) for j, c in enumerate(chose) if c[0] == i]
        kept.append(min(q)[2] if q else M)
    head = list(own) + [c for c in cols if c not in own and c != 'uid']; rows = []
    for b, k in zip(bodies, kept):
        mine = dict(zip(own, b[2])); theirs = {c: v for c, v in zip(cols, points[k][5]) if c != 'uid'} if k is not M else {}
        rows.append([theirs[c] if known(theirs.get(c)) else mine.get(c) for c in head])
    return [0 if c[0] is M else c[0] + 1 for c in chose], [0 if k is M else k + 1 for k in kept], head, rows

def ponds(bodies, pond, how, join):
    if things(*bodies, *pond) > LONG: return 'Long'
    if any(bad_corner(o) for o in [*bodies, *pond]): return 'Corner'
    hit = [{j for j, q in enumerate(pond) if meet(b, q, how)} for b in bodies]
    lines = []
    if join == 'each': lines = [([i], sorted(h)) for i, h in enumerate(hit)]
    else:
        left = set(range(len(bodies)))
        while left:
            g = {min(left)}; w = set()
            while True:
                w2 = set().union(*(hit[i] for i in g)); g2 = g | {i for i in left if hit[i] & w2}
                if (g2, w2) == (g, w): break
                g, w = g2, w2
            left -= g; lines.append((sorted(g), sorted(w)))
    used = set().union(*hit) if hit else set()
    lines += [([], [j]) for j in range(len(pond)) if j not in used]
    return [([i + 1 for i in a], [j + 1 for j in b], sum((bodies[i] for i in a), []) + sum((pond[j] for j in b), [])) for a, b in lines], [j + 1 for j in range(len(pond)) if sum(j in b for _, b in lines) > 1]
