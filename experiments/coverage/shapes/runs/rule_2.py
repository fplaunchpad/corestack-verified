"""rule_2.md in exact Python, slow. The author of a second program should not open it."""
from fractions import Fraction as F
from math import floor, isqrt
from rule_1 import pieces, regions, things, bad_corner, DEG, LONG
M = None
near = lambda v: floor(F(v) + F(1, 2)); known = lambda v: v is not M

def cells(o, side, least, by, holes):
    if things(o) > LONG: return 'Long'
    if not 1 <= side <= DEG: return 'Side'
    if not 1 <= least <= 1000: return 'Least'
    if bad_corner(o): return 'Corner'
    if holes == 'fill': o = [p[:1] for p in o]
    shapes = [o] if by == 'whole' else [[p] for p in o]
    grids = []
    for s in shapes:
        c = [q for p in s for r in p for q in r]
        if not c: grids.append(M); continue
        xs, ys = [q[0] for q in c], [q[1] for q in c]
        grids.append((min(xs), min(ys), (max(xs) - min(xs)) // side + 1, (max(ys) - min(ys)) // side + 1))
    if sum(g[2] * g[3] for g in grids if g) > 10 ** 7: return 'Large'
    out = []
    for s, g in zip(shapes, grids):
        rings = [r for p in s for r in p]; f = regions(s)['odd']
        A = sum((a for a, t in pieces(rings) if f(t)), F(0)); kept = []; got = F(0)
        if g:
            x0, y0, nx, ny = g
            for i in range(nx):
                for j in range(ny):
                    w, z = x0 + i * side, y0 + j * side; b = [(w, z), (w + side, z), (w + side, z + side), (w, z + side)]
                    a = sum((a for a, t in pieces(rings + [b]) if t[-1] and f(t[:-1])), F(0))
                    if 1000 * a >= least * side ** 2: kept.append((i, j, near(F(10 ** 6) * a / side ** 2))); got += a
        out.append((kept, M if A == 0 else near(10 ** 6 * (A - got) / A)))
    return out

def cropped(cells_, crops, over):
    if sum(map(len, cells_)) > 10 ** 9 or len(cells_) > 10 ** 7: return 'Long'
    if not 0 <= over <= 1000: return 'Over'
    if any(not 1 <= c <= 13 for c in crops): return 'Crops'
    if any(known(c) and not 1 <= c <= 13 for p in cells_ for c in p): return 'Code'
    out = []
    for p in cells_:
        b = sum(known(c) for c in p); a = sum(c in crops for c in p if known(c))
        out.append((len(p), b, near(F(10 ** 6 * a, b)) if b else M, bool(b) and 1000 * a > over * b))
    return out

def merge(base, others, join, twice, clash):
    """base: (names, [(key, values)]); others: the same or absent M"""
    ts = [base] + [t for t in others if t]
    if len(others) > 100 or any(len(t[0]) > 1000 or len(t[1]) > 1_000_000 for t in ts): return 'Long'
    if any(len(set(t[0])) < len(t[0]) for t in ts): return 'Names'
    if any(len(v) != len(t[0]) for t in ts for _, v in t[1]): return 'Fields'
    if twice == 'refuse':
        for n, t in enumerate(others, 1):
            k = [k for k, _ in t[1] if known(k)] if t else []
            if len(set(k)) < len(k): return 'Twice', n
    lines = [[(k, [dict(zip(base[0], v))])] for k, v in base[1]]; lines = [l[0] for l in lines]
    for t in others:
        if t is M: continue
        new = []
        for k, ds in lines:
            hit = [dict(zip(t[0], v)) for q, v in t[1] if known(k) and q == k]
            if hit: new += [(k, ds + [h]) for h in hit]
            elif join == 'left': new.append((k, ds + [{}]))
        lines = new
        if len(lines) > 10 ** 7: return 'Large'
    head = []
    for t in ts: head += [n for n in t[0] if n not in head]
    rows = []
    for k, ds in lines:
        row, odd = [], []
        for n in head:
            v = [d[n] for d in ds if known(d.get(n))]
            row.append((v[-1] if clash == 'last' else v[0]) if v else M)
            if len(set(v)) > 1: odd.append(n)
        rows.append((k, row, odd))
    return head, rows, [i + 1 for i, t in enumerate(others) if t is M]

def flat(a, b, d, e):
    if any(abs(v) > 10 ** 15 for v in (a, b, d, e)): return 'Grid'
    q = abs(a * e - b * d)
    return 'Flat' if q == 0 else near(F(q, 10 ** 14))

def usual(years, gaps, tie):
    """one pixel: its classes, oldest first"""
    if not 1 <= len(years) <= 100: return 'Years'
    if any(known(c) and not 1 <= c <= 13 for c in years): return 'Code'
    Y = len(years); v = [c for c in years if known(c) or gaps == 'vote']; k = sum(map(known, years))
    if not v: return M, 0, k, False
    n = max(v.count(c) for c in v); top = {c for c in v if v.count(c) == n}; at = [y for y in range(1, Y + 1) if years[y - 1] in top and (known(years[y - 1]) or gaps == 'vote')]
    if len(top) == 1: c = top.pop(); tied = False
    else:
        tied = True
        c = min(top, key=lambda c: 99 if c is M else c) if tie == 'low' else years[min(at, key=lambda y: (abs(2 * y - Y - 1), y)) - 1] if tie == 'middle' else years[max(at) - 1] if tie == 'late' else M
    return c, n, k, tied

def on_land(soil, land, want):
    if len(soil) > 10 ** 9: return 'Long'
    if len(land) != len(soil): return 'Map'
    if any(not 1 <= c <= 13 for c in want): return 'Land'
    if any(known(c) and not 1 <= c <= 13 for c in land): return 'Code'
    if any(known(s) and abs(s) > 10 ** 12 for s in soil): return 'Value'
    out = [s if known(c) and c in want else M for s, c in zip(soil, land)]; n = [0] * 5
    for s, c in zip(soil, land):
        w = known(c) and c in want; n[0 if w and known(s) else 1 if w else 2 if known(s) and known(c) else 3 if known(s) else 4] += 1
    return out, tuple(n)

def greenness(series, first, last, end, drop):
    """series: (day, value, weight)"""
    if len(series) > 100_000 or len(drop) > 1000: return 'Long'
    if not (abs(first) <= 10 ** 6 and abs(last) <= 10 ** 6) or first > last: return 'Window'
    if any(abs(d) > 10 ** 6 for d, *_ in series): return 'Day'
    if any(known(v) and abs(v) > 10_000 for _, v, _ in series): return 'Value'
    if any(known(w) and not 0 <= w <= 100 for *_, w in series) or any(not 0 <= w <= 100 for w in drop): return 'Weight'
    good = [v if known(v) and (not drop or known(w) and w not in drop) else M for _, v, w in series]
    win = [g for (d, *_), g in zip(series, good) if first <= d and (d < last or end == 'with' and d == last)]; k = [g for g in win if known(g)]
    return good, near(F(sum(k), len(k))) if k else M, len(k), len(win)

def fires(pixels, years, least):
    """pixels: (part, power, largest, days)"""
    if len(pixels) > 1_000_000: return 'Long'
    if not 1 <= years <= 60: return 'Years'
    if not 0 <= least <= 10 ** 6: return 'Least'
    if any(not 1 <= p[0] <= 10 ** 6 for p in pixels): return 'Part'
    if any(known(v) and not 0 <= v <= t for p in pixels for v, t in zip(p[1:], (6 * 10 ** 8, 10 ** 7, 366 * 60))): return 'Value'
    P = [(a, b) for a, b, *_ in pixels if known(b)]; L = [p[2] for p in pixels if known(p[2])]; D = [(p[0], p[3]) for p in pixels if known(p[3])]
    s = sum(a * d for a, d in D)
    return (near(F(100 * sum(a * b for a, b in P), years * sum(a for a, _ in P))) if P else M, max(L) if L else M,
            M if not D else 0 if s < 1000 * least else near(F(s, 1000 * years)), sum(p[0] for p in pixels), sum(a for a, _ in D))

def ranges(text):
    import re
    if len(text) > 10_000: return 'Long'
    N = r'(-?)([0-9]+)(?:\.([0-9]+))?'; full = lambda s, d, f: (-1 if s else 1) * (int(d) * 10 ** 6 + int((f or '').ljust(6, '0')))
    got = []; order = big = 0
    for i, p in enumerate(text.split(','), 1):
        p = p.strip(' ')
        m = re.fullmatch(rf'([<>]) *{N}', p); r = re.fullmatch(rf'{N} *- *{N}', p); one = re.fullmatch(N, p)
        nums = [m.groups()[1:]] if m else [r.groups()[:3], r.groups()[3:]] if r else [one.groups()] if one else None
        if nums is None or any(len(f or '') > 6 for *_, f in nums): return 'Text', i
        v = [full(*n) for n in nums]
        if any(abs(x) > 10 ** 15 for x in v): return 'Number', i
        if one: return 'Single', i
        if r and v[0] >= v[1]: return 'Order', i
        got.append((float('-inf'), v[0]) if m and m[1] == '<' else (v[0], float('inf')) if m else tuple(v))
    cuts = sorted({x for g in got for x in g if abs(x) != float('inf')}); f = lambda x: int(any(a <= x < b for a, b in got))
    labels = [f(float('-inf'))] + [f(c) for c in cuts]
    keep = [i for i in range(len(cuts)) if labels[i] != labels[i + 1]]
    return [cuts[i] for i in keep], [labels[0]] + [labels[i + 1] for i in keep]

def dry(c):
    if c is M: return M
    return 'Number' if not 0 <= c <= 10_000 else near(F(7500 * c, 17_500 - c))
def gradient(T):
    if T is M: return M
    T = F(T)
    if not 0 <= T <= 242_000_000 or T.denominator > 16 * 10 ** 24: return 'Slope'
    q = 4 * 10 ** 12 * T; d = (isqrt(floor(q)) + 1) // 2
    return d
