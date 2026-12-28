"""Sections 1 to 6 of the rule once more, in Python with exact fractions and by other ways than the proved program. For small questions only.

A question is a list of numbers, as on a line of the input. answer(q) is the list of numbers of the line that has to come out."""
from fractions import Fraction as F
from math import floor, ceil
from itertools import accumulate


def take(q, i, n):
    if n < 0 or i + n > len(q): raise IndexError
    return q[i:i + n], i + n


def outline_at(q, i):
    (parts,), i = take(q, i, 1); o = []
    if parts < 0: raise IndexError
    for _ in range(parts):
        (rings,), i = take(q, i, 1); p = []
        if rings < 0: raise IndexError
        for _ in range(rings):
            (n,), i = take(q, i, 1); v, i = take(q, i, 2 * n); p.append(list(zip(v[::2], v[1::2])))
        o.append(p)
    return o, i


def edges(o): return [(r[k], r[(k + 1) % len(r)]) for p in o for r in p for k in range(len(r))]


# Sides at which a ray to the WEST passes, with the point's own place: along a ring the edges at one height are even in number, so this is odd when the
# number to the east is.
def inside(o, x, y):
    def odd(p):
        n = 0
        for (ax, ay), (bx, by) in edges([p]):
            if min(ay, by) <= y < max(ay, by): n += ax + F(y - ay, by - ay) * (bx - ax) <= x
        return n % 2
    return any(odd(p) for p in o)


# The part of the way from a to b that is between low and high: the interval of t, open or closed.
def span(a, b, low, high):
    if a == b: return (F(0), F(1), low < a < high, low <= a <= high)
    s, t = sorted((F(low - a, b - a), F(high - a, b - a))); return (max(s, F(0)), min(t, F(1)), (s < t and s < 1 and t > 0), s <= 1 and t >= 0)


def enters(e, w, ea, s, n):
    (ax, ay), (bx, by) = e; x, y = span(ax, bx, w, ea), span(ay, by, s, n)
    if not (x[2] and y[2]): return False
    if (ax, ay) == (bx, by): return True
    # Both intervals are open but for the ends of the edge.
    low, high = max(x[0], y[0]), min(x[1], y[1])
    if low < high: return True
    if low > high: return False
    px, py = ax + low * (bx - ax), ay + low * (by - ay); return w < px < ea and s < py < n


# The square of the distance of an edge and a box: 0 when they meet, else from a corner to the edge or from an end to the box.
def distance2(e, w, ea, s, n):
    (ax, ay), (bx, by) = e; x, y = span(ax, bx, w, ea), span(ay, by, s, n)
    if x[3] and y[3] and max(x[0], y[0]) <= min(x[1], y[1]): return 0
    best = []
    for px, py in ((ax, ay), (bx, by)): best.append(max(w - px, 0, px - ea) ** 2 + max(s - py, 0, py - n) ** 2)
    dx, dy = bx - ax, by - ay
    for cx in (w, ea):
        for cy in (s, n):
            t = min(max(F((cx - ax) * dx + (cy - ay) * dy, dx * dx + dy * dy), 0), 1) if dx or dy else 0
            best.append((ax + t * dx - cx) ** 2 + (ay + t * dy - cy) ** 2)
    return min(best)


# Between two neighbouring heights of corners or crossings the shape is made of trapezia: the length in the middle times the height.
def area(o):
    es = edges(o); ys = {y for e in es for _, y in e}
    for i, ((ax, ay), (bx, by)) in enumerate(es):
        for (cx, cy), (dx, dy) in es[:i]:
            d = (bx - ax) * (dy - cy) - (by - ay) * (dx - cx)
            if d:
                t = F((cx - ax) * (dy - cy) - (cy - ay) * (dx - cx), d); u = F((cx - ax) * (by - ay) - (cy - ay) * (bx - ax), d)
                if 0 <= t <= 1 and 0 <= u <= 1: ys.add(ay + t * (by - ay))
    ys = sorted(ys); all_ = F(0)
    for low, high in zip(ys, ys[1:]):
        y = F(low + high) / 2; xs = sorted({ax + (y - ay) / (by - ay) * (bx - ax) for (ax, ay), (bx, by) in es if min(ay, by) <= y < max(ay, by)})
        for a, b in zip(xs, xs[1:]):
            if inside(o, F(a + b) / 2, y): all_ += (b - a) * (high - low)
    return all_


def turned(turn, v): return floor(v + F(1, 2)) if turn == 0 else floor(v) if turn == 1 else ceil(v)
def far(v, m): return abs(v) > m
def bad_corner(os): return any(far(v, 10**23) for o in os for p in o for r in p for c in r for v in c)
def bad_grid(s, x0, y0): return s % 2 or not 2 <= s <= 10**20 or far(x0, 10**23) or far(y0, 10**23)


def outlines(q, i):
    (w,), i = take(q, i, 1); os = []
    if w < 0: raise IndexError
    for _ in range(w): o, i = outline_at(q, i); os.append(o)
    if i != len(q): raise IndexError
    return os


def areas(q):
    os = outlines(q, 1)
    if bad_corner(os): return [10]
    if not 1 <= len(os) <= 10**6: return [11]
    return [0] + [floor(area(o) / 10**28 + F(1, 2)) for o in os]


def pixels(q):
    (claim, s, x0, y0, down, across), _ = take(q, 1, 6); os = outlines(q, 7)
    if claim not in (0, 1): return [2]
    if bad_grid(s, x0, y0) or not 1 <= down <= 10**5 or not 1 <= across <= 10**5: return [20]
    if bad_corner(os): return [21]
    if not 1 <= len(os) <= 10**6: return [22]
    centres = [(x0 + (2 * (p % across) + 1) * s // 2, y0 - (2 * (p // across) + 1) * s // 2) for p in range(down * across)]
    has = [{p for p, c in enumerate(centres) if inside(o, *c)} for o in os]; out = [0]
    for k, o in enumerate(os):
        own = has[k] - (set().union(*has[k + 1:]) if claim else set()); touched = 0
        if not own:
            h = s // 2
            own = has[k] | {p for p, (x, y) in enumerate(centres) if any(enters(e, x - h, x + h, y - h, y + h) for e in edges(o))}; touched = int(bool(own))
        out += [touched, len(own)] + sorted(own)
    return out


def figures(q):
    (figure, turn, times, groups, n), i = take(q, 1, 5); wide = 6 if figure == 2 else 4
    if figure not in (1, 2, 3) or turn not in (0, 1, 2) or n < 0 or len(q) != 6 + wide * n: return [2]
    m = [q[6 + wide * k:6 + wide * (k + 1)] for k in range(n)]
    if any(v[j] not in (0, 1) or (v[j] == 0 and v[j + 1]) for v in m for j in range(2, wide, 2)): return [2]
    if n > 10**7 or not 1 <= groups <= 10**6: return [30]
    if any(not 1 <= v[0] <= groups for v in m): return [31]
    if any(not 1 <= v[1] <= 10**6 for v in m): return [32]
    if any(far(v[j], 10**12) for v in m for j in range(3, wide, 2)): return [33]
    if not 1 <= times <= 10**6: return [34]
    out = [0]
    for g in range(1, groups + 1):
        own = [v for v in m if v[0] == g and all(v[j] for j in range(2, wide, 2))]; f = None
        if own and figure == 1: f = turned(turn, F(sum(v[1] * v[3] for v in own), sum(v[1] for v in own)) * times)
        elif own and figure == 2 and sum(v[5] for v in own) > 0: f = turned(turn, F(sum(v[3] for v in own), sum(v[5] for v in own)) * times)
        elif own and figure == 3:
            # The numbers written out as often as they weigh, in their order: the one at the place that is half of them, counted from 1 and rounded up.
            own.sort(key=lambda v: v[3]); ends = list(accumulate(v[1] for v in own)); f = own[next(k for k, e in enumerate(ends) if e >= (ends[-1] + 1) // 2)][3]
        out += [0, 0] if f is None else [1, f]
    return out


def stored(q):
    (half, kind, scale, limit, a, b, n), i = take(q, 1, 7)
    if half not in (0, 1) or kind not in (0, 1) or limit not in (0, 1, 2) or b < 1 or (limit == 0 and (a, b) != (0, 1)) or n < 0 or len(q) != 8 + 3 * n: return [2]
    m = [q[8 + 3 * k:11 + 3 * k] for k in range(n)]
    if any(not (g == 1 and d > 0) and (g, p, d) != (0, 0, 1) for g, p, d in m): return [2]
    if not 1 <= scale <= 10**6: return [40]
    low, high, none = ((-32767, 32767, -32768), (0, 65534, 65535))[kind]; out = [0]
    for g, p, d in m:
        if not g: out += [none, 0, 0, 0, 0]; continue
        v = F(p, d); k = round(v * scale) if half == 0 else floor(v * scale + F(1, 2)); word = 1 if k < low else 2 if k > high else 3; k = min(max(k, low), high)
        side = (lambda x: x < F(a, b)) if limit == 1 else (lambda x: x <= F(a, b)); out += [k, word, int(limit > 0 and side(v) != side(F(k, scale))), 1, k]
    return out


def mask(q):
    (s, x0, y0, reach), i = take(q, 1, 4); o, i = outline_at(q, i)
    if i != len(q): return [2]
    if bad_grid(s, x0, y0): return [50]
    if bad_corner([o]): return [51]
    if not 0 <= reach <= 10**20: return [52]
    cs = [c for p in o for r in p for c in r]
    if not cs: return [53]
    xs, ys = zip(*cs); c0, c1 = floor(F(min(xs) - reach - x0, s)), ceil(F(max(xs) + reach - x0, s)); r0, r1 = floor(F(y0 - max(ys) - reach, s)), ceil(F(y0 - min(ys) + reach, s))
    if r1 - r0 > 10**5 or c1 - c0 > 10**5: return [54]
    out = [0, r0, c0, r1 - r0, c1 - c0]
    for r in range(r0, r1):
        for c in range(c0, c1):
            w, n = x0 + c * s, y0 - r * s
            # A square without a side near it is wholly in or wholly out: then any of its points will do.
            out.append(int(any(distance2(e, w, w + s, n - s, n) <= reach**2 for e in edges(o)) or inside(o, w + F(s, 3), n - F(s, 7))))
    return out


def tiles(q):
    (size, down, across, row0, col0, gap, m), i = take(q, 1, 7)
    bits, i = take(q, i, m); (n,), i = take(q, i, 1); ts = []
    if n < 0: return [2]
    for _ in range(n):
        (h, v, made, high, wide), i = take(q, i, 5)
        if high < 0 or wide < 0: return [2]
        values, i = take(q, i, high * wide); ts.append((h, v, made, high, wide, values))
    if i != len(q): return [2]
    if not 1 <= size <= 10**4 or not 1 <= down <= 10**5 or not 1 <= across <= 10**5 or far(row0, 10**9) or far(col0, 10**9): return [60]
    if m != down * across or set(bits) - {0, 1}: return [61]
    wide_ = lambda v: not -2**31 <= v < 2**31
    if wide_(gap) or any(t[3] != size or t[4] != size or any(far(v, 10**18) for v in t[:3]) or any(map(wide_, t[5])) for t in ts): return [62]
    there = {}
    for t in sorted(ts, key=lambda t: t[2], reverse=True): there.setdefault(t[:2], t[5])
    out, gone = [0], set()
    for k, b in enumerate(bits):
        (v, y), (h, x) = divmod(row0 + k // across, size), divmod(col0 + k % across, size)
        if not b: out.append(gap)
        elif (h, v) in there: out.append(there[h, v][y * size + x])
        else: out.append(gap); gone.add((h, v))
    return out + [len(gone)] + [z for t in sorted(gone) for z in t]


def answer(q):
    try: return {1: areas, 2: pixels, 3: figures, 4: stored, 5: mask, 6: tiles}[q[0]](q)
    except (IndexError, KeyError, ValueError): return [2]


# {1 Made-up questions}  Small numbers, so that ties, corners on sides and equal outlines are frequent. A tenth has one number changed.
def flat(o): return [len(o)] + [v for p in o for v in [len(p)] + [w for r in p for w in [len(r)] + [z for c in r for z in c]]]


def made(r):
    s = r.choice((2, 4, 6, 10)); x0, y0 = r.randint(-9, 9), r.randint(-9, 9); down, across = r.randint(1, 5), r.randint(1, 5)
    def corner(): return (x0 + r.randint(-s, (across + 1) * s) if r.random() < .6 else x0 + r.randint(-1, across + 1) * s // r.choice((1, 2)), y0 - r.randint(-s, (down + 1) * s) if r.random() < .6 else y0 - r.randint(-1, down + 1) * s // r.choice((1, 2)))
    def ring():
        n = r.choice((0, 1, 2, 3, 3, 4, 5, 7)) if r.random() < .8 else 4
        if n == 4: (a, b), (c, d) = corner(), corner(); return [(a, b), (c, b), (c, d), (a, d)]
        if r.random() < .3: a = corner(); return [(a[0] + r.randint(-2, 2), a[1] + r.randint(-2, 2)) for _ in range(n)]
        return [corner() for _ in range(n)]
    def outline(): return [[ring() for _ in range(r.choice((1, 1, 2, 3)))] for _ in range(r.choice((0, 1, 1, 1, 2)))]
    k = r.randint(1, 6)
    if k == 1:
        big = r.choice((1, 10**13, 10**14, 3 * 10**13)); q = [1, w := r.randint(1, 3)] + [v for _ in range(w) for v in flat([[[(x * big, y * big) for x, y in ring_] for ring_ in p] for p in outline()])]
    elif k == 2:
        os = [outline() for _ in range(r.choice((1, 1, 2, 3)))]; os += [r.choice(os)] * r.choice((0, 0, 1)); q = [2, r.randint(0, 1), s, x0, y0, down, across, len(os)] + [v for o in os for v in flat(o)]
    elif k == 3:
        f, n, g = r.randint(1, 3), r.randint(0, 9), r.randint(1, 4); q = [3, f, r.randint(0, 2), r.choice((1, 2, 100)), g, n]
        val = lambda: [0, 0] if r.random() < .3 else [1, r.randint(-6, 6)]
        for _ in range(n): q += [r.randint(1, g), r.randint(1, 4)] + val() + (val() if f == 2 else [])
    elif k == 4:
        limit = r.randint(0, 2); n = r.randint(0, 5); q = [4, r.randint(0, 1), r.randint(0, 1), r.choice((1, 2, 100, 10**6)), limit] + ([r.randint(-5, 5), r.randint(1, 4)] if limit else [0, 1]) + [n]
        for _ in range(n): q += r.choice(([0, 0, 1], [1, r.randint(-20, 20), r.randint(1, 8)], [1, r.randint(-140000, 140000), r.randint(1, 4)]))
    elif k == 5: q = [5, s, x0, y0, r.choice((0, 0, 1, 2, 3, s, 2 * s))] + flat(outline())
    else:
        size, down, across = r.randint(1, 3), r.randint(1, 5), r.randint(1, 5); row0, col0 = r.randint(-4, 4), r.randint(-4, 4); n = r.randint(0, 6)
        q = [6, size, down, across, row0, col0, -9, down * across] + [int(r.random() < .7) for _ in range(down * across)] + [n]
        for i in range(n): q += [r.randint(-2, 2), r.randint(-2, 2), r.randint(0, 2), size, size] + [100 * i + j for j in range(size * size)]
    if r.random() < .1: q[r.randrange(len(q))] += r.choice((-1, 1, 2, -7, 10**6, -10**25))
    return q
