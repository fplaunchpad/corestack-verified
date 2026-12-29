"""The rule once more in Python, slow and by other ways, to test the program against; nothing is proved by it. [answer] takes a line and gives the line
that is wanted. [made] makes up a question, and the functions before it write one down."""
import json, random
from fractions import Fraction as F
from math import floor

# {1 Writing a question}
E15 = 10 ** 15
def ring(r): return [len(r), *(v for p in r for v in p)]
def outline(o): return [len(o), *(v for p in o for v in [len(p), *(w for r in p for w in ring(r))])]
def maybe(v): return [0] if v is None else [1, v]
def text(s): return [-1] if s is None else [len(s), *(map(ord, s) if isinstance(s, str) else s)]
def many(l, f): return [len(l), *(v for x in l for v in f(x))]
def repair(fill, kx, ky, o, points): return [2, ['odd', 'round', 'side'].index(fill), kx, ky, *outline(o), *ring(points)]
def remain(source, least, shapes): return [3, ['column', 'each', 'drawn'].index(source), least, *many(shapes, lambda s: maybe(s[0]) + maybe(s[1]))]
def grid(m): x0, y0, dx, dy, rows = m; return [x0, y0, dx, dy, *many(rows, lambda r: many(r, maybe))]
def pixels(take, kx, ky, area, grow, small, o, m, n): return [4, ['centre', 'touched'].index(take), kx, ky, area, grow, small, *outline(o), *grid(m), *grid(n)]
def place(p): return text(p[0]) + outline(p[1])
def places(meet, bodies, sheds, villages): return [5, ['touch', 'area'].index(meet), *many(bodies, outline), *many(sheds, place), *([-1] if villages is None else many(villages, place))]
def records(noarea, keep, reach, columns, census, waters, points):
    """waters: (outline, size, values), points: (x, y, kx, ky, size, values)"""
    return [6, ['zero', 'only'].index(noarea), ['closest', 'first'].index(keep), reach, *many(columns, text), *many(census, text),
            *many(waters, lambda w: [w[1], *many(w[2], text), *outline(w[0])]), *many(points, lambda p: [*p[:4], *maybe(p[4]), *many(p[5], text)])]
def merge(meet, join, bodies, ponds): return [7, ['touch', 'area'].index(meet), ['groups', 'each'].index(join), *many(bodies, outline), *many(ponds, outline)]
def say(q): return ' '.join(map(str, q))

# {1 Reading one}
class Bad(Exception): pass
class Reader:
    def __init__(self, l): self.l, self.i = l, 0
    def one(self):
        if self.i >= len(self.l): raise Bad
        self.i += 1; return self.l[self.i - 1]
    def of(self, *names):
        v = self.one()
        if not 0 <= v < len(names): raise Bad
        return names[v]
    def list(self, f):
        n = self.one()
        if n < 0 or n > len(self.l): raise Bad
        return [f() for _ in range(n)]
    def corner(self): return self.one(), self.one()
    def outline(self): return self.list(lambda: self.list(lambda: self.list(self.corner)))
    def maybe(self): return self.one() if self.of(False, True) else None
    def char(self):
        c = self.one()
        if not (0 <= c < 0xD800 or 0xE000 <= c < 0x110000): raise Bad
        return chr(c)
    def text(self): return ''.join(self.list(self.char))
    def name(self):
        if self.i < len(self.l) and self.l[self.i] == -1: self.i += 1; return None
        return self.text()
    def place(self): return self.name(), self.outline()
    def map(self): return self.one(), self.one(), self.one(), self.one(), self.list(lambda: self.list(self.maybe))
    def end(self):
        if self.i != len(self.l): raise Bad

# {1 Points}
def edges(r): return [(r[i], r[(i + 1) % len(r)]) for i in range(len(r))]
def all_edges(o): return [e for p in o for r in p for e in edges(r)]
def counted(r, x, y):
    """How many edges go up and how many go down, of those that count."""
    up = down = 0
    for (ax, ay), (bx, by) in edges(r):
        if (ay > y) != (by > y) and ax + F((y - ay) * (bx - ax), 1) / (by - ay) > x: up, down = up + (by > ay), down + (by < ay)
    return up, down
def direction(r): return 1 if sum(a[0] * b[1] - b[0] * a[1] for a, b in edges(r)) > 0 else -1
def filled(fill, o, x, y):
    c = [[counted(r, x, y) for r in p] for p in o]
    if fill == 'odd': return any(sum((u + d) % 2 for u, d in p) % 2 for p in c)
    t = [[u - d for u, d in p] for p in c]
    if fill == 'round': return any(p and p[0] and not any(p[1:]) for p in t)
    return sum((-1 if i else 1) * direction(r) * v for p, q in zip(o, t) for i, (r, v) in enumerate(zip(p, q))) >= 1
def areas(o, tests):
    """The area of the points for which each test holds, in square units: at the middle of each piece between two heights, and between two edges there."""
    es = [e for e in all_edges(o) if e[0][1] != e[1][1]]; heights = {p[1] for e in es for p in e}
    for i, ((ax, ay), (bx, by)) in enumerate(es):
        for (cx, cy), (dx, dy) in es[:i]:
            t = (bx - ax) * (dy - cy) - (by - ay) * (dx - cx)
            if t:
                y = ay + F((cx - ax) * (dy - cy) - (cy - ay) * (dx - cx), t) * (by - ay)
                if max(min(ay, by), min(cy, dy)) < y < min(max(ay, by), max(cy, dy)): heights.add(y)
    heights = sorted(heights); sums = [F(0)] * len(tests)
    for low, high in zip(heights, heights[1:]):
        m = F(low + high) / 2; xs = sorted(ax + (m - ay) * F(bx - ax, by - ay) for (ax, ay), (bx, by) in es if min(ay, by) < m < max(ay, by))
        for w, e in zip(xs, xs[1:]):
            if w < e:
                for i, test in enumerate(tests): sums[i] += (e - w) * (high - low) * test((w + e) / 2, m)
    return sums
def nearest(v): return floor(v + F(1, 2))
def on_edge(e, x, y):
    (ax, ay), (bx, by) = e; return (bx - ax) * (y - ay) == (by - ay) * (x - ax) and min(ax, bx) <= x <= max(ax, bx) and min(ay, by) <= y <= max(ay, by)
def belongs(o, x, y): return filled('odd', o, x, y) or any(on_edge(e, x, y) for e in all_edges(o))
def cut(e, f):
    """Two edges have a common point: solved for the shares of both ways."""
    (ax, ay), (bx, by) = e; (cx, cy), (dx, dy) = f; t = (bx - ax) * (dy - cy) - (by - ay) * (dx - cx)
    if t == 0: return on_edge(e, *f[0]) or on_edge(e, *f[1]) or on_edge(f, *e[0]) or on_edge(f, *e[1])
    return 0 <= F((cx - ax) * (dy - cy) - (cy - ay) * (dx - cx), t) <= 1 and 0 <= F((cx - ax) * (by - ay) - (cy - ay) * (bx - ax), t) <= 1
def meets(how, o, p):
    if how == 'area': return areas(o + p, [lambda x, y: filled('odd', o, x, y) and filled('odd', p, x, y)])[0] > 0
    return any(cut(e, f) for e in all_edges(o) for f in all_edges(p)) or any(belongs(p, *e[0]) for e in all_edges(o)) or any(belongs(o, *e[0]) for e in all_edges(p))
def close(e, x, y, kx, ky, reach):
    """The nearest point of the edge is at most [reach] mm away: all in mm, as fractions."""
    (ax, ay), (bx, by) = [(F(px * kx, E15), F(py * ky, E15)) for px, py in e]; x, y = x * F(kx, E15), y * F(ky, E15); dx, dy = bx - ax, by - ay; n = dx * dx + dy * dy
    t = 0 if n == 0 else min(1, max(0, ((x - ax) * dx + (y - ay) * dy) / n)); return (ax + t * dx - x) ** 2 + (ay + t * dy - y) ** 2 <= reach ** 2
def inside(e, w, s, east, n):
    """The edge has a point strictly within the box: what is left of its way between the sides is not empty."""
    (ax, ay), (bx, by) = e; low, high, strict = F(0), F(1), False
    for a, b, p, q in ((ax, bx, w, east), (ay, by, s, n)):
        if a == b:
            if not p < a < q: return False
        else: u, v = sorted((F(p - a, b - a), F(q - a, b - a))); low, high = max(low, u), min(high, v); strict = True
        if ax != bx or ay != by:
            if not low < high: return False
    return True

# {1 The sections}
def lands_ok(l): return all(abs(x) <= 180 * E15 and abs(y) <= 60 * E15 for o in l for p in o for r in p for x, y in r)
def things(l): return sum(1 + sum(1 + sum(1 + len(r) for r in p) for p in o) for o in l)
def scale_ok(*k): return all(1 <= v <= 120_000_000 for v in k)
def area_ok(*l): return all(v is None or 0 <= v <= 10 ** 17 for v in l)
def first(*reasons): return next((i for i, r in enumerate(reasons) if r()), None)
def section2(r):
    fill, kx, ky = r.of('odd', 'round', 'side'), r.one(), r.one(); o = r.outline(); points = r.list(r.corner); r.end()
    why = first(lambda: things([o]) + len(points) > 10 ** 8, lambda: not scale_ok(kx, ky), lambda: not lands_ok([o]), lambda: not lands_ok([[[points]]]))
    if why is not None: return [20 + why]
    way = {f: (lambda x, y, f=f: filled(f, o, x, y)) for f in ('odd', 'round', 'side')}; a, b, c = way['odd'], way['round'], way['side']; w = way[fill]
    s = areas(o, [w, lambda x, y: a(x, y) and not w(x, y), lambda x, y: w(x, y) and not a(x, y), lambda x, y: len({a(x, y), b(x, y), c(x, y)}) > 1])
    return [0, *(nearest(v * kx * ky / E15 ** 2 / 100) for v in s[:3]), int(s[3] == 0), *(int(filled(fill, o, *p)) for p in points)]
def section3(r):
    source, least = r.of('column', 'each', 'drawn'), r.one(); l = r.list(lambda: (r.maybe(), r.maybe())); r.end()
    why = first(lambda: len(l) > 10 ** 6, lambda: not area_ok(least), lambda: not all(area_ok(*s) for s in l))
    if why is not None: return [30 + why]
    column = any(d and s is not None for d, s in l); left, told = [], []
    for i, (d, s) in enumerate(l, 1):
        a = None if not d else d if source == 'drawn' or source == 'each' and s is None or source == 'column' and not column else s
        reason = 1 if d is None else 2 if d == 0 else 3 if a is None else 4 if a <= least else 0
        told += [reason, *maybe(a)]; left += [i] * (reason == 0)
    return [0, len(left), *left, *told]
def section4(r):
    take, kx, ky, area, grow, small = r.of('centre', 'touched'), r.one(), r.one(), r.one(), r.one(), r.one(); o = r.outline(); maps = r.map(), r.map(); r.end()
    why = first(lambda: things([o]) > 10 ** 8 or sum(len(row) for m in maps for row in m[4]) > 10 ** 9, lambda: not scale_ok(kx, ky), lambda: not area_ok(area), lambda: not lands_ok([o]), lambda: not (0 <= grow <= 10 ** 6 and area_ok(small)),
                lambda: not all(abs(m[0]) <= 180 * E15 and abs(m[1]) <= 60 * E15 and 1 <= m[2] <= E15 and 1 <= m[3] <= E15 for m in maps), lambda: any(len({len(row) for row in m[4]}) > 1 for m in maps),
                lambda: any(v is not None and abs(v) > E15 for m in maps for row in m[4] for v in row))
    if why is not None: return [40 + why]
    g = grow if area < small else 0; out = [0]; es = all_edges(o)
    for x0, y0, dx, dy, rows in maps:
        got = []
        for i, row in enumerate(rows):
            for j, v in enumerate(row):
                x, y = x0 + F(2 * j + 1, 2) * dx, y0 - F(2 * i + 1, 2) * dy
                if filled('odd', o, x, y) or (g > 0 and any(close(e, x, y, kx, ky, g) for e in es) if take == 'centre' else any(inside(e, x - F(dx, 2), y - F(dy, 2), x + F(dx, 2), y + F(dy, 2)) for e in es)): got.append(v)
        known = [v for v in got if v is not None]; out += [*maybe(max(known) if known else None), len(got), len(known)]
    return out
def section5(r):
    how = r.of('touch', 'area'); bodies, sheds = r.list(r.outline), r.list(r.place)
    if r.i < len(r.l) and r.l[r.i] == -1: r.i += 1; villages = None
    else: villages = r.list(r.place)
    r.end(); both = sheds + (villages or [])
    why = first(lambda: things(bodies + [o for _, o in both]) > 10 ** 8 or any(n is not None and len(n) > 10_000 for n, _ in both), lambda: not lands_ok(bodies + [o for _, o in both]), lambda: any(n is None for n, _ in sheds))
    if why is not None: return [50 + why]
    out = [0]
    for i, o in enumerate(bodies):
        w = [n for n, p in sheds if meets(how, o, p)]; out += [*text('_'.join(w + [str(i)]) if w else f'_{i}'), len(w)]
        if villages is None: out.append(0); continue
        v = [n for n, p in villages if meets(how, o, p)]; names = sorted({n for n in v if n is not None}); listed = json.dumps(names, ensure_ascii=False, separators=(',', ':'))
        out += [1, len(v), v.count(None), len(names), *text(', '.join(names) if names else None), *text(listed)]
    return out
def section6(r):
    noarea, keep, reach = r.of('zero', 'only'), r.of('closest', 'first'), r.one(); columns, census = r.list(r.text), r.list(r.text)
    def water(): size, own = r.one(), r.list(r.name); return r.outline(), size, own
    waters = r.list(water); points = r.list(lambda: (r.one(), r.one(), r.one(), r.one(), r.maybe(), r.list(r.name))); r.end(); size_ok = lambda v: v is None or 0 <= v <= 10 ** 13
    why = first(lambda: len(points) > 10 ** 6 or things([w[0] for w in waters]) > 10 ** 8 or max(len(columns), len(census)) > 1000, lambda: not 0 <= reach <= 10 ** 7, lambda: not all(scale_ok(*p[2:4]) for p in points), lambda: not lands_ok([w[0] for w in waters]),
                lambda: not lands_ok([[[[p[:2] for p in points]]]]), lambda: not all(size_ok(w[1]) for w in waters) or not all(size_ok(p[4]) for p in points), lambda: any(len(set(c)) < len(c) for c in (columns, census)), lambda: any(len(w[2]) != len(columns) for w in waters) or any(len(p[5]) != len(census) for p in points))
    if why is not None: return [60 + why]
    chosen = []
    for x, y, kx, ky, size, _ in points:
        near = [j for j, w in enumerate(waters, 1) if belongs(w[0], x, y) or any(close(e, x, y, kx, ky, reach) for e in all_edges(w[0]))]
        if size is None and noarea == 'only': chosen.append(near[0] if len(near) == 1 else 0)
        else: chosen.append(min(near, key=lambda j: (abs(waters[j - 1][1] - (size or 0)), j), default=0))
    keeps = []
    for j, w in enumerate(waters, 1):
        def rank(i): size = points[i - 1][4]; return (0, i) if keep == 'first' else (size is None and noarea == 'only', abs(w[1] - (size or 0)) if size is not None or noarea == 'zero' else 0, i)
        keeps.append(min((i for i, c in enumerate(chosen, 1) if c == j), key=rank, default=0))
    names = columns + [c for c in census if c not in columns and c != 'uid']; out = [0, *many(chosen, lambda v: [v]), *many(keeps, lambda v: [v]), *many(names, text)]
    for w, k in zip(waters, keeps):
        value = dict(zip(columns, w[2]))
        if k: value.update({c: v for c, v in zip(census, points[k - 1][5]) if c != 'uid' and v is not None})
        for n in names: out += text(value.get(n))
    return out
def section7(r):
    how, join = r.of('touch', 'area'), r.of('groups', 'each'); bodies, ponds = r.list(r.outline), r.list(r.outline); r.end()
    why = first(lambda: things(bodies + ponds) > 10 ** 8, lambda: not lands_ok(bodies + ponds))
    if why is not None: return [70 + why]
    pairs = {(i, j) for i, o in enumerate(bodies, 1) for j, p in enumerate(ponds, 1) if meets(how, o, p)}
    if join == 'each': lines = [([i], sorted(j for a, j in pairs if a == i)) for i in range(1, len(bodies) + 1)]
    else:
        group = {('b', i): i for i in range(1, len(bodies) + 1)} | {('p', j): len(bodies) + j for j in range(1, len(ponds) + 1)}  # each takes the lowest number of its group
        for _ in group:
            for i, j in pairs: group[('b', i)] = group[('p', j)] = min(group[('b', i)], group[('p', j)])
        lines = [(b, [j for j in range(1, len(ponds) + 1) if group[('p', j)] == g]) for g in range(1, len(bodies) + 1) if (b := [i for i in range(1, len(bodies) + 1) if group[('b', i)] == g])]
    lines += [([], [j]) for j in range(1, len(ponds) + 1) if not any(b == j for _, b in pairs)]
    out = [0, len(lines)]
    for b, p in lines: out += [*many(b, lambda v: [v]), *many(p, lambda v: [v]), *outline([q for i in b for q in bodies[i - 1]] + [q for j in p for q in ponds[j - 1]])]
    return out + many([j for j in range(1, len(ponds) + 1) if sum(j in p for _, p in lines) > 1], lambda v: [v])
def answer(line):
    words = [w for w in line.replace('\t', ' ').replace('\r', ' ').split(' ') if w]
    if not all(w.removeprefix('-').isdigit() and w.isascii() for w in words): return '1'
    r = Reader(list(map(int, words)))
    try: return say([section2, section3, section4, section5, section6, section7][r.of(None, None, *range(6))](r)) if words and int(words[0]) > 1 else '2'
    except (Bad, TypeError): return '2'

# {1 Making one up}  On a small grid, so that corners, sides and distances meet exactly.
def made(r, big=False):
    n = r.choice((3, 5, 8)); u = 10 ** 10
    def corners(k): return [(r.randint(0, n) * u, r.randint(0, n) * u) for _ in range(k)]
    def box(): a, b = corners(1)[0]; w, h = r.randint(1, 4) * u, r.randint(1, 4) * u; l = [(a, b), (a + w, b), (a + w, b + h), (a, b + h)]; return l if r.random() < .5 else l[::-1]
    def loop(): return box() if r.random() < .5 else corners(r.choice((0, 1, 2, 3, 3, 4, 4, 5, 6)))
    def land(): return [[loop() for _ in range(r.choice((0, 1, 1, 1, 2, 3)))] for _ in range(r.choice((0, 1, 1, 1, 2, 3)))]
    def area(top): return r.choice((None, 0, 1, r.randint(0, top), r.randint(0, 4)))
    def word(): return r.choice((None, '', 'a', 'b', 'ab', 'B', 'uid', 'z"', '\\', 'é', '\n', '\x01', '\x1f~', '\U0001F600', '\uffff', '_'))
    k = r.choice((100_000_000, 100_000_000, 120_000_000, 1, 77_777_777)); ky = r.choice((k, 100_000_000)); s = r.randint(2, 7)
    if s == 2: q = repair(r.choice(('odd', 'round', 'side')), k, ky, land(), [(r.randint(-1, 2 * n + 1) * u // 2, r.randint(-1, 2 * n + 1) * u // 2) for _ in range(r.randint(0, 8))])
    elif s == 3: q = remain(r.choice(('column', 'each', 'drawn')), r.choice((0, 1, 2, 50)), [(area(100), area(100)) for _ in range(r.randint(0, 6))])
    elif s == 4:
        def layer(): w = r.randint(0, 5); return r.randint(-2, 3) * u, r.randint(2, 9) * u, r.choice((1, 2, 3)) * u, r.choice((1, 2, 3)) * u, [[r.choice((None, 0, -3, 5, r.randint(-9, 9))) for _ in range(w)] for _ in range(r.randint(0, 5))]
        q = pixels(r.choice(('centre', 'touched')), k, ky, r.randint(0, 3), r.choice((0, 500, 1000, 1500, 2500)), r.choice((0, 2, 10)), land(), layer(), layer())
    elif s == 5: q = places(r.choice(('touch', 'area')), [land() for _ in range(r.randint(0, 3))], [(word() or 'x', land()) for _ in range(r.randint(0, 3))], r.choice((None, [(word(), land()) for _ in range(r.randint(0, 5))])))
    elif s == 6:
        c = r.sample(('a', 'b', 'uid', '', 'é', 'c'), r.randint(0, 4)); d = r.sample(('a', 'b', 'uid', '', 'é', 'c'), r.randint(0, 4))
        q = records(r.choice(('zero', 'only')), r.choice(('closest', 'first')), r.choice((0, 1000, 2000, 5000)), c, d, [(land(), r.randint(0, 9), [word() for _ in c]) for _ in range(r.randint(0, 4))], [(*corners(1)[0], k, ky, r.choice((None, r.randint(0, 12))), [word() for _ in d]) for _ in range(r.randint(0, 5))])
    else: q = merge(r.choice(('touch', 'area')), r.choice(('groups', 'each')), [land() for _ in range(r.randint(0, 4))], [land() for _ in range(r.randint(0, 4))])
    if r.random() < .15:  # one number is another, or one more or less
        i = r.randrange(len(q)); q[i] = r.choice((q[i] + 1, q[i] - 1, -1, 0, 1, 2, 10 ** 17 + 1, 61 * E15, -10 ** 20, 10 ** 9)); q = q[:-1] if r.random() < .1 else q
    return q
