"""The rule once more in Python, written from the words of rule_1.md, to compare the built program with. A test and no proof.
model(line) is the answer line of a question of section 2, 3, 4 or 7. potential, clart and heights take the numbers of a file and give the
reason of a refusal or the numbers that are given out. made and made_file make questions up."""
import math, struct
from fractions import Fraction as F
M = -10 ** 18
half_up = lambda v: math.floor(F(v) + F(1, 2))
limit = 100_000_000

# {1 Questions as numbers}
text = lambda t: [-1] if t is None else [len(t), *map(ord, t)]
flat = lambda l: [v for part in l for v in part]
ring = lambda p: [len(p), *flat(p)]
part = lambda p: [len(p), *flat(map(ring, p))]
region = lambda r: [len(r), *flat(map(part, r))]
things = lambda r: sum(1 + sum(1 + len(p) for p in q) for q in r)
def streams(kx, ky, area, times, outline, lines, total=None):
    n = things(outline) + sum(1 + sum(1 + len(p) for p in ps) for _, ps in lines)
    return [2, kx, ky, area, times, n if total is None else total, *region(outline), len(lines), *flat([k, *part(ps)] for k, ps in lines)]
def raster(side, edge, take, outlines, total=None):
    n = sum(1 + things(r) for _, r in outlines)
    return [3, side, edge, take, n if total is None else total, len(outlines), *flat([M if v is None else v, *region(r)] for v, r in outlines)]
def rock(how, skip, once, group, name, age, aquifers, may):
    return [4, how, skip, once, *text(group), *text(name), *text(age), len(aquifers), *flat([*text(p), *text(m), *text(a), -1 if f is None else f] for p, m, a, f in aquifers), len(may), *may]
yields = lambda take, texts: [7, take, len(texts), *flat(map(text, texts))]

# {1 Reading}
class Wrong(Exception): pass
class Numbers:
    def __init__(self, l): self.l, self.i = l, 0
    def next(self):
        if self.i == len(self.l): raise Wrong
        self.i += 1; return self.l[self.i - 1]
    def many(self, one):
        n = self.next()
        if n < 0: raise Wrong
        return [one() for _ in range(n)] if n <= len(self.l) else self.short()
    def short(self): raise Wrong
    def mark(self):
        v = self.next()
        if v not in (0, 1): raise Wrong
        return v
    def text(self):
        n = self.next()
        if n == -1: return None
        if n < 0 or self.i + n > len(self.l): raise Wrong
        self.i += n; return self.l[self.i - n:self.i]
    def path(self): return self.many(lambda: (self.next(), self.next()))
    def paths(self): return self.many(self.path)
    def end(self):
        if self.i != len(self.l): raise Wrong

# {1 Outlines}
def edges(p): return [(p[i - 1], p[i]) for i in range(len(p))]
def in_ring(p, x, y):
    n = 0
    for a, b in edges(p):
        if (a[1] > y) != (b[1] > y): n += a[0] + (y - a[1]) * F(b[0] - a[0], b[1] - a[1]) > x
    return n % 2 == 1
def inside(r, x, y): return any(sum(in_ring(p, x, y) for p in q) % 2 for q in r)
far = lambda c: abs(c[0]) > 180 * 10 ** 15 or abs(c[1]) > 60 * 10 ** 15

# {1 Section 2}
def share(r, p, q):
    """The edge is cut at each latitude of a corner and where it crosses an edge or runs into its line."""
    dx, dy = q[0] - p[0], q[1] - p[1]; cuts = {F(0), F(1)}
    for part_ in r:
        for ring_ in part_:
            for a, b in edges(ring_):
                if dy: cuts.add(F(a[1] - p[1], dy))
                d = dx * (b[1] - a[1]) - dy * (b[0] - a[0])
                if d: cuts.add(F((a[0] - p[0]) * (b[1] - a[1]) - (a[1] - p[1]) * (b[0] - a[0]), d))
    l = sorted(s for s in cuts if 0 <= s <= 1)
    return sum((v - u for u, v in zip(l, l[1:]) if inside(r, p[0] + (u + v) / 2 * dx, p[1] + (u + v) / 2 * dy)), F(0))
def length(kx, ky, p, q):
    n = 4 * (((q[0] - p[0]) * kx) ** 2 + ((q[1] - p[1]) * ky) ** 2); d = 0  # in units of 10^-24
    low, high = 0, math.isqrt(n) + 2
    while low < high:
        d = (low + high + 1) // 2
        if (2 * d - 1) ** 2 * 10 ** 24 <= n: low = d
        else: high = d - 1
    return low
def section_2(q):
    kx, ky, area, times, total = (q.next() for _ in range(5))
    if total > limit: return [21]
    r = q.many(q.paths); lines = q.many(lambda: (q.next(), q.paths())); q.end()
    if total != things(r) + sum(1 + sum(1 + len(p) for p in ps) for _, ps in lines): raise Wrong
    if not (1 <= kx <= 120 * 10 ** 6 and 1 <= ky <= 120 * 10 ** 6): return [22]
    if not 0 <= area <= 10 ** 17: return [23]
    if any(far(c) for ps in [*r, *(ps for _, ps in lines)] for p in ps for c in p): return [24]
    if times not in (1, 100): return [25]
    if any(abs(k) > 10 ** 6 for k, _ in lines): return [26]
    l = [F(0)] * 12
    for k, ps in lines: l[k - 1 if 1 <= k <= 11 else 11] += sum(share(r, a, b) * length(kx, ky, a, b) for p in ps for a, b in zip(p, p[1:]))
    w = [F(65 - 5 * k, 385) * times * l[k - 1] for k in range(1, 12)]; dense = lambda v: half_up(10 ** 7 * v / area) if area else -1
    return [0, *(half_up(v / 1000) for v in l), dense(sum(l[:11])), *map(dense, w), dense(sum(w))]

# {1 Section 3}
def touches(a, b, west, south, east, north):
    """Some point of the edge is strictly in the square: from the shares at which it goes in and comes out."""
    low, high = F(0), F(1); open_ = False
    for p, d, u, v in ((a[0], b[0] - a[0], west, east), (a[1], b[1] - a[1], south, north)):
        if d == 0:
            if not u < p < v: return False
        else: s, t = sorted((F(u - p, d), F(v - p, d))); low, high, open_ = max(low, s), min(high, t), True
    return low < high if open_ else True
def section_3(q):
    side = q.next(); edge, take = q.mark(), q.mark(); total = q.next()
    if total > limit: return [31]
    l = q.many(lambda: (q.next(), q.many(q.paths))); q.end()
    if total != sum(1 + things(r) for _, r in l): raise Wrong
    if not 1 <= side <= 10 ** 15: return [32]
    corners = [c for _, r in l for p in r for g in p for c in g]
    if any(map(far, corners)): return [33]
    if any(v != M and abs(v) > 10 ** 15 for v, _ in l): return [34]
    if not corners: return [35]
    west, north = min(c[0] for c in corners), max(c[1] for c in corners); many = lambda n: -(-n // side) if edge else n // side
    cols, rows = many(max(c[0] for c in corners) - west), many(north - min(c[1] for c in corners))
    if not cols or not rows: return [36]
    if cols * rows > 10 ** 9: return [37]
    out = []
    for r in range(rows):
        for c in range(cols):
            w, n = west + c * side, north - r * side; v = M
            for value, g in l:
                if inside(g, F(2 * w + side, 2), F(2 * n - side, 2)) or take and any(touches(a, b, w, n - side, w + side, n) for p in g for h in p for a, b in edges(h)): v = value
            out.append(v)
    return [0, rows, cols, *out]

# {1 Section 4}
small = lambda t: [c + 32 if 65 <= c <= 90 else c for c in t]
def words(t):
    out = [[]]
    for c in small(t or []):
        if c in map(ord, ' ,/\\()&*-'): out.append([])
        else: out[-1].append(c)
    return [tuple(w) for w in out if w]
def section_4(q):
    how, skip, once = q.mark(), q.mark(), q.mark(); texts = [q.text() for _ in range(3)]
    l = q.many(lambda: (q.text(), q.text(), q.text(), q.next())); may = q.many(q.next); q.end()
    if len(l) > 10 ** 6 or len(may) > 10 ** 6 or any(len(t or []) > 10_000 for t in [*texts, *(t for a in l for t in a[:3])]): return [41]
    if any(abs(v) > 10 ** 6 for v in may): return [42]
    if any(not -1 <= a[3] <= 10_000 for a in l): return [43]
    def own(t):
        w = [v for v in words(t) if not (skip and ''.join(chr(c) if 0 <= c < 128 else '?' for c in v) in ('and', 'in', 'of', 'or', 'to', 'with'))]; return list(dict.fromkeys(w)) if once else w
    group, name, age = map(own, texts)
    def hits(ws, t):
        if t is None: return 0
        if how == 0: return sum(w in words(t) for w in ws)
        t = small(t); return sum(any(t[i:i + len(w)] == list(w) for i in range(len(t))) for w in ws)
    cls = lambda f: -1 if f == -1 else 3 if f < 1000 else 2 if f <= 1500 else 1
    left = []
    for i, (p, m, a, f) in enumerate(l, 1):
        fit = hits(group, p) + hits(name, m) + hits(name, p) + hits(group, m)
        if i in set(may) and fit: left.append((fit + hits(age, a), -i, cls(f)))
    if not left: return [0, 0, 0, -1, 0]
    s, i, c = max(left); return [0, -i, s, c, int(any(t == s and d != c for t, _, d in left))]

# {1 Section 7}
TABLE = {'': None, '-': None, 'Not Explored': None, 'Upto 1%': 100, 'Upto 1.2%': 120, 'Upto 1.5%': 150, 'Up to 1.5%': 150, 'Upto 2%': 200, 'Upto 2.5%': 250, 'Upto 3%': 300, 'Upto 3 %': 300,
 'Upto 3.5%': 350, 'Upto -3.5%': 350, 'Upto 4%': 400, 'Upto 5%': 500, 'Upto 5-2%': 500, 'Upto 6%': 600, 'Upto 8%': 800, '0.08': 800, 'Upto 9%': 900, 'Upto 15%': 1500, '1-1.5%': (100, 150), '1-2%': (100, 200),
 '1-2.5': (100, 250), '1.5-2%': (150, 200), '2-3%': (200, 300), '6 - 8%': (600, 800), '6 - 10%': (600, 1000), '6 - 12%': (600, 1200), '6 - 15%': (600, 1500), '6 - 16%': (600, 1600), '8 - 10%': (800, 1000),
 '8 - 12%': (800, 1200), '8 - 15%': (800, 1500), '8 - 16%': (800, 1600), '8 - 18%': (800, 1800), '8 - 20%': (800, 2000)}
def section_7(q):
    take = q.mark(); l = q.many(q.text); q.end()
    if len(l) > 10 ** 6 or any(len(t or []) > 10_000 for t in l): return [71]
    out = []
    for i, t in enumerate(l, 1):
        t = list(t or [])
        while t[:1] == [32]: t.pop(0)
        while t[-1:] == [32]: t.pop()
        t = ''.join(chr(c) if 0 <= c < 128 else '\x01' for c in t)
        if t not in TABLE: return [72, i]
        v = TABLE[t]; out.append(-1 if v is None else v if isinstance(v, int) else sum(v) // 2 if take else v[1])
    return [0, *out]

def model(line):
    try: l = [int(w) if w.lstrip('-').isdigit() and w.isascii() and w.count('-') <= (w[0] == '-') else 1 / 0 for w in line.replace('\t', ' ').replace('\r', ' ').split(' ') if w]
    except ZeroDivisionError: return '1'
    q = Numbers(l)
    try: out = {2: section_2, 3: section_3, 4: section_4, 7: section_7}[q.next()](q)
    except (Wrong, KeyError): return '2'
    return ' '.join(map(str, out))

# {1 The files of sections 5 and 6}  Numbers in, a reason or a list of numbers out.
def potential_file(own, lo, hi, pixels): return struct.pack('<4q', 0 if own else 1, lo, hi, len(pixels)) + b''.join(struct.pack('<q3B', M if d is None else d, inside_, 2 if l is None else l, k or 0) for d, inside_, l, k in pixels)
def potential(own, lo, hi, pixels):
    """A pixel is its density, whether it is in the region, its lineament and its rock. None is missing."""
    if not own and max(abs(lo), abs(hi)) > 10 ** 15: return 52
    if not own and lo > hi: return 53
    if any(d is not None and abs(d) > 10 ** 15 for d, *_ in pixels): return 54
    if own: l = [d for d, i, _, _ in pixels if i and d is not None]; lo, hi = (min(l), max(l)) if l else (0, 0)
    def one(d, i, l, k):
        if not i or d is None or l is None or not k: return 0
        s = 1 if 1000 * (d - lo) <= 334 * (hi - lo) else 2 if 1000 * (d - lo) <= 667 * (hi - lo) else 3
        return 1 if l else {1: 1, 2: 1, 3: 2, 4: 2, 6: 3, 9: 3}[s * k]
    return [one(*p) for p in pixels]
def clart_file(fill, top, pixels): return struct.pack('<4q', fill, top is not None, top or 0, len(pixels)) + b''.join(bytes([i, p or 0]) + (b'\0' * 32 if t is None else t[0].to_bytes(16, 'little') + t[1].to_bytes(16, 'little')) for i, p, t in pixels)
def clart(fill, top, pixels):
    """A pixel is whether it is in the region, its potential, and T as two numbers."""
    if top is not None and not 0 <= top <= 10 ** 6: return 62
    if any(t is not None and (F(*t) > 242_000_000 or F(*t).denominator > 16 * 10 ** 24) for *_, t in pixels): return 63
    most = F(top, 10_000) ** 2 if top is not None else max((F(*t) for i, _, t in pixels if i and t is not None), default=F(0))
    def one(i, p, t):
        if not i or not p or t is None: return 255
        t = F(*t)
        if 100 * t > 9 * most: return 5
        if most > 0 and 16 * t >= most: return 4
        return p if 25 * t <= most or p == 2 or fill else 0
    return [one(*p) for p in pixels]
def heights_file(h, w, east, south, rows, cols, heights): return struct.pack(f'<{6 + len(east) + len(south)}q{len(heights)}i', h, w, len(east), len(south), rows, cols, *east, *south, *(-10 ** 6 if v is None else v for v in heights))
def heights(h, w, east, south, rows, cols, heights):
    if not (1 <= h <= 40_000 and 1 <= w <= 40_000): return 81
    if len(east) != h or len(south) != h: return 82
    if any(not 1000 <= v <= 10 ** 6 for v in east + south): return 83
    if rows != h or cols != w: return 84
    if any(v is not None and not -100_000 <= v <= 10 ** 6 for v in heights): return 85
    at = lambda r, c: heights[r * w + c] if 0 <= r < h and 0 <= c < w else None
    def g(a, own, b, size): return None if a is None and b is None else F(10 * (b - a), 2 * size) if a is not None and b is not None else F(10 * (b - own if a is None else own - a), size)
    out = []
    for r in range(h):
        for c in range(w):
            own = at(r, c); x, y = (None, None) if own is None else (g(at(r, c - 1), own, at(r, c + 1), east[r]), g(at(r - 1, c), own, at(r + 1, c), south[r]))
            out.append(None if x is None or y is None else x * x + y * y)
    return out

# {1 Made-up questions}
def made(r):
    """A question of one line, often at a limit and now and then a wrong one. Corners lie on a small lattice, so that edges run through corners and along each other."""
    section = r.choice([2, 3, 4, 7]); n = r.choice([2, 4, 6]); unit = r.choice([1, 7, 10 ** 13])
    corner = lambda: (r.randint(-n, n) * unit, r.randint(-n, n) * unit)
    path = lambda most: [corner() for _ in range(r.choice([0, 1, 2, 3, 3, 4, 4, most]))]
    outline = lambda: [[path(7) for _ in range(r.choice([0, 1, 1, 2]))] for _ in range(r.choice([0, 1, 1, 2]))]
    rare = lambda usual, *odd: r.choice(odd) if r.random() < 0.03 else usual
    if section == 2:
        lines = [(rare(r.choice([1, 2, 5, 10, 11, 12, 0]), 10 ** 6 + 1, -10 ** 6, 10 ** 6), [path(6) for _ in range(r.choice([0, 1, 1, 2]))]) for _ in range(r.randint(0, 4))]
        k = lambda: rare(r.choice([1, 10 ** 8, 120 * 10 ** 6, 99_999_999]), 0, 120 * 10 ** 6 + 1)
        q = streams(k(), k(), rare(r.choice([0, 1, 10 ** 10, 999, 10 ** 17]), -1, 10 ** 17 + 1), rare(r.choice([1, 100]), 2), outline(), lines, rare(None, 5, limit + 1))
    elif section == 3:
        q = raster(rare(r.choice([1, 2, 3]) * max(unit // 2, 1), 0, 10 ** 15 + 1), r.randint(0, 1), rare(r.randint(0, 1), 2), [(rare(r.choice([1, 2, 3, None]), 10 ** 15, 10 ** 15 + 1), outline()) for _ in range(r.randint(0, 4))], rare(None, 5, limit + 1))
    elif section == 4:
        pool = ['Sand', 'SAND', 'Sandstone', 'stone', 'and', 'of', 'Shale', 'shale', 'Eocene', 'with', 'x', '\t']; cut = [' ', ',', '/', '\\', '(', ')', '&', '*', '-', ', ', '+']
        t = lambda: None if r.random() < 0.1 else ''.join(r.choice(pool) + r.choice(cut) for _ in range(r.randint(0, 4)))[r.randint(0, 1):]
        l = [(t(), t(), t(), rare(r.choice([None, 0, 999, 1000, 1500, 1501, 10_000]), 10_001, -2)) for _ in range(r.randint(0, 5))]
        q = rock(r.randint(0, 1), r.randint(0, 1), r.randint(0, 1), t(), t(), t(), l, [rare(r.randint(0, 6), 10 ** 6, 10 ** 6 + 1) for _ in range(r.randint(0, 8))])
    else:
        t = lambda: rare(None if r.random() < 0.1 else ' ' * r.randint(0, 2) + r.choice(list(TABLE)) + ' ' * r.randint(0, 2), 'Upto  2%', 'x', '2 - 3%')
        q = yields(r.randint(0, 1), [t() for _ in range(r.randint(0, 8))])
    if r.random() < 0.03: q = q[:-1]
    if r.random() < 0.03: q = q + [0]
    return q
def made_potential(r):
    d = lambda: None if r.random() < 0.1 else r.choice([0, 334, 335, 667, 668, 1000, r.randint(-1000, 1000)]); lo = r.randint(-5, 5)
    return (r.random() < 0.6, lo, lo + r.choice([0, 1, 1000, 1000, -1] if r.random() < 0.1 else [0, 1, 1000]), [(d(), r.random() < 0.85, r.choice([0, 0, 0, 1, None]), r.choice([None, 1, 2, 3, 1, 2, 3])) for _ in range(r.randint(0, 30))])
def made_clart(r):
    k = r.choice([1, 3, 10 ** 12]); t = lambda: None if r.random() < 0.1 else (r.choice([0, 400, 625, 900, 901, 899, 624, 626, 399, 401, 10_000, r.randint(0, 10_000)]) * k, 10_000 * k)
    return (r.randint(0, 1), r.choice([None, None, 0, 10_000, 4_000, 10 ** 6]), [(r.random() < 0.85, r.choice([None, 1, 2, 3, 1, 2, 3]), t()) for _ in range(r.randint(0, 30))])
def made_heights(r):
    h, w = r.randint(1, 5), r.randint(1, 5); size = lambda: [r.choice([1000, 30_000, 10 ** 6, r.randint(1000, 10 ** 6)]) for _ in range(h)]
    return (h, w, size(), size(), h, w, [None if r.random() < 0.15 else r.choice([-100_000, 10 ** 6, r.randint(0, 5000)]) for _ in range(h * w)])
