"""Sections 4 to 7 of the rule once more, in Python, written from its words and not from the Vox files. It is a second program to test against and no proof.
shape_chains(q) takes the numbers of a line, None for M, and gives the numbers of its answer."""
import datetime, decimal, functools, math, re
from fractions import Fraction as F
NOTHING, ARGUMENT, SIZE, RANGE, CENTRE = 2, 11, 12, 13, 14
DEGREE = 10 ** 15
class NoQuestion(Exception): pass
class Refused(Exception): pass
class Words:
    def __init__(self, q): self.q = q; self.i = 0
    def value(self):
        if self.i == len(self.q): raise NoQuestion
        self.i += 1; return self.q[self.i - 1]
    def number(self):
        v = self.value()
        if v is None: raise NoQuestion
        return v
    def many(self, what, n=None):
        n = self.number() if n is None else n
        if not 0 <= n <= len(self.q): raise NoQuestion
        return [what() for _ in range(n)]
    def place(self):
        x = self.value(); return None if x is None else (x, self.number())
    def corner(self): return self.number(), self.number()
    def outline(self): return self.many(lambda: self.many(lambda: self.many(self.corner)))
    def shed(self): return self.number(), self.outline()
    def text(self):
        n = self.value()
        if n is None: return None
        l = self.many(self.number, n)
        if any(not 0 <= c < 0x110000 or 0xD800 <= c < 0xE000 for c in l): raise NoQuestion
        return ''.join(map(chr, l))
    def work(self): return self.place(), self.text(), self.text()
    def map_(self): return *(self.number() for _ in range(4)), self.many(lambda: self.many(self.value))
    def lines(self): return self.many(lambda: (self.text(), self.many(lambda: self.many(self.corner))))
    def lakes(self): return self.many(lambda: (self.text(), self.outline()))
    def end(self):
        if self.i != len(self.q): raise NoQuestion
def things(o): return sum(1 + sum(1 + len(r) for r in p) for p in o)
def off(c): return not (abs(c[0]) <= 180 * DEGREE and abs(c[1]) <= 60 * DEGREE)
def far(o): return any(off(c) for p in o for r in p for c in r)
def refuse(why, when):
    if when: raise Refused(why)

def inside(p, o):
    def ring(r):
        n = 0
        for i, a in enumerate(r):
            b = r[(i + 1) % len(r)]
            if (a[1] > p[1]) != (b[1] > p[1]): n += a[0] + F((p[1] - a[1]) * (b[0] - a[0]), b[1] - a[1]) > p[0]
        return n % 2
    return any(sum(map(ring, part)) % 2 for part in o)
MONTHS = 'jan feb mar apr may jun jul aug sep oct nov dec'.split()
FORMS = [r'(?P<y>[0-9]{4})-(?P<m>[0-9]{1,2})-(?P<d>[0-9]{1,2})(?![^ T])', r'(?P<y>[0-9]{4})/(?P<m>[0-9]{1,2})/(?P<d>[0-9]{1,2})(?![^ T])', r'(?P<d>[0-9]{1,2})-(?P<m>[0-9]{1,2}|[A-Za-z]{3})-(?P<y>[0-9]{4}|[0-9]{2})(?![^ ])']
def year(stamp):
    """The year, or None."""
    for form in FORMS:
        if m := re.match(form, (stamp or '').strip(' '), re.S):
            y, mo, d = m['y'], m['m'], int(m['d']); y = int(y) + (2000 if len(y) == 2 else 0)
            if mo.isalpha(): mo = MONTHS.index(mo.lower()) + 1 if mo.lower() in MONTHS else 0
            try: datetime.date(y, int(mo), d)
            except ValueError: return None
            return y if 1900 <= y <= 2200 else None
KINDS = {n: k for k, n in enumerate(('swc landscape level impact', 'agri impact hh, community', 'plantation', 'irrigation site level impact', 'irrigation site level non rwh', 'household livelihood', 'others hh, community'), 1)}
SMALL = {i: i + 32 for i in range(65, 91)} | dict.fromkeys((45, 95, 9, 10, 13), 32)
def kind(text): return KINDS.get(' '.join(w for w in (text or '').translate(SMALL).split(' ') if w), 0)

def works(first, last, unknown, shared, least, lines, l):
    regions = {}
    for n, o in lines: regions[n] = regions.get(n, []) + o
    table = {n: {} for n in sorted(regions)}; undated = other = left = outside = counted = 0
    for p, stamp, text in l:
        of = [] if p is None else [n for n in table if inside(p, regions[n])]; y, k = year(stamp), kind(text)
        if not shared: of = of[:1]
        if y is None: undated += 1
        elif not first <= y <= last: other += 1
        elif k == 0 and unknown == 2: left += 1
        elif not of: outside += 1
        else:
            counted += 1; k = 7 if k == 0 and unknown == 1 else k
            for n in of: table[n][y, k] = table[n].get((y, k), 0) + 1
    out = [len(table)]
    for n, t in table.items(): all_ = sum(t.values()); out += [n, *(t.get((y, k), 0) for y in range(first, last + 1) for k in range(8)), all_, int(all_ < least)]
    return [*out, undated, other, left, outside, counted, sum(p is None for p, _, _ in l)]

def nearest(v): return (v + F(1, 2)).__floor__()
def edges(r): return [(a, r[(i + 1) % len(r)]) for i, a in enumerate(r)]
def turned(r):
    """A, X and Y of a ring, with the sign that makes A not negative."""
    a = x = y = 0
    for (px, py), (qx, qy) in edges(r): t = px * qy - qx * py; a += t; x += (px + qx) * t; y += (py + qy) * t
    return (a, x, y) if a > 0 else (-a, -x, -y) if a < 0 else (0, 0, 0)
@functools.lru_cache(None)
def scales(lat):
    """kx and ky at a latitude in 10^-9 degree, by the formulas of zones section 2 with 60 digits."""
    with decimal.localcontext() as c:
        c.prec = 60; dec = decimal.Decimal; pi = dec('3.14159265358979323846264338327950288419716939937510582097494'); p = pi * dec(lat) / 180 / 10 ** 9
        term = cos = dec(1)
        for k in range(1, 40): term = -term * p * p / ((2 * k - 1) * 2 * k); cos += term
        f = 1 / dec('298.257223563'); e = f * (2 - f); w = 1 - e * (1 - cos * cos); a = pi / 180 * 6378137000; up = lambda v: int((v + dec('0.5')).to_integral_value(decimal.ROUND_FLOOR))
        return up(a * cos / w.sqrt()), up(a * (1 - e) / (w * w.sqrt()))
def odd_area(o):
    """The area of the points that are in, in square units. Between two neighbouring heights of a corner or a crossing nothing begins, ends or crosses."""
    sides = [(k, a, b) if a[1] < b[1] else (k, b, a) for k, p in enumerate(o) for r in p for a, b in edges(r) if a[1] != b[1]]; at = lambda s, y: s[1][0] + F((y - s[1][1]) * (s[2][0] - s[1][0]), s[2][1] - s[1][1])
    ys = {s[i][1] for s in sides for i in (1, 2)}
    for i, s in enumerate(sides):
        for t in sides[:i]:
            low, high = max(s[1][1], t[1][1]), min(s[2][1], t[2][1])
            if low < high and (d := at(s, low) - at(t, low)) * (e := at(s, high) - at(t, high)) < 0: ys.add(low + (high - low) * F(d) / (d - e))
    ys = sorted(ys); area = F(0)
    for low, high in zip(ys, ys[1:]):
        y = F(low + high) / 2; odd = set(); last = None
        for x, k in sorted((at(s, y), s[0]) for s in sides if s[1][1] < y < s[2][1]):
            if odd: area += (x - last) * (high - low)
            odd ^= {k}; last = x
    return area
def distance2(p, a, b, kx, ky):
    """The square of the distance in mm from [p] to its nearest point of the edge."""
    p, a, b = ((F(x * kx, DEGREE), F(y * ky, DEGREE)) for x, y in (p, a, b)); d = b[0] - a[0], b[1] - a[1]; n = d[0] ** 2 + d[1] ** 2
    t = 0 if n == 0 else min(1, max(0, ((p[0] - a[0]) * d[0] + (p[1] - a[1]) * d[1]) / n)); return (a[0] + t * d[0] - p[0]) ** 2 + (a[1] + t * d[1] - p[1]) ** 2
def enters(a, b, west, east, south, north):
    """A point a + t (b - a) with t from 0 to 1 is strictly within the square."""
    above, below = [], []
    for v, w, lo, hi in ((a[0], b[0], west, east), (a[1], b[1], south, north)):
        if v == w:
            if not lo < v < hi: return False
        else: s, t = sorted((F(lo - v, w - v), F(hi - v, w - v))); above.append(s); below.append(t)
    return not above or max(above) < min(below) and max(above) < 1 and 0 < min(below)
def centred(o):
    """The centre in 10^-9 degree and the scales there, or None."""
    a = x = y = 0
    for p in o:
        for i, r in enumerate(p): t = turned(r); s = -1 if i else 1; a += s * t[0]; x += s * t[1]; y += s * t[2]
    if a <= 0: return None
    cx, cy = (nearest(F(v * 10 ** 9, 3 * a * DEGREE)) for v in (x, y)); every = [c for p in o for r in p for c in r]
    if abs(cx) > 180 * 10 ** 9 or abs(cy) > 60 * 10 ** 9 or any(max(c[i] for c in every) - min(c[i] for c in every) > 2 * DEGREE for i in (0, 1)): return None
    return cx, cy, *scales(cy)
def body(grow, small, touched, o, maps, centre):
    cx, cy, kx, ky = centre; area = odd_area(o) * kx * ky / 100 / DEGREE ** 2; margin = grow if area < small else 0; all_ = [e for p in o for r in p for e in edges(r)]; out = []
    for x0, y0, dx, dy, rows in maps:
        l = []
        for r, row in enumerate(rows):
            for c, v in enumerate(row):
                west, north = x0 + c * dx, y0 - r * dy; p = F(2 * west + dx, 2), F(2 * north - dy, 2)
                if inside(p, o) or (any(enters(*e, west, west + dx, north - dy, north) for e in all_) if touched else margin > 0 and any(distance2(p, *e, kx, ky) <= margin ** 2 for e in all_)): l.append(v)
        known = [v for v in l if v is not None]; out += [max(known, default=None), len(l), len(known)]
    return [*out, nearest(area), margin, *centre]
def body_answer(w):
    grow, small, touched = (w.number() for _ in range(3)); o = w.outline(); maps = w.map_(), w.map_(); w.end()
    refuse(ARGUMENT, not (0 <= grow <= 10 ** 6 and 0 <= small <= 10 ** 17 and 0 <= touched <= 1)); lengths = [[len(r) for r in m[4]] for m in maps]
    refuse(SIZE, things(o) > 10 ** 8 or sum(map(sum, lengths)) > 10 ** 9 or any(len(set(l)) > 1 for l in lengths))
    refuse(RANGE, far(o) or any(off((x0, y0)) or not 1 <= dx <= DEGREE or not 1 <= dy <= DEGREE or any(v is not None and abs(v) > 10 ** 15 for r in rows for v in r) for x0, y0, dx, dy, rows in maps))
    centre = centred(o); refuse(CENTRE, centre is None); return [0, *body(grow, small, touched, o, maps, centre)]

# {1 Section 6}
STRIP = DEGREE // 100
@functools.lru_cache(None)
def cell(j):
    """K of overlaps section 3 for the strip from j / 100 degree on, in square centimetres, with 60 digits."""
    with decimal.localcontext() as c:
        c.prec = 60; dec = decimal.Decimal; pi = dec('3.14159265358979323846264338327950288419716939937510582097494'); f = 1 / dec('298.257223563'); e2 = f * (2 - f); e = e2.sqrt()
        def z(k):
            x = k * pi / 18000; t = term = x
            for n in range(1, 40): term = -term * x * x / (2 * n * (2 * n + 1)); t += term
            return (t / (1 - e2 * t * t) + ((1 + e * t) / (1 - e * t)).ln() / (2 * e)) / 2
        return int((10 ** 4 * pi / 180000 * dec(6378137) ** 2 * (1 - e2) * (z(j + 1) - z(j)) + dec('0.5')).to_integral_value(decimal.ROUND_FLOOR))
def shared_area(o, p):
    """The area on the ground, in square centimetres, of the points in both outlines. Between two heights nothing begins, ends or crosses, and no strip ends."""
    sides = [(w, k, *((a, b) if a[1] < b[1] else (b, a))) for w, l in enumerate((o, p)) for k, part in enumerate(l) for r in part for a, b in edges(r) if a[1] != b[1]]; at = lambda s, y: s[2][0] + F((y - s[2][1]) * (s[3][0] - s[2][0]), s[3][1] - s[2][1])
    ys = {s[i][1] for s in sides for i in (2, 3)}
    if not ys: return F(0)
    for i, s in enumerate(sides):
        for t in sides[:i]:
            low, high = max(s[2][1], t[2][1]), min(s[3][1], t[3][1])
            if low < high and (d := at(s, low) - at(t, low)) * (e := at(s, high) - at(t, high)) < 0: ys.add(low + (high - low) * F(d) / (d - e))
    ys = sorted(ys | {j * STRIP for j in range(int(min(ys) // STRIP), int(max(ys) // STRIP) + 1) if min(ys) < j * STRIP}); area = F(0)
    for low, high in zip(ys, ys[1:]):
        y = F(low + high) / 2; odd = set(); last = None
        for x, k in sorted((at(s, y), s[:2]) for s in sides if s[2][1] < y < s[3][1]):
            if len({w for w, _ in odd}) == 2: area += (x - last) * (high - low) * cell(low // STRIP)
            odd ^= {k}; last = x
    return area * 100_000 / DEGREE ** 2
def length_in(o, a, b, kx, ky):
    """The whole edge in thousandths of a mm, rounded, times the part of it that is in the outline."""
    e, n = (b[0] - a[0]) * kx, (b[1] - a[1]) * ky; long = (math.isqrt(4 * (e * e + n * n)) + 10 ** 12) // (2 * 10 ** 12); dx, dy = b[0] - a[0], b[1] - a[1]; cuts = {F(0), F(1)}
    for c, d in (s for p in o for r in p for s in edges(r)):
        u, v = d[0] - c[0], d[1] - c[1]; w = dx * v - dy * u
        if dy: cuts.add(F(c[1] - a[1], dy))
        if w: cuts.add(F((c[0] - a[0]) * v - (c[1] - a[1]) * u, w))
    cuts = sorted(t for t in cuts if 0 <= t <= 1); return long * sum(t - s for s, t in zip(cuts, cuts[1:]) if inside((a[0] + (s + t) / 2 * dx, a[1] + (s + t) / 2 * dy), o))
def clean(text):
    """The cleaned text, or None for a line without a name."""
    t = ' '.join(w for w in (text or '').translate(SMALL).split(' ') if w); return None if t in ('', 'na', 'n/a', 'no data') else t
def rivers(o, lines, lakes, centre):
    first, long = {}, {}
    for i, (name, parts) in enumerate(lines, 1): n = clean(name); first.setdefault(n, i); long[n] = long.get(n, 0) + sum(length_in(o, a, b, *centre[2:]) for p in parts for a, b in zip(p, p[1:]))
    out = [len(first)]
    for n in sorted(first, key=lambda n: (n is None, n or '')): out += [first[n], nearest(F(long[n], 1000))]
    return [*out, *(nearest(shared_area(l, o)) for _, l in lakes), *centre]
def rivers_answer(w):
    o = w.outline(); lines = w.lines(); lakes = w.lakes(); w.end()
    refuse(SIZE, len(lines) > 10 ** 6 or len(lakes) > 10 ** 6 or things(o) + sum(things([p]) - 1 for _, p in lines) + sum(things(l) for _, l in lakes) > 10 ** 8 or any(len(t or '') > 1000 for t, _ in (*lines, *lakes)))
    refuse(RANGE, far([*o, *(p for _, p in lines), *(p for _, l in lakes for p in l)])); centre = centred(o); refuse(CENTRE, centre is None); return [0, *rivers(o, lines, lakes, centre)]

def answer(q):
    w = Words(q); which = w.number()
    if which == 5: return body_answer(w)
    if which == 6: return rivers_answer(w)
    if which != 4: raise NoQuestion
    first, last, unknown, shared, least = (w.number() for _ in range(5)); lines = w.many(w.shed); l = w.many(w.work); w.end()
    refuse(ARGUMENT, not (1900 <= first <= last <= 2200 and last - first < 100 and 0 <= unknown <= 2 and 0 <= shared <= 1 and 0 <= least <= 10 ** 6))
    refuse(SIZE, len(lines) > 10 ** 7 or len(l) > 10 ** 6 or sum(things(o) for _, o in lines) > 10 ** 8 or any(len(t or '') > 1000 for _, a, b in l for t in (a, b)))
    refuse(RANGE, any(not 1 <= n <= 10 ** 9 or far(o) for n, o in lines) or any(p is not None and off(p) for p, _, _ in l)); return [0, *works(first, last, unknown, shared, least, lines, l)]
def shape_chains(q):
    try: return answer(q)
    except NoQuestion: return [NOTHING]
    except Refused as r: return [r.args[0]]
shape_chains_2 = shape_chains  # the name under which native/every_change.py asks for it
