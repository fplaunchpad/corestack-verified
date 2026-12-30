"""Sections 4 and 7 of the rule once more, in Python, written from its words and not from the Vox files. It is a second program to test against and no proof.
shape_chains(q) takes the numbers of a line, None for M, and gives the numbers of its answer."""
import datetime, re
from fractions import Fraction as F
NOTHING, ARGUMENT, SIZE, RANGE = 2, 11, 12, 13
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

def answer(q):
    w = Words(q); which = w.number()
    if which != 4: raise NoQuestion
    first, last, unknown, shared, least = (w.number() for _ in range(5)); lines = w.many(w.shed); l = w.many(w.work); w.end()
    refuse(ARGUMENT, not (1900 <= first <= last <= 2200 and last - first < 100 and 0 <= unknown <= 2 and 0 <= shared <= 1 and 0 <= least <= 10 ** 6))
    refuse(SIZE, len(lines) > 10 ** 7 or len(l) > 10 ** 6 or sum(things(o) for _, o in lines) > 10 ** 8 or any(len(t or '') > 1000 for _, a, b in l for t in (a, b)))
    refuse(RANGE, any(not 1 <= n <= 10 ** 9 or far(o) for n, o in lines) or any(p is not None and off(p) for p, _, _ in l)); return [0, *works(first, last, unknown, shared, least, lines, l)]
def shape_chains(q):
    try: return answer(q)
    except NoQuestion: return [NOTHING]
    except Refused as r: return [r.args[0]]
