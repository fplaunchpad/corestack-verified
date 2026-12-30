"""Section 3 of rule_10.md in Python, with fractions, written from its words and not from the Vox files. It is a second program to test against and no proof.
crop(q) takes the numbers of a line, None for M, and gives the numbers of the answer."""
import math, statistics
from fractions import Fraction as F
NOTHING, DATES, SIZE, SENSOR, TIME, QUALITY, VALUE, SCALE, CLASS, MARK, REACH, LEAST = 2, 11, *range(13, 23)
G = 10 ** 9; DAY = 86_400_000; T12, T13, T16 = 10 ** 12, 10 ** 13, 10 ** 16
class NoQuestion(Exception): pass
class Words:
    def __init__(self, q): self.q, self.i = q, 0
    def value(self):
        if self.i == len(self.q): raise NoQuestion
        self.i += 1; return self.q[self.i - 1]
    def number(self):
        v = self.value()
        if v is None: raise NoQuestion
        return v
    def flag(self):
        v = self.number()
        if v not in (0, 1): raise NoQuestion
        return v == 1
    def many(self, what):
        n = self.number()
        if not 0 <= n <= len(self.q): raise NoQuestion
        return [what() for _ in range(n)]
def off(low, v, high): return v is not None and not low <= v <= high
def nearest(v): return math.floor(v + F(1, 2))

def read(words):
    w = Words(words); n, f = w.number, w.flag; q = {}
    for name, what in (('A', n), ('B', n), ('S', n), ('L', n), ('cut', f), ('before', n), ('after', n), ('worst', f), ('fit', n), ('pairs', n), ('below', f), ('zero', f), ('a', n), ('b', n), ('mark', n), ('reach', n), ('none', f), ('least', n), ('c', n), ('d', n)): q[name] = what()
    line = lambda: (f(), n(), n(), n()); stored = lambda: (w.value(), n())
    q['sensors'] = w.many(lambda: (w.many(n), w.many(line), w.many(line), (n(), n(), n()) if f() else None))
    q['images'] = w.many(lambda: (n(), n(), w.many(w.value), stored(), stored())); q['modis'] = w.many(lambda: (n(), w.value(), w.value()))
    q['centres'] = w.many(lambda: (n(), w.many(stored))); q['leave'] = w.many(n)
    if w.i != len(words): raise NoQuestion
    return q
def odd_sensor(s):
    masks, p, q, r = s
    return any(off(0, m, 65_535) for m in masks) or any(off(1, m, G) or off(-T12, c, T12) or off(1, d, G) for _, m, c, d in p + q) or r is not None and (off(-T12, r[0], T12) or off(-T12, r[1], T12) or r[0] > r[1] or off(1, r[2], G))
def odd_stored(s): return off(-T16, s[0], T16) or off(0, s[1], 149)
def faults(q):
    """All that is wrong, by its number, in the order of the rule."""
    if any(off(0, q[k], 84_005) for k in 'AB') or q['B'] < q['A'] or any(off(1, q[k], 366) for k in 'SL') or off(0, q['before'], 366) or off(0, q['after'], 366): yield DATES; return
    n = len(range(q['A'], q['B'] + 1, q['S'])); images, modis, sensors = q['images'], q['modis'], q['sensors']
    if n > 400 or len(modis) > 10_000 or len(q['centres']) > 1000 or len(q['leave']) > 256: yield SIZE
    if off(1, len(sensors), 8) or len(images) > 10_000 or any(len(m) > 4 or len(p) > 3 or len(r) > 3 for m, p, r, _ in sensors): yield SIZE
    if any(map(odd_sensor, sensors)) or any(off(1, i[1], len(sensors)) for i in images): yield SENSOR
    if any(off(0, i[0], T13) for i in images): yield TIME
    if any(off(0, v, 65_535) for i in images for v in i[2]): yield QUALITY
    if any(odd_stored(i[3]) or odd_stored(i[4]) for i in images): yield VALUE
    if any(off(0, t, T13) for t, _, _ in modis): yield TIME
    if any(off(-G, v, G) for _, v, _ in modis) or any(odd_stored(s) for _, l in q['centres'] for s in l): yield VALUE
    if any(off(0, g, 3) for _, _, g in modis) or off(0, q['fit'], 3): yield QUALITY
    if any(off(0, k, 255) for k, _ in q['centres']) or any(off(0, k, 255) for k in q['leave']): yield CLASS
    if off(0, q['mark'], 10): yield MARK
    if off(0, q['reach'], 400): yield REACH
    if off(2, q['pairs'], 400) or off(1, q['least'], n): yield LEAST
    if any(off(1, q[k], G) for k in 'abcd'): yield SCALE
def band(stored, lines, limits):
    n, e = stored
    if n is None: return None
    y = F(n, 2 ** e)
    for back, m, c, d in lines: y = (d * y - c) / m if back else (m * y + c) / d
    return None if limits and not F(limits[0], limits[2]) <= y <= F(limits[1], limits[2]) else y
def index(q, image):
    """The value of an image, or None."""
    _, k, qualities, p, r = image; masks, for_p, for_q, limits = q['sensors'][k - 1]
    if any(v is None or v & m for v, m in zip(qualities, masks)): return None
    x, y = band(p, for_p, limits), band(r, for_q, limits)
    if x is None or y is None or not q['below'] and min(x, y) < 0: return None
    return (x - y) / (x + y) if x + y else F(0) if q['zero'] else None
def line_through(pairs, least):
    """The slope and the offset by least squares, or None."""
    n = len(pairs)
    if n < least: return None
    mx, my = sum(x for x, _ in pairs) / F(n), sum(y for _, y in pairs) / F(n); wide = sum((x - mx) ** 2 for x, _ in pairs)
    if wide == 0: return None
    slope = sum((x - mx) * (y - my) for x, y in pairs) / wide; return slope, my - slope * mx
def series(q):
    """For each date its day, the value, the way and the mark."""
    seen = [(i[0], index(q, i)) for i in q['images']]; dates = []; middle = lambda l: statistics.median(map(F, l)) if l else None
    for d in range(q['A'], q['B'] + 1, q['S']):
        stop = min(d + q['L'], q['B']) if q['cut'] else d + q['L']; near = [m for m in q['modis'] if (d - q['before']) * DAY <= m[0] < (d + q['after']) * DAY]; grades = [g for _, _, g in near if g is not None]
        dates.append((d, middle([v for t, v in seen if v is not None and d * DAY <= t < stop * DAY]), middle([v for _, v, _ in near if v is not None]), 3 if not grades else max(grades) if q['worst'] else middle(grades)))
    line = line_through([(x, y) for _, y, x, g in dates if x is not None and y is not None and g <= q['fit']], q['pairs'])
    return [(d, y, 0, 10) if y is not None else (d, None, 2, None) if x is None else (d, None, 3, None) if line is None else (d, line[0] * x + line[1], 1, {0: 8, 1: 5, 2: 2, 3: 2}.get(g, 2 if g > 2 else 10)) for d, y, x, g in dates]
def full(q, dates):
    """For each date the value of the filled series and its way."""
    known = [(d, v) for d, v, _, m in dates if m is not None and m >= q['mark']]; there = dict(known)
    for d, *_ in dates:
        if d in there: yield there[d], 0; continue
        back = max((k for k in known if d - q['reach'] <= k[0] < d), default=None, key=lambda k: k[0]); on = min((k for k in known if d < k[0] <= d + q['reach']), default=None, key=lambda k: k[0])
        if back and on: yield back[1] + (on[1] - back[1]) * (d - back[0]) / (on[0] - back[0]), 1
        elif not back and not on: yield None, 4
        elif q['none']: yield None, 5
        else: yield (back[1], 2) if back else (on[1], 3)
def crop(words):
    try:
        q = read(words); why = next(faults(q), None); sensors = q['sensors']
        if any(1 <= i[1] <= len(sensors) and len(i[2]) != len(sensors[i[1] - 1][0]) for i in q['images']): raise NoQuestion
        if why != DATES and any(len(l) != len(range(q['A'], q['B'] + 1, q['S'])) for _, l in q['centres']): raise NoQuestion
    except NoQuestion: return [NOTHING]
    if why: return [why]
    dates = series(q); filled = list(full(q, dates)); used = [i for i, (v, _) in enumerate(filled) if v is not None]; far = []
    for place, (kind, l) in enumerate(q['centres'], 1):
        if kind not in q['leave'] and all(l[i][0] is not None for i in used): far.append((sum((filled[i][0] - F(l[i][0], 2 ** l[i][1])) ** 2 for i in used), place, kind))
    given = lambda d: nearest(d * F(q['c'], q['d']))
    if len(used) < q['least']: head = [None, 1, *[None] * 4]
    elif not far: head = [None, 2, *[None] * 4]
    else: d, place, kind = min(far); e, _, other = min((x for x in far if x[2] != kind), default=(None, None, None)); head = [kind, 0, place, given(d), other, None if e is None else given(e)]
    out = [0, *head, len(used)]
    for (_, _, way, mark), (v, how) in zip(dates, filled): out += [None if v is None else nearest(v * F(q['a'], q['b'])), way, mark, how]
    return out
