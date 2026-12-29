"""The rule once more in Python, to compare with: a test and no proof. Areas are worked out from strips that go from north to south, each cut at the x of
the corners and crossings, where the program has strips from west to east. All numbers are whole or fractions. The functions `grid`, `crops`, `tables`
and so on write a question down as the numbers of its line, and `answer` takes a line and gives the one that the program has to give for it."""
from fractions import Fraction as F
from itertools import groupby
from math import gcd, isqrt
import re, sys
sys.set_int_max_str_digits(0)
E15 = 10 ** 15
def say(l): return ' '.join(map(str, l))
def nearest(v): return (2 * v.numerator + v.denominator) // (2 * v.denominator)

# {1 Writing a question down}
def maybe(v): return [0] if v is None else [1, v]
def many(l, f=lambda v: [v]): return [len(l), *(w for v in l for w in f(v))]
def text(s): return [-1] if s is None else [len(s), *map(ord, s)]
def outline(o): return many(o, lambda p: many(p, lambda r: many(r, lambda c: list(c))))
def table(t): return [*many(t[0], text), *many(t[1], lambda x: [*text(x[0]), *many(x[1], text)])]
TIES = ('low', 'middle', 'late', 'none')
def grid(by, holes, side, least, o): return [2, ('whole', 'parts').index(by), ('keep', 'fill').index(holes), side, least, *outline(o)]
def crops(over, l, cells): return [3, over, *many(l), *many(cells, lambda c: many(c, maybe))]
def tables(join, twice, clash, first, others): return [4, ('inner', 'left').index(join), ('all', 'refuse').index(twice), ('first', 'last').index(clash), *table(first), *many(others, lambda t: [0] if t is None else [1, *table(t)])]
def pixel(a, b, d, e): return [5, a, b, d, e]
def years(gaps, tie, y, rows): return [6, ('vote', 'skip').index(gaps), TIES.index(tie), y, *many(rows, lambda r: many(r, maybe))]
def soil(land, values, classes): return [7, *many(land), *many(values, maybe), *many(classes, maybe)]
def green(end, first, last, drop, dates): return [8, ('without', 'with').index(end), first, last, *many(drop), *many(dates, lambda x: [x[0], *maybe(x[1]), *maybe(x[2])])]
def fires(y, least, l): return [9, y, least, *many(l, lambda x: [x[0], *maybe(x[1]), *maybe(x[2]), *maybe(x[3])])]
def profile(s): return [10, *text(s)]
def dry(c): return [11, *maybe(c)]
def slope(t): return [12, 0] if t is None else [12, 1, *t]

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
    def times(self, f):
        n = self.one()
        if n < 0 or n > len(self.l): raise Bad
        return [f() for _ in range(n)]
    def maybe(self): return self.one() if self.of(False, True) else None
    def text(self): l = self.times(self.one); return l if all(0 <= c <= 1_114_111 and not 55_296 <= c <= 57_343 for c in l) else self.bad()
    def bad(self): raise Bad
    def name(self):
        if self.i < len(self.l) and self.l[self.i] == -1: self.i += 1; return None
        return self.text()
    def outline(self): return self.times(lambda: self.times(lambda: self.times(lambda: (self.one(), self.one()))))
    def table(self): return self.times(self.text), self.times(lambda: (self.name(), self.times(self.name)))
    def end(self):
        if self.i != len(self.l): raise Bad

# {1 Areas}
def edges(r): return list(zip(r, r[1:] + r[:1])) if r else []
def area(o, more=None):
    """The area of the outline, and with `more` of what it shares with it, by even and odd in each part."""
    lands = [o] + ([more] if more is not None else []); s = []
    for k, land in enumerate(lands):
        for p, part in enumerate(land):
            s += [((k, p), *sorted(e)) for r in part for e in edges(r) if e[0][0] != e[1][0]]
    cuts = {x for _, a, b in s for x in (a[0], b[0])}; at = lambda e, x: e[1][1] + F((x - e[1][0]) * (e[2][1] - e[1][1]), e[2][0] - e[1][0])
    for i, e in enumerate(s):
        for f in s[:i]:
            low, high = max(e[1][0], f[1][0]), min(e[2][0], f[2][0])
            if low < high:
                p, q = at(e, low) - at(f, low), at(e, high) - at(f, high)
                if p * q < 0: cuts.add(low + (high - low) * p / (p - q))
    total = F(0); cuts = sorted(cuts)
    for a, b in zip(cuts, cuts[1:]):
        m = F(a + b) / 2; there = sorted((at(e, m), e[0]) for e in s if e[1][0] < m < e[2][0]); odd = set()
        for (y, k), (z, _) in zip(there, there[1:]):
            odd ^= {k}
            if {k[0] for k in odd} == set(range(len(lands))): total += (z - y) * (b - a)
    return total
def frame(o): c = [c for p in o for r in p for c in r]; return (min(x for x, _ in c), min(y for _, y in c), max(x for x, _ in c), max(y for _, y in c)) if c else None
def box(a, b, c, d): return [(a, b), (c, b), (c, d), (a, d)]

# {1 The sections}
def first(*reasons): return next((k for k, r in enumerate(reasons) if r()), None)
def within(low, v, high): return v is None or low <= v <= high
def section2(r):
    by, holes, side, least = r.of('whole', 'parts'), r.of('keep', 'fill'), r.one(), r.one(); o = r.outline(); r.end(); corners = [c for p in o for g in p for c in g]
    def shapes(): l = [p[:1] for p in o] if holes == 'fill' else o; return [[p] for p in l] if by == 'parts' else [l]
    def size(s): f = frame(s); return ((f[2] - f[0]) // side + 1, (f[3] - f[1]) // side + 1) if f else (0, 0)
    why = first(lambda: 1 + sum(1 + sum(1 + len(g) for g in p) for p in o) > 10 ** 8, lambda: not 1 <= side <= E15, lambda: not 1 <= least <= 1000, lambda: any(abs(x) > 180 * E15 or abs(y) > 60 * E15 for x, y in corners), lambda: sum(a * b for a, b in map(size, shapes())) > 10 ** 7)
    if why is not None: return [20 + why]
    out = [0, len(shapes())]
    for s in shapes():
        n, m = size(s); f = frame(s); kept = []
        for i in range(n):
            for j in range(m):
                a = area(s, [[box(f[0] + i * side, f[1] + j * side, f[0] + (i + 1) * side, f[1] + (j + 1) * side)]])
                if 1000 * a >= least * side ** 2: kept.append((i, j, a))
        whole = area(s); out += [len(kept), *(v for i, j, a in kept for v in (i, j, nearest(10 ** 6 * a / side ** 2))), *maybe(nearest(10 ** 6 * (whole - sum(a for *_, a in kept)) / whole) if whole else None)]
    return out
def section3(r):
    over, l, cells = r.one(), r.times(r.one), r.times(lambda: r.times(r.maybe)); r.end(); right = lambda c: within(1, c, 13)
    why = first(lambda: len(cells) > 10 ** 7 or sum(map(len, cells)) > 10 ** 9, lambda: not 0 <= over <= 1000, lambda: not all(map(right, l)), lambda: not all(right(c) for p in cells for c in p))
    if why is not None: return [30 + why]
    out = [0]
    for p in cells: known = [c for c in p if c is not None]; a = sum(c in l for c in known); b = len(known); out += [len(p), b, *maybe(nearest(F(10 ** 6 * a, b)) if b else None), int(b > 0 and F(a, b) > F(over, 1000))]
    return out
def section4(r):
    join, twice, clash = r.of('inner', 'left'), r.of('all', 'refuse'), r.of('first', 'last'); begin = r.table(); others = r.times(lambda: r.table() if r.of(False, True) else None); r.end(); there = [begin] + [t for t in others if t]
    double = [k for k, t in enumerate(others, 1) if t and len(l := [tuple(x[0]) for x in t[1] if x[0] is not None]) > len(set(l))]
    def index(t):
        d = {}
        for key, v in t[1]:
            if key is not None: d.setdefault(tuple(key), []).append(v)
        return d
    finds = [t and (t[0], index(t)) for t in others]; found = lambda t, key: t[1].get(tuple(key), []) if key is not None else []
    def too_many():
        n = [1] * len(begin[1])
        for t in finds:
            if t:
                n = [k * (len(found(t, x[0])) or join == 'left') for k, x in zip(n, begin[1])]
                if sum(n) > 10 ** 7: return True
        return False
    why = first(lambda: len(others) > 100 or any(len(t[0]) > 1000 or len(t[1]) > 10 ** 6 for t in there), lambda: any(len({tuple(n) for n in t[0]}) < len(t[0]) for t in there), lambda: any(len(x[1]) != len(t[0]) for t in there for x in t[1]), lambda: twice == 'refuse' and double, too_many)
    if why is not None: return [43, double[0]] if why == 3 else [40 + why]
    lines = [(key, [(begin[0], v)]) for key, v in begin[1]]
    for t in finds:
        if t: lines = [n for key, h in lines for n in ([(key, h + [(t[0], v)]) for v in found(t, key)] or ([(key, h)] if join == 'left' else []))]
    names = list(dict.fromkeys(tuple(n) for t in there for n in t[0])); write = lambda n: [-1] if n is None else [len(n), *n]; out = [0, *many(names, write), len(lines)]
    for key, h in lines:
        held = {n: [] for n in names}
        for columns, v in h:
            for n, w in zip(columns, v):
                if w is not None: held[tuple(n)].append(tuple(w))
        out += [*write(key), *(w for n in names for w in write(None if not held[n] else held[n][-1 if clash == 'last' else 0])), *many([n for n in names if len(set(held[n])) > 1], write)]
    return out + many([k for k, t in enumerate(others, 1) if t is None])
def section5(r):
    a, b, d, e = r.one(), r.one(), r.one(), r.one(); r.end()
    if any(abs(v) > E15 for v in (a, b, d, e)): return [50]
    return [51] if a * e == b * d else [0, nearest(F(abs(a * e - b * d), 10 ** 14))]
def section6(r):
    gaps, tie, y = r.of('vote', 'skip'), r.of(*TIES), r.one(); rows = r.times(lambda: r.times(r.maybe)); r.end()
    if any(len(p) != max(y, 0) for p in rows): raise Bad
    if not 1 <= y <= 100: return [60]
    if not all(within(1, c, 13) for p in rows for c in p): return [61]
    out = [0]
    for p in rows:
        ballots = [14 if c is None else c for c in p if c is not None or gaps == 'vote']; n = max(map(ballots.count, ballots), default=0); lead = sorted({c for c in ballots if ballots.count(c) == n}); voted = [(k, c) for k, c in enumerate(p, 1) if (c or 14) in lead and (c or gaps == 'vote')]
        if len(lead) < 2 or tie == 'low': c = lead[0] if lead else None
        elif tie == 'none': c = None
        else: c = (min(voted, key=lambda v: (abs(2 * v[0] - y - 1), v[0])) if tie == 'middle' else voted[-1])[1]
        out += [*maybe(None if c == 14 else c), n, sum(c is not None for c in p), int(len(lead) > 1)]
    return out
def section7(r):
    land, l, m = r.times(r.one), r.times(r.maybe), r.times(r.maybe); r.end()
    why = first(lambda: max(len(l), len(m)) > 10 ** 9, lambda: len(l) != len(m), lambda: not all(1 <= c <= 13 for c in land), lambda: not all(within(1, c, 13) for c in m), lambda: not all(within(-10 ** 12, v, 10 ** 12) for v in l))
    if why is not None: return [70 + why]
    case = [(1 if v is not None else 2) if c in land else (4 if c is None else 3) if v is not None else 5 for v, c in zip(l, m)]
    return [0, *(w for v, k in zip(l, case) for w in maybe(v if k == 1 else None)), *(case.count(k) for k in range(1, 6))]
def section8(r):
    end, a, b, drop = r.of('without', 'with'), r.one(), r.one(), r.times(r.one); l = r.times(lambda: (r.one(), r.maybe(), r.maybe())); r.end(); M = 10 ** 6
    why = first(lambda: len(l) > 10 ** 5 or len(drop) > 1000, lambda: not (within(-M, a, M) and within(-M, b, M) and a <= b), lambda: not all(within(-M, x[0], M) for x in l), lambda: not all(within(-10_000, x[1], 10_000) for x in l), lambda: not all(within(0, w, 100) for w in [x[2] for x in l] + drop))
    if why is not None: return [80 + why]
    good = [v if v is not None and (not drop or w is not None and w not in drop) else None for _, v, w in l]; here = [v for v, x in zip(good, l) if x[0] in range(a, b + (end == 'with'))]; known = [v for v in here if v is not None]
    return [0, *(w for v in good for w in maybe(v)), *maybe(nearest(F(sum(known), len(known))) if known else None), len(known), len(here)]
def section9(r):
    y, least = r.one(), r.one(); l = r.times(lambda: (r.one(), r.maybe(), r.maybe(), r.maybe())); r.end()
    why = first(lambda: len(l) > 10 ** 6, lambda: not 1 <= y <= 60, lambda: not 0 <= least <= 10 ** 6, lambda: not all(1 <= x[0] <= 10 ** 6 for x in l), lambda: not all(within(0, x[1], 6 * 10 ** 8) and within(0, x[2], 10 ** 7) and within(0, x[3], 21_960) for x in l))
    if why is not None: return [90 + why]
    part = lambda k: sum(x[0] for x in l if x[k] is not None); total = lambda k: sum(x[0] * x[k] for x in l if x[k] is not None); s = total(3)
    return [0, *maybe(nearest(F(100 * total(1), y * part(1))) if part(1) else None), *maybe(max((x[2] for x in l if x[2] is not None), default=None)), *maybe((0 if s < 1000 * least else nearest(F(s, 1000 * y))) if part(3) else None), sum(x[0] for x in l), part(3)]
NUMBER = r'(-?[0-9]+(?:\.[0-9]{1,6})?)'
def value(s): v = F(s) * 10 ** 6; return int(v)
def piece(s):
    """The reason for a piece, 0 for none, and its interval; None is no limit."""
    far = lambda *l: any(abs(v) > E15 for v in l); s = s.strip(' ')
    if m := re.fullmatch(f'([<>]) *{NUMBER}', s): v = value(m[2]); return (2, None) if far(v) else (0, (None, v) if m[1] == '<' else (v, None))
    if m := re.fullmatch(f'{NUMBER} *- *{NUMBER}', s): a, b = value(m[1]), value(m[2]); return (2, None) if far(a, b) else (0, (a, b)) if a < b else (4, None)
    if m := re.fullmatch(NUMBER, s): return (2 if far(value(s)) else 3, None)
    return 1, None
def section10(r):
    s = ''.join(map(chr, r.text())); r.end()
    if len(s) > 10_000: return [100]
    l = [piece(p) for p in s.split(',')]; bad = next(((100 + w, k) for k, (w, _) in enumerate(l, 1) if w), None)
    if bad: return list(bad)
    wanted = lambda x: int(any((a is None or a <= x) and (b is None or x < b) for _, (a, b) in l)); limits = sorted({v for _, i in l for v in i if v is not None})
    runs = [(k, next(g)[1]) for k, g in groupby([(wanted(v), v) for v in [limits[0] - 1, *limits]], lambda t: t[0])]
    return [0, *many([v for _, v in runs[1:]]), *(k for k, _ in runs)]
def section11(r): c = r.maybe(); r.end(); return [0, 0] if c is None else [110] if not 0 <= c <= 10_000 else [0, 1, nearest(F(7500 * c, 17_500 - c))]
def section12(r):
    if not r.of(False, True): r.end(); return [0, 0]
    a, b = r.one(), r.one(); r.end()
    if b <= 0: raise Bad
    if a < 0 or a > 242_000_000 * b or b // gcd(a, b) > 16 * 10 ** 24: return [120]
    return [0, 1, (isqrt(4 * 10 ** 12 * a // b) + 1) // 2]
SECTIONS = {2: section2, 3: section3, 4: section4, 5: section5, 6: section6, 7: section7, 8: section8, 9: section9, 10: section10, 11: section11, 12: section12}
def answer(line):
    words = [w for w in line.replace('\t', ' ').replace('\r', ' ').split(' ') if w]
    if not all(w.removeprefix('-').isdigit() and w.isascii() for w in words): return '1'
    l = list(map(int, words))
    if not l or l[0] not in SECTIONS: return '2'
    try: return say(SECTIONS[l[0]](Reader(l[1:])))
    except Bad: return '2'

# {1 Making one up}
def made(r, big=False):
    s = r.randint(2, 12); klass = lambda: r.choice((None, 6, 7, 8, 8, 9, 10, 11, 12, 13, 1, r.randint(1, 13)))
    if s == 2:
        n = r.choice((3, 6, 10, 17)); u = r.choice((1, 1, 7, 10 ** 12)); at = lambda: (r.randint(0, n) * u - 5 * u, r.randint(0, n) * u)
        def loop():
            if r.random() < .4: (a, b), (c, d) = at(), at(); l = box(min(a, c), min(b, d), max(a, c), max(b, d)); return l if r.random() < .5 else l[::-1]
            return [at() for _ in range(r.choice((0, 1, 2, 3, 3, 4, 5, 6)))]
        q = grid(r.choice(('whole', 'parts')), r.choice(('keep', 'fill')), r.choice((3, 5, 10)) * u, r.choice((1, 300, 300, 500, 1000, r.randint(1, 1000))), [[loop() for _ in range(r.choice((0, 1, 1, 1, 2, 3)))] for _ in range(r.choice((0, 1, 1, 2, 3)))])
    elif s == 3: q = crops(r.choice((0, 400, 500, 1000, r.randint(0, 1000))), [r.randint(6, 13) for _ in range(r.randint(0, 5))], [[klass() for _ in range(r.randint(0, 7))] for _ in range(r.randint(0, 5))])
    elif s == 4:
        word = lambda: r.choice((None, '', 'a', 'A', 'b', 'ab', 'é', '\U0001F600', '1', '1')); key = lambda: r.choice((None, 'k', 'K', 'l', 'm', ''))
        def one(first=False):
            c = r.sample(('a', 'b', 'c', '', 'é', 'A'), r.randint(0, 4)); keys = [key() for _ in range(r.randint(0, 5))]; keys = keys if first or r.random() < .4 else list(dict.fromkeys(keys)); c = c + c[:1] if r.random() < .04 else c
            return c, [(k, [word() for _ in c][:len(c) - (r.random() < .02)]) for k in keys]
        q = tables(r.choice(('inner', 'left')), r.choice(('refuse', 'all')), r.choice(('last', 'first')), one(True), [None if r.random() < .15 else one() for _ in range(r.randint(0, 4))])
    elif s == 5: v = lambda: r.choice((0, 1, -1, 30 * 10 ** 9, r.randint(-10 ** 8, 10 ** 8), r.randint(-E15, E15), E15)); q = pixel(v(), v(), v(), v())
    elif s == 6: y = r.choice((1, 2, 3, 3, 4, 5, 6, 7)); some = r.sample(range(1, 14), 3) + [None]; q = years(r.choice(('skip', 'vote')), r.choice(TIES), y, [[r.choice(some) for _ in range(y)] for _ in range(r.randint(0, 5))])
    elif s == 7: n = r.randint(0, 8); q = soil(r.sample(range(1, 14), r.randint(0, 6)), [r.choice((None, 0, -5, r.randint(-10 ** 12, 10 ** 12))) for _ in range(n)], [klass() for _ in range(n)])
    elif s == 8: a = r.randint(-9, 9); q = green(r.choice(('with', 'without')), a, a + r.randint(0, 9), [r.choice((0, 20, 50, 100)) for _ in range(r.randint(0, 2))], [(r.randint(-10, 20), r.choice((None, 0, -1, r.randint(-10_000, 10_000))), r.choice((None, 0, 20, 50, 80, 100))) for _ in range(r.randint(0, 9))])
    elif s == 9: v = lambda t: r.choice((None, 0, 1, r.randint(0, 9), r.randint(0, t))); q = fires(r.choice((1, 2, 21, 60)), r.choice((0, 1000, 500, r.randint(0, 10 ** 6))), [(r.choice((1, 500_000, 600_000, 10 ** 6, r.randint(1, 10 ** 6))), v(6 * 10 ** 8), v(10 ** 7), v(21_960)) for _ in range(r.randint(0, 5))])
    elif s == 10:
        b = lambda: ' ' * r.choice((0, 0, 0, 1, 2)); n = lambda: r.choice(('', '', '-')) + str(r.randint(0, 12)) + r.choice(('', '', '.5', '.0', '.000001', '.123456')); up = lambda: str(r.randint(0, 5)) + b() + '-' + b() + str(r.randint(5, 9) + 1)
        p = lambda: b() + r.choice((lambda: '<' + b() + n(), lambda: '>' + b() + n(), up, up, up, lambda: n() + b() + '-' + b() + n(), lambda: ''.join(r.choice('5-.<> 0') for _ in range(r.randint(0, 5))) if r.random() < .3 else up()))() + b(); q = profile(','.join(p() for _ in range(r.randint(1, 5))))
    elif s == 11: q = dry(r.choice((None, r.randint(0, 10_000))))
    else: b = r.choice((1, 3, 100, 4 * 10 ** 12, r.randint(1, 10 ** 25))); q = slope(r.choice((None, (r.randint(0, 5 * b), b), (r.randint(0, 9), b), (r.randint(0, 242_000_001) * b, b))))
    if r.random() < .12:  # one number is another, or one more or less, or the last is not there
        i = r.randrange(len(q)); q[i] = r.choice((q[i] + 1, q[i] - 1, -1, 0, 1, 2, 14, 10 ** 17 + 1, 181 * E15, -10 ** 20, 10 ** 9)); q = q[:-1] if r.random() < .1 else q
    return q
