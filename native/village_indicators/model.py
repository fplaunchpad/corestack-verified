"""The rule once more in plain Python with fractions, for random questions in runner_test.py. A test and no proof. It was written by the author of the proof
from the same reading of the rule, so it finds slips and not a wrong reading."""
import math, re
from collections import Counter
from fractions import Fraction
M = -10 ** 12; BAD = 'bad'
KM, HEADS, SHARE, LOW, HIGH, AREA = 10 ** 8, 10 ** 7, 10 ** 4, -10 ** 6, 10 ** 7, 10 ** 13
class No(Exception): pass
class Words:
    def __init__(self, l): self.l, self.i = l, 0
    def take(self, n=None):
        k = 1 if n is None else n
        if k < 0 or self.i + k > len(self.l): raise No
        got = self.l[self.i:self.i + k]; self.i += k; return got[0] if n is None else got
    def count(self, least=0):
        n = self.take()
        if n == BAD or n < least: raise No
        return n
    def end(self):
        if self.i < len(self.l): raise No
R = lambda a, b: math.floor(Fraction(a, b) + Fraction(1, 2))
class Lines(list):
    def of(self, key):
        """The fields of the lines with the key. They are gathered once."""
        if not hasattr(self, 'by'):
            self.by = {}
            for k, f in self: self.by.setdefault(k, []).append(f)
        return self.by.get(key, [])
def layer(w, fields):
    """None, or lines of a key and a tuple of fields; without [fields] the one field is a tuple of numbers, or M."""
    there = w.count()
    if there == 0: return None
    if there != 1: raise No
    lines = Lines()
    for _ in range(w.count()):
        key = w.take()
        if fields: lines.append((key, tuple(w.take(fields)))); continue
        n = w.take()
        if n == BAD or n < 0 and n != M: raise No
        lines.append((key, (M if n == M else tuple(w.take(n)),)))
    return lines
def cell(l, key, j):
    if l is None: return None, 1
    seen = {f[j] for f in l.of(key)}
    if len(seen) != 1: return None, 3 if seen else 2
    v = seen.pop(); return (None, 4) if v == M else (v, 0)
def whole(cells, f):
    for _, why in cells:
        if why: return None, why
    return f(*(v for v, _ in cells)), 0
def gaps(skip, places, f):
    """f of the known ones, and k and n."""
    good = [v for v, why in places if not why]; lost = [why for _, why in places if why]
    if not places: r = None, 5
    elif lost and not (skip and good): r = None, lost[0]
    else: r = f(good)
    return *r, len(good), len(places)
flat = lambda l: [M if v is None else v for f in l for v in f]
def size(*layers): return any(l is not None and (len(l) > 10 ** 7 or any(isinstance(v, tuple) and len(v) > 1000 for _, f in l for v in f)) for l in layers)
def lines_bad(l, *ranges): return l is not None and any(k == BAD or k < 1 or any(v == BAD or v != M and not (r[0] <= v <= r[1]) for v, r in zip(f, ranges)) for k, f in l)

def section_3(w):
    of, over, skip, W = w.take(4); asked = w.take(w.count(1)); lists = layer(w, 0); d, b, g = layer(w, 4), layer(w, 2), layer(w, 1); w.end()
    if any(x not in (0, 1) for x in (of, over, skip)) or W == BAD or any(x == BAD or not 1 <= x <= W for x in asked): return [11]
    if W > 10 ** 5 or size(lists, d, b, g): return [12]
    if lists is not None and any(k == BAD or k < 1 or f[0] != M and BAD in f[0] for k, f in lists): return [13]
    if lines_bad(d, *[(0, KM)] * 4) or lines_bad(b, *[(0, HEADS)] * 2) or lines_bad(g, (0, SHARE)): return [13]
    said = []
    for x in asked:
        l, why = cell(lists, x, 0); vs = list(dict.fromkeys(v for v in l or () if v >= 1))
        for f in (lambda v: whole([cell(d, v, j) for j in (0, 1, 2)], min if of else max), lambda v: cell(d, v, 3), lambda v: whole([cell(b, v, 0), cell(b, v, 1)], lambda l, s: 3 * l + s), lambda v: cell(g, v, 0)):
            if why: said.append((None, why, 0, 0))
            elif over: said.append(gaps(skip, [f(v) for v in vs], lambda known: (max(known), 0)))
            elif vs: v = f(vs[0]); said.append((*v, int(not v[1]), len(vs)))
            else: said.append((None, 5, 0, 0))
    return [0, *flat(said)]
def section_4(w):
    S, W = w.take(2); l = layer(w, 2); w.end()
    if BAD in (S, W) or not 0 <= S <= 1000: return [11]
    if not 1 <= W <= 10 ** 5 or size(l): return [12]
    if lines_bad(l, (0, 1), (1, S)) or any(f[0] == M for _, f in l or ()): return [13]
    full = [(k, f[1]) for k, f in l or () if f[0]]
    if l is None or l and not full: return [0, *[M, 1] * (2 * W + S + 1)]
    of = Counter(k for k, _ in full); n = [of[v] for v in range(1, W + 1)]; here = Counter(s for k, s in full if k <= W)
    return [0, *(x for v in n for x in (int(v > 0), 0, v, 0)), *(x for s in [*range(1, S + 1), M] for x in (here[s], 0))]
def section_5(w):
    skip, weigh, W = w.take(3); h = layer(w, 3); a = layer(w, 1); w.end()
    if skip not in (0, 1) or weigh not in (0, 1) or W == BAD: return [11]
    if not 1 <= W <= 10 ** 5 or size(h) or weigh and size(a): return [12]
    if lines_bad(h, *[(LOW, HIGH)] * 3) or weigh and lines_bad(a, (0, AREA)): return [13]
    places = [whole([cell(h, v, 2), *([cell(a, v, 0)] if weigh else [])], lambda m, area=1: (m, area)) for v in range(1, W + 1)]
    def mean(good): D = sum(area for _, area in good); return (Fraction(sum(m * area for m, area in good), D), 0) if D else (None, 5)
    x, why, k, n = gaps(skip, places, mean); said = [(None if why else R(x, 1), why, k, n)]
    for v in range(1, W + 1):
        lo, hi, m = (cell(h, v, j) for j in (0, 1, 2)); up = whole([hi, lo], lambda hi, lo: hi - lo); said.append((None, 5) if not up[1] and up[0] < 0 else up); said.append(whole([m, (x, why)], lambda m, x: R(m - x, 1)))
    return [0, *flat(said)]
def section_6(w):
    ours = w.take(w.count()); n = w.count(); lines = w.take(2 * n); source = list(zip(lines[::2], lines[1::2])); w.end()
    if len(ours) > 10 ** 7 or n > 10 ** 7: return [12]
    if BAD in ours or BAD in lines: return [13]
    mine = {v for v in ours if v >= 1}; good = {(v, g) for v, g in source if v >= 1 and g >= 1}; one = {p for p in good if p[0] in mine}; theirs = {g for _, g in one}; have = Counter(v for v, _ in one)
    rows = [(1, *p) for p in one] + [(2, v, g) for v, g in good if v not in mine and g in theirs] + [(3, v, M) for v in mine - set(have)]
    return [0, sum(v < 1 for v in ours), sum(n > 1 for n in have.values()), *(x for r in sorted(rows, key=lambda r: (r[2] == M, r[2], r[1])) for x in r)]
def reply(w):
    kind = w.take()
    if kind not in (3, 4, 5, 6): raise No
    return {3: section_3, 4: section_4, 5: section_5, 6: section_6}[kind](w)
def model(line):
    try: return ' '.join(map(str, reply(Words([int(v) if re.fullmatch('-?[0-9]+', v) else BAD for v in re.split('[ \t\r]+', line) if v]))))
    except No: return '2'

def made(r):
    """A random question: few watersheds and villages, so that lines share a key, and few values, so that they are equal; one in five is spoilt."""
    kind = r.choice([3, 4, 5, 6]); W = r.randrange(1, 5)
    def lines(field, keys, top=7):
        if r.random() < .1: return [0]
        out = []
        for _ in range(r.randrange(top)):
            new = [r.randrange(1, keys + 1), *field()]; same = [x for x in out if x[0] == new[0]]
            if same and r.random() < .7: new = r.choice(same)
            out.append(new)
        return [1, len(out), *(v for x in out for v in x)]
    few = lambda low, top, n: [M if r.random() < .15 else r.choice([low, top, *[r.randrange(4)] * 3, r.randrange(low, top + 1)]) for _ in range(n)]
    if kind == 3:
        def list_(): m = r.randrange(6); return [M] if r.random() < .1 else [m, *(r.choice([M, 0, -3, 6]) if r.random() < .2 else r.randrange(1, 6) for _ in range(m))]
        asked = [r.randrange(1, W + 1) for _ in range(r.randrange(1, 4))]
        l = [3, r.randrange(2), r.randrange(2), r.randrange(2), W, len(asked), *asked, *lines(list_, W + 1), *lines(lambda: few(0, KM, 4), 5, 9), *lines(lambda: few(0, HEADS, 2), 5, 9), *lines(lambda: few(0, SHARE, 1), 5, 9)]
    elif kind == 4: s = r.randrange(4); l = [4, s, W, *lines(lambda: [int(r.random() < .6), r.choice([M, *range(1, s + 1)])], W + 2)]
    elif kind == 5:
        def height(): v = few(LOW, HIGH, 3); return v if r.random() < .2 or M in v else sorted(v)[:1] + sorted(v)[:0:-1]
        l = [5, r.randrange(2), r.randrange(2), W, *lines(height, W + 1), *lines(lambda: [0] if r.random() < .3 else few(0, AREA, 1), W + 1)]
    else:
        n, m = r.randrange(6), r.randrange(10); v = lambda: r.choice([M, 0, -2]) if r.random() < .15 else r.randrange(1, 8)
        l = [6, n, *(v() for _ in range(n)), m, *(v() for _ in range(2 * m))]
    if r.random() < .2:
        j = r.randrange(len(l)); how = r.randrange(4); l = l[:j] + l[j + 1:] if how == 0 else l[:j] + [r.choice([-1, 0, 1, 7, M, AREA + 1, 10 ** 5 + 1, 'x', '1.5', '-', '--1'])] + l[j + (how > 1):]
    return l
