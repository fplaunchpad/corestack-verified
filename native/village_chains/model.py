"""Sections 5 to 8 of rule_1.md in plain Python: a second program, by the author of the proof. A cell is (value, reason), the value None when it is missing. A
text is a string or None. A list of villages is a list of numbers or None. [reply] takes the words of a line."""
M = -10 ** 12; NO = lambda why: (None, why); E9, D23, A14 = 10 ** 9, 20_015_114_000, 10 ** 14

# {1 Lines}
def cells(l): return [w for v, why in l for w in (M if v is None else v, why)]
def bag(l): return [M] if l is None else [len(l), *l]
def name(s): return bag(None if s is None else [ord(c) for c in s])
def table(rows, one): return [0] if rows is None else [1, len(rows), *(w for r in rows for w in one(r))]
def works(gaps, absent, water, limits, villages, F=None):
    """A village is (name, index, organic, numbers)."""
    return [5, 324, gaps, absent, *water, *limits, len(villages[0][3]) if F is None else F, *table(villages, lambda v: cells([v[1], v[2], *v[3]]) + name(v[0]))]
def services(far, near, le, lh, villages): return [6, 322, far, near, le, lh, *table(villages, lambda v: bag(cells(v)))]
def settlements(gaps, records): return [7, 326, gaps, 0, 0, 0, *table(records, lambda r: name(r[0]) + name(r[1])), *table(records, lambda r: cells([r[2]]))]
def villages(by, op, limit, gaps, unknown, absent, W, F, asked, lists, data):
    """A line of the lists is (watershed, list), and one of the data (key, F values), a value None when it is missing."""
    return [8, 319, by, op, limit, gaps, unknown, absent, W, F, *table(asked, lambda v: [v]), *table(lists, lambda r: [r[0], *bag(r[1])]), *table(data, lambda r: [r[0], *cells([(v, 4 if v is None else 0) for v in r[1]])])]
def text(l): return ' '.join(map(str, l))

# {1 Steps}
def total(l, gaps):
    k = [v for v, why in l if not why]; lost = next((why for _, why in l if why), 0)
    return NO(lost or 5) if not l or (lost and not (gaps and k)) else (sum(k), 0)
def fill(l, absent): return [(0, 0) if absent and why == 2 else (v, why) for v, why in l]
def tidy(s):
    if s is None: return ''
    s = ''.join(' ' if c in '-_\t\n\r' else chr(ord(c) + 32) if 'A' <= c <= 'Z' else c for c in s)
    return ' '.join(p for p in s.split(' ') if p)
def level(v, low, high, out): return 3 if v < low else 2 if v < high or (v == high and out) else 1
SCORE = {1: 100, 2: 66, 3: 33}
def scored(c): return [*c, None if c[1] else SCORE[c[0]]]
def flat(*l): return [w for v in l for w in (v if isinstance(v, (tuple, list)) else [v])]
def village(gaps, absent, water, limits, s, index, organic, numbers):
    t = tidy(s); named = {'high': 1, 'medium': 2, 'low': 3}
    c = (named[t], 0) if t in named else NO(6) if t not in ('', 'no data') else NO(index[1]) if index[1] else (level(index[0], *water), 0)
    numbers = fill(numbers, absent); works = total(numbers, gaps); d = NO(works[1]) if works[1] else (level(works[0], *limits), 0)
    mean = NO(organic[1] or d[1]) if organic[1] or d[1] else ((organic[0] + 10_000 * SCORE[d[0]] + 1) // 2, 0)
    return flat(mean, scored(c), scored(d), works, sum(not why for _, why in numbers))
GROUPS = ((1, 2, 3), (4, 5, 6), (7, 8), (9, 10, 11), (12, 13, 14, 15), (16, 17, 18, 19), (20, 21), (22,), (23,), (18,)); FAR = (0, 2, 4)
def served(far, near, le, lh, l):
    ds, ks = [], []
    for i, g in enumerate(GROUPS):
        c = [l[k - 1] for k in g]; known = [v for v, why in c if not why]; lost = next((why for _, why in c if why), 0); skip = far if i in FAR else near; ks.append(len(known))
        ds.append(NO(lost) if lost and not (skip and known) else ((max if i in FAR else min)(known), 0))
    e, h = ds[:2]; c = NO(e[1] or h[1]) if e[1] or h[1] else (3 if e[0] > le and h[0] > lh else 1 if e[0] < le and h[0] < lh else 2, 0)
    return flat(*ds, scored(c), *ks)
def grouped(gaps, records):
    key = lambda s: (1, '') if tidy(s) in ('', 'na', 'n/a', 'no data') else (0, tidy(s)); groups = {}
    for i, (s, kind, c) in enumerate(records, 1): groups.setdefault((key(s), key(kind)), []).append((i, c))
    return flat(*([l[0][0], len(l), *total([c for _, c in l], gaps), sum(not c[1] for _, c in l)] for _, l in sorted(groups.items())))
OPS = {1: lambda x, y: x == y, 2: lambda x, y: x != y, 3: lambda x, y: x > y, 4: lambda x, y: x < y, 5: lambda x, y: x >= y, 6: lambda x, y: x <= y}
class Layer:
    def __init__(self, rows): self.none = rows is None; self.of = {}; [self.of.setdefault(k, []).append(v) for k, v in rows or []]
    def at(self, k, j=None):
        """The list of a key, or number [j] of it, and why it is missing."""
        l = self.of.get(k, []) if j is None else [r[j] for r in self.of.get(k, [])]
        return NO(1) if self.none else NO(2) if not l else NO(3) if any(v != l[0] for v in l) else NO(4) if l[0] is None else (l[0], 0)
def marked(by, op, limit, gaps, unknown, absent, W, F, asked, lists, data):
    lists, data = Layer(lists), Layer(data); marks = []; at = {}; test = lambda c: NO(c[1]) if c[1] else (int(OPS[op](c[0], limit)), 0)
    for w in range(1, W + 1):
        l, why = lists.at(w)
        for x in set(l or []): at.setdefault(x, []).append(w)
        if by: marks.append(test(total(fill([data.at(w, j) for j in range(F)], absent), gaps))); continue
        t = [test(data.at(v, 0)) for v in l or [] if v >= 1]; lost = next((r for _, r in t if r), 0)
        marks.append(NO(why) if why else (1, 0) if (1, 0) in t else NO(lost) if lost and not unknown else (0, 0))
    def one(x):
        c = [marks[w - 1] for w in at.get(x, [])]; k = [v for v, why in c if not why]; lost = next((why for _, why in c if why), 0)
        return NO(5) if not c else NO(lost) if lost and not (gaps and k) else (max(k), 0), len(k), len(c)
    given = [one(x) for x in asked]
    return flat(*marks, *(sum(f[0] == v for f, _, _ in given) for v in (1, 0, None)), sum(lists.at(w)[1] > 0 for w in range(1, W + 1)), *(w for f, k, n in given for w in (f, k, n)))

# {1 From the words of a line}
class No(Exception): pass
class Words:
    def __init__(self, l, i): self.l, self.i = l, i
    def take(self, n):
        if n < 0 or len(self.l) < self.i + n: raise No
        self.i += n; return self.l[self.i - n:self.i]
    def count(self):
        n, = self.take(1)
        if n is None or n < 0: raise No
        return n
    def bag(self):
        if self.i < len(self.l) and self.l[self.i] == M: self.i += 1; return None
        return self.take(self.count())
    def table(self, one):
        there, = self.take(1)
        if there not in (0, 1): raise No
        return [one() for _ in range(self.count())] if there else None
def pairs(l):
    if len(l) % 2: raise No
    return list(zip(l[::2], l[1::2]))
def is_name(l): return l is None or all(c is not None and 0 <= c <= 0x10FFFF and not 0xD800 <= c < 0xE000 for c in l)
def right(c, high): return None not in c and (0 <= c[0] <= high if c[1] == 0 else 1 <= c[1] <= 5 and c[0] == M)
def cell(c): return NO(c[1]) if c[1] else c
def word(s): return None if s is None else ''.join(map(chr, s))
def within(v, low, high): return v is not None and low <= v <= high
def need(b):
    if not b: raise No
def first(argument, size, range_, body): return [11] if not argument else [12] if not size else [13] if not range_ else [0, *(M if v is None else v for v in body())]
def reply(l):
    """[l] are the words, None for one that is no whole number."""
    try:
        need(len(l) > 1); s = tuple(l[:2]); one = lambda v: v in (0, 1)
        if s == (5, 324):
            need(len(l) > 11); gaps, absent, *lim, F = l[2:11]; r = Words(l, 11); need(F is not None); rows = r.table(lambda: (r.take(4 + 2 * F), r.bag())) if F >= 0 else None
            need(rows is not None and r.i == len(l) and all(is_name(n) for _, n in rows)); rows = [(n, pairs(c)) for c, n in rows]
            return first(one(gaps) and one(absent) and all(within(lim[i], 0, E9) and within(lim[i + 1], 0, E9) and lim[i] <= lim[i + 1] and one(lim[i + 2]) for i in (0, 3)), 1 <= len(rows) <= 100_000 and 1 <= F <= 1000 and all(n is None or len(n) <= 1000 for n, _ in rows),
                         all(right(c, 10 ** 6) for _, cs in rows for c in cs), lambda: flat(*(village(gaps, absent, lim[:3], lim[3:], word(n), *map(cell, cs[:2]), list(map(cell, cs[2:]))) for n, cs in rows)))
        if s == (6, 322):
            need(len(l) > 6); far, near, le, lh = l[2:6]; r = Words(l, 6); rows = r.table(r.bag); need(rows is not None and r.i == len(l) and None not in rows); rows = [pairs(b) for b in rows]
            return first(one(far) and one(near) and within(le, 0, D23) and within(lh, 0, D23), 1 <= len(rows) <= 100_000 and all(len(b) == 23 for b in rows), all(right(c, D23) for b in rows for c in b), lambda: flat(*(served(far, near, le, lh, list(map(cell, b))) for b in rows)))
        if s == (7, 326):
            need(len(l) > 6 and l[3:6] == [0, 0, 0]); r = Words(l, 6); rows = r.table(lambda: (r.bag(), r.bag())); cs = r.table(lambda: tuple(r.take(2)))
            need(rows is not None and cs is not None and r.i == len(l) and len(rows) == len(cs) and all(is_name(n) for p in rows for n in p))
            return first(one(l[2]), len(rows) <= 10 ** 6 and all(n is None or len(n) <= 1000 for p in rows for n in p), all(right(c, 10 ** 7) for c in cs), lambda: grouped(l[2], [(word(a), word(b), cell(c)) for (a, b), c in zip(rows, cs)]))
        if s == (8, 319):
            need(len(l) > 10); by, op, limit, gaps, unknown, absent, W, F = l[2:10]; need(F is not None and F >= 0 and (by != 0 or F == 1)); r = Words(l, 10)
            asked = r.table(lambda: r.take(1)[0]); lists = r.table(lambda: (r.take(1)[0], r.bag())); data = r.table(lambda: (r.take(1)[0], pairs(r.take(2 * F)))); need(asked is not None and r.i == len(l))
            low, high = (0, 10 ** 6) if by else (-A14, A14); known = [v for v in asked if v is not None]
            return first(one(by) and within(op, 1, 6) and within(limit, -A14, A14) and one(gaps) and one(unknown) and one(absent) and within(W, 1, 100_000), (by == 0 or 1 <= F <= 1000) and len(set(known)) == len(known),
                         all(within(v, 1, E9) for v in asked) and all(within(k, 1, k) for k, _ in [*(lists or []), *(data or [])] if k is not None) and None not in [k for k, _ in [*(lists or []), *(data or [])]] and all(None not in (b or []) for _, b in lists or [])
                         and all(None not in c and (low <= c[0] <= high if c[1] == 0 else c == (M, 4)) for _, cs in data or [] for c in cs),
                         lambda: marked(by, op, limit, gaps, unknown, absent, W, F, asked, lists, None if data is None else [(k, [None if why else v for v, why in cs]) for k, cs in data]))
        raise No
    except No: return [2]
def words(line):
    def one(w):
        d = w[1:] if w[:1] == '-' else w
        return int(w) if d and all('0' <= c <= '9' for c in d) else None
    return [one(w) for w in line.replace('\t', ' ').replace('\r', ' ').split(' ') if w]
