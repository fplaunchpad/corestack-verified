"""The rule once more in plain Python with fractions, for random questions in runner_test.py. A test and no proof. It was written by the author of the proof
from the same reading of the rule, so it finds slips and not a wrong reading."""
import math, re
from fractions import Fraction
M = -10 ** 12; AREA = 10 ** 14; SOIL = 10 ** 9; BAD = 'bad'
PERCENT = [5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95]
NAMES = {1: ['hard rock', 'alluvium alluvial'], 2: ['safe', 'semi_critical', 'critical', 'over_exploited', 'not_assessed not_accessed'], 3: ['excessively_drained somewhat_excessively_drained', 'well_drained moderately_well_drained', 'poorly_drained very_poorly_drained', 'imperfectly_drained'],
 4: ['sand loamy_sand sandy_loam', 'silt silt_loam loam', 'sandy_clay_loam silty_clay_loam clay_loam', 'clay_(heavy) silty_clay clay sandy_clay']}
NAMES[1][0] = 'hard_rock'
CODES = {t: {n.replace('_', ' '): c for c, l in enumerate(ls) for n in l.split()} for t, ls in NAMES.items()}
FORMS = ['Broad Sloppy and Hilly', 'Mostly Plains', 'Mostly Hills and Valleys', 'Broad Plains and Slopes']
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
R = lambda x: math.floor(x + Fraction(1, 2))
def layer(w, fields):
    there = w.count()
    if there == 0: return None
    if there != 1: raise No
    lines = []
    for _ in range(w.count()):
        key = w.take()
        if fields: lines.append((key, w.take(fields)))
        else:
            n = w.take()
            if n == M: lines.append((key, [M]))
            elif n == BAD or n < 0: raise No
            else: lines.append((key, [tuple(w.take(n))]))
    return lines
def cell(lines, key, j):
    if lines is None: return None, 1
    seen = {v[j] for k, v in lines if k == key}
    if not seen: return None, 2
    if len(seen) > 1: return None, 3
    v = seen.pop(); return (None, 4) if v == M else (v, 0)
def first(*cells): return next((r for _, r in cells if r), 0)
def fig(why, v): return [M, why] if why else [v(), 0]
def gaps(skip, cells):
    ok = [v for v, r in cells if not r]
    return 5 if not cells else 0 if skip and ok else first(*cells), ok
def figures(kind, a, b, w, ys, one, two):
    c = lambda j: cell(one, w, j); d = lambda j: cell(two, w, j)
    if kind == 2: return fig(c(0)[1], lambda: c(0)[0])
    if kind == 3:
        f = [c(0), c(1)]; g = [d(0), d(1), d(2)]; h = g if a else [d(3)]; add = lambda l: sum(v for v, _ in l)
        return fig(first(*f, *g), lambda: add(f + g)) + fig(first(*f, *h), lambda: int(add(f) > b and add(h) > b))
    if kind == 4: return [n for x in (c(0), d(0), d(1)) for n in fig(x[1], lambda: x[0])] + fig(d(0)[1], lambda: R(Fraction(a * d(0)[0], 100)))
    if kind == 6:
        A = c(0); years = [c(j + 1) for j in range(ys)]; why, ok = gaps(a, years)
        return fig(A[1] or (5 if A[0] == 0 else why), lambda: R(Fraction(10000 * sum(ok), len(ok) * A[0]))) + [len(ok), len(years)] + fig(first(A, d(0)) or (0 if A[0] else 5), lambda: R(Fraction(10000 * d(0)[0], A[0])))
    if kind == 7:
        l, why = c(0); f = d(0); return fig(why or (4 if M in l else 0), lambda: len(set(l) - {w})) + ([0, 0] if a and f[1] == 4 else fig(f[1], lambda: f[0]))
    if kind == 8:
        v = [c(j) for j in range(11)]; C = d(0); x = [n for n, _ in v]; miss = first(*v); fall = not miss and x != sorted(x); why = miss or (5 if fall else 0)
        if not why:
            j = sum(n < b or (n == b and not a) for n in x); low, high = ([0] + PERCENT)[j], (PERCENT + [100])[j]
            p = Fraction(0) if j == 0 else Fraction(100) if j == 11 else low + Fraction((high - low) * (b - x[j - 1]), x[j] - x[j - 1])
        return fig(why, lambda: R(100 * p)) + fig(why, lambda: low) + fig(why, lambda: high) + fig(miss or C[1] or why, lambda: R(p * C[0] / 100))
    if kind == 9:
        years = [c(j) for j in range(3)]; why, ok = gaps(a, years); X = sum(ok)
        return fig(why, lambda: R(Fraction(X, len(ok)))) + [len(ok), 3] + [n for x in (d(0), d(1)) for n in fig(why or x[1] or (0 if X else 5), lambda: R(Fraction(10000 * len(ok) * x[0], X)))]
    if kind == 10: l, why = c(0); return fig(why or (4 if M in l else 0), lambda: sum(l))
    if kind == 11:
        found = {y: cell(one, w, j + 1)[0] for j, y in enumerate(ys) if cell(one, w, j + 1)[1] == 0 and (y <= b if a else y == b)}
        if found: return [found[max(found)], 0, max(found)]
        s, why = c(0); return fig(why, lambda: 10000 * s) + [M if why else 0]
    l, why = c(0); return [n for f in [*(lambda v, k=k: v == k for k in range(4)), lambda v: v not in (0, 1, 2, 3)] for n in fig(why or (0 if l else 5), lambda: sum(map(f, l)))]
def high(kind, second, j):
    if kind in (2, 12) or (kind == 7 and not second): return None
    return SOIL if kind == 7 or (kind == 8 and not second) else 10 ** 10 if kind == 10 or (kind == 11 and j == 0) else AREA
def section(kind, w):
    a, b, W = w.take(3); q = w.count(1); n = w.count()
    if (kind in (2, 10, 12) and a != 0) or (kind not in (3, 8, 11) and b != 0) or (kind not in (6, 11) and n): raise No
    asked = w.take(q); ys = w.take(n) if kind == 11 else []
    one = layer(w, {2: 1, 3: 2, 4: 1, 6: n + 1, 8: 11, 9: 3, 11: n + 1}.get(kind)); two = layer(w, {3: 4, 4: 2, 9: 2}.get(kind, 1)) if kind in (3, 4, 6, 7, 8, 9) else None
    if w.i < len(w.l): raise No
    whole = lambda v, low, top: v != BAD and low <= v <= top
    if kind not in (2, 10, 12) and not whole(a, 0, 100 if kind == 4 else 1): return [11]
    if kind in (3, 8, 11) and not whole(b, *{3: (0, AREA), 8: (0, SOIL), 11: (2000, 2100)}[kind]): return [11]
    if W == BAD or not all(whole(k, 1, W) for k in asked): return [11]
    known = [y for y in ys if y != BAD]
    if W > 10 ** 5 or n > 100 or len(set(known)) < len(known) or any(isinstance(v, tuple) and len(v) > (60 if kind == 12 else 1000) for _, l in one or [] for v in l): return [12]
    if not all(whole(y, 2000, 2100) for y in ys): return [13]
    for second, lines in ((False, one), (True, two)):
        for key, l in lines or []:
            if key == BAD or key < 1: return [13]
            for j, v in enumerate(l):
                top = high(kind, second, j)
                for x in v if isinstance(v, tuple) else [v]:
                    if x == BAD or (x != M and top is not None and not 0 <= x <= top): return [13]
    return [0] + [v for k in asked for v in figures(kind, a, b, k, ys if kind == 11 else n, one, two)]
def reply(w):
    kind = w.take()
    if kind == 5:
        t = w.take(); text = w.take(w.count())
        if w.i < len(w.l): raise No
        if t not in (1, 2, 3, 4): return [11]
        if BAD in text: return [13]
        s = ' '.join(''.join(' ' if c in (45, 95, 9, 10, 13) else chr(c).lower() if 65 <= c <= 90 else chr(c) if 0 <= c < 0x110000 else '\0' for c in text).strip(' ').split(' ')); s = re.sub(' +', ' ', s)
        return [0, M, 4] if s in ('', 'no data') else [0, CODES[t][s], 0] if s in CODES[t] else [0, M, 6]
    if kind == 51:
        c = w.take()
        if w.i < len(w.l): raise No
        return [13] if c == BAD else [0, 0, len(FORMS[c]), *map(ord, FORMS[c])] if 0 <= c < 4 else [0, 4 if c == M else 6, M]
    if kind == 21:
        marks = w.take(w.count()); n = w.count(); pairs = w.take(2 * n)
        if w.i < len(w.l) or any(p not in (0, 1) for p in pairs[::2]): raise No
        return [11] if M in marks or BAD in marks else [13] if BAD in pairs else [0] + [M if not p or x in marks else x for p, x in zip(pairs[::2], pairs[1::2])]
    if kind == 22:
        there, mark = w.take(2); xs = w.take(w.count())
        if w.i < len(w.l) or there not in (0, 1) or (there == 0 and mark != 0): raise No
        return [11] if there and mark in (M, BAD) else [13] if BAD in xs else [14] if there and mark in xs else [0] + [n for x in xs for n in ((1, x) if x != M else (1, mark) if there else (0, 0))]
    if kind == BAD or kind not in (2, 3, 4, 6, 7, 8, 9, 10, 11, 12): raise No
    return section(kind, w)
def model(line):
    try: return ' '.join(map(str, reply(Words([int(v) if re.fullmatch('-?[0-9]+', v) else BAD for v in re.split('[ \t\r]+', line) if v]))))
    except No: return '2'

def made(r):
    """A random question: few watersheds, so that lines share a key, and few values, so that they are equal; one in five is spoilt."""
    kind = r.choice([2, 3, 4, 5, 51, 6, 7, 8, 9, 10, 11, 12, 21, 22]); value = lambda top=AREA: r.choice([M, 0, 1, 2, r.randrange(10), r.randrange(10 ** 10), top, 5 * 10 ** 7])
    def few(top, n): v = [value(top) for _ in range(n)]; return v if r.random() < .3 else [r.randrange(4) if x == M else min(x, top) for x in v]
    if kind == 5:
        t = r.randrange(1, 5); s = r.choice([*CODES[t], *CODES[r.randrange(1, 5)], 'no data', '']); s = ''.join(r.choice(['-', '_', '  ', ' ', '\n', '\t']) if c == ' ' else c.upper() if r.random() < .3 else c for c in s)
        if r.random() < .2 and s: j = r.randrange(len(s)); s = s[:j] + r.choice(['', 'q', ' ', '\u00a0']) + s[j + 1:]
        l = [5, t, len(s), *map(ord, s)]
    elif kind == 51: l = [51, r.choice([0, 1, 2, 3, 4, -1, M])]
    elif kind == 21: marks = [r.randrange(-3, 3) for _ in range(r.randrange(3))]; n = r.randrange(6); l = [21, len(marks), *marks, n, *(v for _ in range(n) for v in (r.randrange(2), r.choice([M, *range(-3, 4)])))]
    elif kind == 22: n = r.randrange(6); xs = [r.choice([M, *range(-3, 4)]) for _ in range(n)]; t = r.randrange(2); l = [22, t, r.randrange(-9, 4) if t else 0, n, *xs]
    else:
        W = r.randrange(1, 5); n = r.randrange(5) if kind in (6, 11) else 0; asked = [r.randrange(1, W + 1) for _ in range(r.randrange(1, 4))]; ys = r.sample(range(2000, 2008), n) if kind == 11 else []
        a = 0 if kind in (2, 10, 12) else r.randrange(101) if kind == 4 else r.randrange(2); b = {3: r.choice([0, 1, 2, 10 ** 9]), 8: r.randrange(12), 11: r.randrange(2000, 2009)}.get(kind, 0)
        def lines(second):
            if r.random() < .1: return [0]
            out = []
            for _ in range(r.randrange(7)):
                f = {(2, 0): 1, (3, 0): 2, (4, 0): 1, (6, 0): n + 1, (8, 0): 11, (9, 0): 3, (11, 0): n + 1, (3, 1): 4, (4, 1): 2, (9, 1): 2}.get((kind, second), 1); key = r.randrange(1, 6)
                if (kind, second) in ((7, 0), (10, 0), (12, 0)): m = r.randrange(5); new = [key, M] if r.random() < .1 else [key, m, *(r.randrange(5) if r.random() < .95 else M for _ in range(m))]
                elif (kind, second) == (8, 0): v = [r.randrange(12) for _ in range(11)]; v = v if r.random() < .1 else sorted(v); v = v if r.random() < .8 else [M if r.random() < .1 else x for x in v]; new = [key, *v]
                elif (kind, second) == (11, 0): new = [key, *few(10 ** 10, 1), *few(AREA, n)]
                else: new = [key, *few(SOIL if kind == 7 else AREA, f)]
                same = [x for x in out if x[0] == key]
                if same and r.random() < .7: new = list(r.choice(same)); new = new if r.random() < .5 or len(new) < 2 or (kind, second) in ((7, 0), (10, 0), (12, 0)) else [*new[:-1], new[-1] if new[-1] == M else max(0, new[-1] - 1)]
                out.append(new)
            return [1, len(out), *(v for x in out for v in x)]
        l = [kind, a, b, W, len(asked), n, *asked, *ys, *lines(0), *(lines(1) if kind in (3, 4, 6, 7, 8, 9) else [])]
    if r.random() < .2:
        j = r.randrange(len(l)); how = r.randrange(4); l = l[:j] + l[j + 1:] if how == 0 else l[:j] + [r.choice([-1, 0, 1, 7, M, AREA + 1, 10 ** 5 + 1, 'x', '1.5', '-', '--1'])] + l[j + (how > 1):]
    return l
