"""Section 5 of rule_3.md, the engine of the patterns, in plain Python with fractions: a second program, by the author of the proof. A cell is (value, reason), the
value None when it is missing. [pattern_engine] takes the words of a line, numbers or None for the mark, and gives those of the answer."""
from fractions import Fraction
CRIT, A14, OPS = 384_145_882, 10 ** 14, {1: lambda a, b: a == b, 2: lambda a, b: a != b, 3: lambda a, b: a > b, 4: lambda a, b: a < b, 5: lambda a, b: a >= b, 6: lambda a, b: a <= b}
class Refused(Exception): pass
NO = lambda why: (None, why)
def text(l): return ' '.join('M' if v is None else str(v) for v in l)

# {1 A line}
def line(columns, names, lists, values, figures, patterns, W=None, unknown=0, unrated=0, crit=CRIT):
    """A column is the rows of the watersheds, a name a text or a reason, a list (watershed, entries or None), an amount (village, value or None), a figure (kind, gaps, extra, columns) and a pattern
    (counted, conditions). A cell is a value, or (None, reason). A layer that is None is absent."""
    W = len(columns[0]) if W is None else W; o = [5, 315, W, unknown, unrated, crit, len(columns), len(names), len(values), len(figures), len(patterns)]
    for rows in columns: o += [len(rows[0]) if rows else 1, *(w for r in rows for c in r for w in (c if isinstance(c, tuple) else (c, 0)))]
    for n in names: o += [w for s in n for w in ((0, s) if isinstance(s, int) else (1, len(s), *map(ord, s)))]
    o += [0] if lists is None else [1, len(lists), *(w for k, l in lists for w in ((k, None) if l is None else (k, len(l), *l)))]
    for v in values: o += [0] if v is None else [1, len(v), *(w for p in v for w in p)]
    for *f, c in figures: o += [*f, len(c), *c]
    for c, l in patterns: o += [c, len(l), *(w for x in l for w in x)]
    return o

# {1 Reading}
class Words:
    def __init__(self, l): self.l, self.at = l, 0
    def take(self, n=1):
        if self.at + n > len(self.l): raise Refused(2)
        self.at += n; return self.l[self.at - n:self.at]
    def one(self): return self.take()[0]
    def count(self):
        n = self.one()
        if n is None or n < 0: raise Refused(2)
        return n
    def flag(self):
        n = self.count()
        if n > 1: raise Refused(2)
        return n
def read(l):
    r = Words(l); W, *args = r.take(4); C, N, V, F, P = [r.count() for _ in range(5)]; columns = []
    for _ in range(C): y = r.count(); columns.append((y, [[tuple(r.take(2)) for _ in range(y)] for _ in range(W)]))
    names = [[r.take(r.count()) if r.flag() else r.one() for _ in range(W)] for _ in range(N if W else 0)]
    def bag():
        if r.one() is None: return None
        r.at -= 1; return r.take(r.count())
    lists = [(r.one(), bag()) for _ in range(r.count())] if r.flag() else None
    values = [[tuple(r.take(2)) for _ in range(r.count())] if r.flag() else None for _ in range(V)]
    figures = [(*r.take(3), r.take(r.count())) for _ in range(F)]; patterns = [(r.one(), [r.take(4) for _ in range(r.count())]) for _ in range(P)]
    if r.at != len(l): raise Refused(2)
    return W, args, N, columns, names, lists, values, figures, patterns
within = lambda low, v, high: v is not None and low <= v <= high
def refuse(q):
    W, (unknown, unrated, crit), N, columns, names, lists, values, figures, patterns = q; years = [y for y, _ in columns]
    def figure(kind, gaps, extra, c):
        if not (within(1, kind, 8) and within(0, gaps, 1)): return False
        low, high = {5: (-10 ** 16, 10 ** 16), 7: (0, 1)}.get(kind, (0, 0)); least, most = {3: (2, 2), 4: (1, 20), 5: (1, 20)}.get(kind, (1, 1))
        if not within(low, extra, high) or not least <= len(c) <= most or not all(within(1, i, {7: N, 8: len(values)}.get(kind, len(years))) for i in c): return False
        return (kind == 3 or len(set(c)) == len(c)) and (kind not in (3, 5) or len({years[i - 1] for i in c}) == 1) and (kind != 6 or years[c[0] - 1] <= 1)
    condition = lambda f, op, up, down: within(1, f, len(figures)) and within(1, op, 6) and within(-10 ** 300, up, 10 ** 300) and within(1, down, 10 ** 300)
    if not (within(0, unknown, 1) and within(0, unrated, 1) and within(0, crit, 10 ** 9) and all(figure(*f) for f in figures) and all(within(0, c, 1) and all(condition(*x) for x in l) for c, l in patterns)): raise Refused(11)
    if len(figures) > 1000 or len(patterns) > 100 or not all(1 <= len(l) <= 20 for _, l in patterns) or not all(1 <= y <= 1000 for y in years): raise Refused(12)
    if any(isinstance(s, list) and len(s) > 1000 for n in names for s in n) or any(l is not None and len(l) > 10_000 for _, l in lists or []): raise Refused(12)
    second = {f[3][1] for f in figures if f[0] == 3}
    cell = lambda low, v, why: within(0, why, 5) and (why > 0 if v is None else why == 0 and low <= v <= A14)
    if not all(cell(0 if i in second else -A14, *c) for i, (_, rows) in enumerate(columns, 1) for r in rows for c in r): raise Refused(13)
    if not all(all(within(0, c, 1_114_111) for c in s) if isinstance(s, list) else within(1, s, 5) for n in names for s in n): raise Refused(13)
    if not all(k is not None and k >= 1 for k, _ in lists or []) or not all(k is not None and k >= 1 and (v is None or -A14 <= v <= A14) for l in values for k, v in l or []): raise Refused(13)

# {1 Figures}
def lack(l, gaps):
    """Why a figure over these cells is missing, or 0."""
    first = next((why for _, why in l if why), 0); return 0 if gaps and any(not why for _, why in l) else first
known = lambda l: [v for v, why in l if not why]
def total(l, gaps): why = lack(l, gaps); return NO(why) if why else (Fraction(sum(known(l))), 0)
def mean(l, gaps): why = lack(l, gaps); return NO(why) if why else (Fraction(sum(known(l)), len(known(l))), 0)
def part(a, b, gaps):
    pairs = [(x, y) if not (v or w) else None for (x, v), (y, w) in zip(a, b)]; why = lack([(p, v or w) for p, (_, v), (_, w) in zip(pairs, a, b)], gaps); used = [Fraction(*p) for p in pairs if p and p[1] > 0]
    return NO(why) if why else (sum(used) / len(used), 0) if used else NO(5)
def trend(l, gaps, crit):
    why = lack(l, gaps); v = known(l); n = len(v)
    if why or n < 5: return NO(why or 5)
    s = sum((b > a) - (b < a) for i, a in enumerate(v) for b in v[i + 1:]); spread = n * (n - 1) * (2 * n + 5) - sum(t * (t - 1) * (2 * t + 5) for t in map(v.count, set(v)))
    return 0 if s == 0 or 18 * (abs(s) - 1) ** 2 * 10 ** 8 <= crit * spread else 1 if s > 0 else -1, 0
def years(rows, limit, gaps): return total([((s >= limit) * 1, 0) if not why else NO(why) for s, why in (total(y, 0) for y in zip(*rows))], gaps)
def there(c): return NO(c[1]) if c[1] in (1, 5) else (int(c[1] != 2), 0)
TABLES = ({'hard rock': 0, 'alluvium': 1, 'alluvial': 1}, {'safe': 0, 'semi critical': 1, 'critical': 2, 'over exploited': 3, 'not assessed': 4, 'not accessed': 4})
def name(s, table, unrated):
    if not isinstance(s, list): return NO(s)
    t = ''.join(' ' if c in (45, 95, 9, 10, 13) else chr(c + 32 if 65 <= c <= 90 else c) for c in s); t = ' '.join(p for p in t.split(' ') if p); code = TABLES[table].get(t)
    return NO(4) if t in ('', 'no data') or (code == 4 and unrated) else NO(5) if code is None else (code, 0)
class Layer:
    def __init__(self, rows): self.none, self.of = rows is None, {}; [self.of.setdefault(k, []).append(v) for k, v in rows or []]
    def at(self, k): l = self.of.get(k, []); return NO(1) if self.none else NO(2) if not l else NO(3) if any(v != l[0] for v in l) else NO(4) if l[0] is None else (l[0], 0)

# {1 Patterns}
def state(cells, op, limit, unknown):
    """1, 0 or missing, of a condition on one of these cells. Without a cell it fails."""
    if any(not why and OPS[op](v, limit) for v, why in cells): return 1, 0
    why = next((why for _, why in cells if why), 0); return (0, 0) if unknown or not why else NO(why)
def pattern_engine(l):
    try:
        if l[:2] != [5, 315] or len(l) < 3 or l[2] == 'x': raise Refused(2)
        if not within(0, l[2], 100_000): raise Refused(11)
        if 'x' in l: raise Refused(2)
        q = read(l[2:]); refuse(q)
    except Refused as r: return [r.args[0]]
    W, (unknown, unrated, crit), _, columns, names, lists, values, figures, patterns = q; lists = Layer(lists); values = [Layer(v) for v in values]; out = [0]; seen = [[0, 0] for _ in patterns]
    for w in range(W):
        rows = [r[w] for _, r in columns]; found = []
        for kind, gaps, extra, c in figures:
            own = [rows[i - 1] for i in c] if kind < 7 else None
            if kind == 8:
                e, why = lists.at(w + 1); found.append([NO(why)] if why else [values[c[0] - 1].at(v) for v in dict.fromkeys(e) if v is not None and v >= 1])
            else: found.append([mean(own[0], gaps) if kind == 1 else trend(own[0], gaps, crit) if kind == 2 else part(*own, gaps) if kind == 3 else total(sum(own, []), gaps) if kind == 4 else years(own, extra, gaps) if kind == 5 else there(own[0][0]) if kind == 6 else name(names[c[0] - 1][w], extra, unrated)])
        holds = opens = 0
        for p, (counted, conditions) in enumerate(patterns):
            s = [state(found[f - 1], op, Fraction(up, down), unknown) for f, op, up, down in conditions]; v = (0, 0) if (0, 0) in s else next((c for c in s if c[1]), (1, 0))
            out += [*v, s.count((1, 0))]; seen[p][0] += v == (1, 0); seen[p][1] += v[1] > 0; holds += counted and v == (1, 0); opens += counted and v[1] > 0
        out += [holds, opens]
    return out + [w for a, b in seen for w in (a, b, int(a > 0))]
