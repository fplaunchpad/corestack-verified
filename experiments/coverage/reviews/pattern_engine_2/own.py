#!/usr/bin/env python3
"""The rule of the patterns once more, from its words alone, and a comparison.   own.py PROGRAM FOLDER SEED HOW_MANY"""
import random, subprocess, sys, collections
from fractions import Fraction as Q
M = None
BIG, AMOUNT = 10**300, 10**14
class Bad(Exception): pass
def no(code): raise Bad(code)
SIGNS = {1: lambda a, b: a == b, 2: lambda a, b: a != b, 3: lambda a, b: a > b, 4: lambda a, b: a < b, 5: lambda a, b: a >= b, 6: lambda a, b: a <= b}
TABLES = [{'hard rock': 0, 'alluvium': 1, 'alluvial': 1},
          {'safe': 0, 'semi critical': 1, 'critical': 2, 'over exploited': 3, 'not assessed': 4, 'not accessed': 4}]
def word(w):
    if w == 'M': return M
    d = w[1:] if w[:1] == '-' else w
    if d and all(c in '0123456789' for c in d): return int(w)
    no(2)
def within(x, a, b): return x is not M and a <= x <= b

class Reader:
    def __init__(self, ws): self.ws, self.i = ws, 0
    def any(self):
        if self.i >= len(self.ws): no(2)
        self.i += 1; return self.ws[self.i - 1]
    def count(self):
        n = self.any()
        if n is M or n < 0 or n > len(self.ws): no(2 if n is M or n < 0 else 2)
        return n
    def many(self):
        n = self.any()
        if n is M or n < 0: no(2)
        return n
    def flag(self):
        n = self.any()
        if n not in (0, 1) or n is M: no(2)
        return n

def read(line):
    raw = line.split()
    head = []
    for w in raw[:3]:
        head.append(word(w))
    if head[:2] != [5, 315] or len(head) < 3: no(2)
    if not within(head[2], 0, 100000): no(11)
    r = Reader([word(w) for w in raw]); r.i = 2
    q = {'W': r.any(), 'unknown': r.any(), 'unrated': r.any(), 'crit': r.any()}
    W = q['W']; C, N, V, F, P = [r.many() for _ in range(5)]; q['n'] = N
    q['C'] = []
    for _ in range(C if C < len(r.ws) else no(2)):
        # a length larger than the line cannot be read, unless there is no watershed
        n = r.any()
        if n is M or n < 0: no(2)
        if W and n * 2 * W > len(r.ws): no(2)
        q['C'].append((n, [[(r.any(), r.any()) for _ in range(n)] for _ in range(W)]))
    q['N'] = []
    for _ in range(N if W else 0):   # without a watershed these columns have no words, and their number is free
        col = []
        for _ in range(W):
            if r.flag() == 0: col.append((M, r.any()))
            else: col.append(([r.any() for _ in range(r.count())], 0))
        q['N'].append(col)
    if r.flag() == 0: q['L'] = None
    else:
        q['L'] = []
        for _ in range(r.count()):
            key, n = r.any(), r.any()
            if n is M: q['L'].append((key, M))
            else:
                if n < 0: no(2)
                if n > len(r.ws): no(2)
                q['L'].append((key, [r.any() for _ in range(n)]))
    q['V'] = [None if r.flag() == 0 else [(r.any(), r.any()) for _ in range(r.count())] for _ in range(V if V < len(r.ws) else no(2))]
    q['F'] = []
    for _ in range(F if F < len(r.ws) else no(2)):
        k, g, e = r.any(), r.any(), r.any(); q['F'].append((k, g, e, [r.any() for _ in range(r.count())]))
    q['P'] = []
    for _ in range(P if P < len(r.ws) else no(2)):
        c = r.any(); q['P'].append((c, [(r.any(), r.any(), r.any(), r.any()) for _ in range(r.count())]))
    if r.i != len(r.ws): no(2)
    return q

def refuse(q):
    C, N, V = q['C'], q['N'], q['V']
    bad = not within(q['unknown'], 0, 1) or not within(q['unrated'], 0, 1) or not within(q['crit'], 0, 10**9)
    seconds = set()
    for k, g, e, cols in q['F']:
        if not within(k, 1, 8) or not within(g, 0, 1): no(11)
        if k == 5: bad |= not within(e, -10**16, 10**16)
        elif k == 7: bad |= not within(e, 0, 1)
        else: bad |= e != 0
        pool = q['n'] if k == 7 else len(V) if k == 8 else len(C)
        lo, hi = {3: (2, 2), 4: (1, 20), 5: (1, 20)}.get(k, (1, 1))
        if not lo <= len(cols) <= hi or not all(within(c, 1, pool) for c in cols): no(11)
        if k != 3 and len(set(cols)) != len(cols): no(11)
        if k in (3, 5) and len({C[c - 1][0] for c in cols}) > 1: no(11)
        if k == 6 and C[cols[0] - 1][0] > 1: no(11)
        if k == 3: seconds.add(cols[1] - 1)
    for c, conds in q['P']:
        bad |= not within(c, 0, 1)
        for f, op, a, b in conds:
            bad |= not within(f, 1, len(q['F'])) or not within(op, 1, 6) or not within(a, -BIG, BIG) or not within(b, 1, BIG)
    if bad: no(11)
    if len(q['F']) > 1000 or len(q['P']) > 100 or any(not 1 <= len(c) <= 20 for _, c in q['P']) or any(not 1 <= n <= 1000 for n, _ in C) \
       or any(l is not M and len(l) > 10000 for _, l in q['L'] or []) or any(t is not M and len(t) > 1000 for col in N for t, _ in col): no(12)
    for i, (n, rows) in enumerate(C):
        for row in rows:
            for v, why in row:
                if not within(why, 0, 5) or (v is M) != (why != 0): no(13)
                if v is not M and (abs(v) > AMOUNT or (i in seconds and v < 0)): no(13)
    for col in N:
        for t, why in col:
            if t is M and not within(why, 1, 5): no(13)
            if t is not M and not all(within(s, 0, 1114111) for s in t): no(13)
    if any(key is M or key < 1 for key, _ in q['L'] or []): no(13)
    for layer in V:
        for key, v in layer or []:
            if key is M or key < 1 or (v is not M and abs(v) > AMOUNT): no(13)

def lookup(layer):
    if layer is None: return lambda k: (M, 1)
    d = {}
    for k, v in layer: d.setdefault(k, []).append(v)
    def get(k):
        vs = d.get(k)
        if vs is None: return (M, 2)
        if any(v != vs[0] for v in vs): return (M, 3)
        return (M, 4) if vs[0] is M else (vs[0], 0)
    return get

def total(cells, skip):
    lacks = [w for v, w in cells if v is M]; known = [v for v, w in cells if v is not M]
    if lacks and not skip: return (M, lacks[0])
    if not known: return (M, lacks[0] if lacks else 5)
    return (sum(known), 0)
def mean(cells, skip):
    v, w = total(cells, skip)
    return (v, w) if v is M else (Q(v, sum(c[0] is not M for c in cells)), 0)
def trend(cells, skip, crit):
    v, w = total(cells, skip)
    if v is M: return (M, w)
    x = [c[0] for c in cells if c[0] is not M]; k = len(x)
    if k < 5: return (M, 5)
    s = 0
    for j in range(k):
        for i in range(j): s += (x[j] > x[i]) - (x[j] < x[i])
    var = k * (k - 1) * (2 * k + 5) - sum(t * (t - 1) * (2 * t + 5) for t in collections.Counter(x).values())
    if s == 0 or 18 * (abs(s) - 1) ** 2 * 10**8 <= crit * var: return (0, 0)
    return (1 if s > 0 else -1, 0)
def ratios(a, b, skip):
    pairs = [((x[0], y[0]), 0) if x[0] is not M and y[0] is not M else (M, x[1] or y[1]) for x, y in zip(a, b)]
    lacks = [w for v, w in pairs if v is M]; used = [v for v, w in pairs if v is not M]
    if lacks and (not skip or not used): return (M, lacks[0])
    got = [Q(x, y) for x, y in used if y > 0]
    return (sum(got) / len(got), 0) if got else (M, 5)
def years(rows, limit, skip):
    tests = []
    for ys in zip(*rows):
        v, w = total(ys, False); tests.append((v, w) if v is M else (int(v >= limit), 0))
    return total(tests, skip)
def name(cell, table, blank4):
    t, w = cell
    if t is M: return (M, w)
    s = ''.join(' ' if c in (45, 95, 9, 10, 13) else chr(c + 32) if 65 <= c <= 90 else chr(c) if c < 0xd800 or c > 0xdfff else '\ufffd' for c in t)
    s = ' '.join(p for p in s.split(' ') if p)
    if s in ('', 'no data'): return (M, 4)
    code = TABLES[table].get(s)
    if code is None: return (M, 5)
    return (M, 4) if table == 1 and code == 4 and blank4 else (code, 0)

def answer(line):
    try:
        q = read(line); refuse(q)
    except Bad as e: return str(e.args[0])
    lists = lookup(q['L']); amounts = [lookup(l) for l in q['V']]
    out, holds, unclear = [0], [0] * len(q['P']), [0] * len(q['P'])
    for w in range(q['W']):
        figures = []
        for k, g, e, cols in q['F']:
            rows = [q['C'][c - 1][1][w] for c in cols] if k < 7 else None
            if k == 1: f = mean(rows[0], g)
            elif k == 2: f = trend(rows[0], g, q['crit'])
            elif k == 3: f = ratios(rows[0], rows[1], g)
            elif k == 4: f = total([c for r in rows for c in r], g)
            elif k == 5: f = years(rows, e, g)
            elif k == 6: f = {0: (1, 0), 3: (1, 0), 4: (1, 0), 2: (0, 0)}.get(rows[0][0][1], (M, rows[0][0][1]))
            elif k == 7: f = name(q['N'][cols[0] - 1][w], e, q['unrated'])
            else:
                l, why = lists(w + 1)
                f = (M, why) if l is M else [amounts[cols[0] - 1](v) for v in dict.fromkeys(l) if v is not M and v >= 1]
            figures.append(f)
        inten = unk = 0
        for p, (counted, conds) in enumerate(q['P']):
            states = []
            for f, op, a, b in conds:
                f = figures[f - 1]; lim = Q(a, b)
                cells = f if isinstance(f, list) else [f]
                if any(v is not M and SIGNS[op](v, lim) for v, _ in cells): states.append((1, 0))
                else: states.append(next(((M, y) for v, y in cells if v is M), (0, 0)) if not q['unknown'] else (0, 0))
            if any(s[0] == 0 for s in states): st = (0, 0)
            else: st = next((s for s in states if s[0] is M), (1, 0))
            out += [st[0], st[1], sum(s[0] == 1 for s in states)]
            if st[0] == 1: holds[p] += 1; inten += counted
            if st[0] is M: unclear[p] += 1; unk += counted
        out += [inten, unk]
    for h, u in zip(holds, unclear): out += [h, u, int(h > 0)]
    return ' '.join('M' if x is M else str(x) for x in out)

NAMES = ['safe', 'Safe ', 'SEMI-CRITICAL', ' semi__critical', 'Critical', 'over\texploited', 'Over-Exploited\n', 'Not Assessed', 'not_accessed', 'No Data', 'no-data', '', '  ', '-_', 'Saline', 'Semi', 'hard rock',
         'Hard-Rock', 'Alluvium', 'ALLUVIAL', 'criticaI', 'crit ical', 'safé', 'no  data', 'nodata', 'data', '\u00a0safe', 'safe\r\n', '@safe', '[safe', 'over exploited x', 'sa\x00fe', 'safe\x0b']
def make(R):
    """One question as a list of words, most of them answered."""
    W = R.choice([0, 1, 1, 1, 2, 2, 3, 5]); C, N, V = R.randint(0, 5), R.randint(0, 2), R.randint(0, 3)
    lens = [R.choice([1, 1, 1, 2, 3, 4, 5, 6, 7, 11, 12, 25])] * 2
    span = R.choice([1, 2, 3, 10, 1000, 10**14]); low = R.choice([0, 0, -span]); lack = R.choice([0, .1, .3, .7, 1])
    def cell(lo):
        if R.random() < lack: return ['M', R.choice([1, 2, 3, 4, 4, 5])]
        return [R.randint(lo, span), 0]
    F = []; pools = {}
    lengths = [R.choice(lens) if R.random() < .85 else R.randint(1, 8) for _ in range(C)]
    second = set()
    for _ in range(R.randint(1, 6)):
        kinds = ([1, 2, 3, 4, 5] if C else []) + ([6] if 1 in lengths else []) + ([7] if N else []) + ([8, 8] if V else [])
        if not kinds: break
        k = R.choice(kinds); e = 0
        if k == 3:
            a = R.randrange(C); b = R.choice([j for j in range(C) if lengths[j] == lengths[a]]); cols = [a + 1, b + 1]; second.add(b)
        elif k in (4, 5):
            a = R.randrange(C); same = [j for j in range(C) if k == 4 or lengths[j] == lengths[a]]; cols = [j + 1 for j in R.sample(same, R.randint(1, len(same)))]
            if k == 5: e = R.choice([0, 1, 2, -1, span, R.randint(-span, 2 * span)])
        elif k == 6: cols = [lengths.index(1) + 1]
        elif k == 7: cols = [R.randint(1, N)]; e = R.randint(0, 1)
        elif k == 8: cols = [R.randint(1, V)]
        else: cols = [R.randint(1, C)]
        F.append([k, R.randint(0, 1), e, len(cols), *cols])
    cw = []
    for j, n in enumerate(lengths):
        cw.append(n)
        for _ in range(W):
            if R.random() < .2 and not second & {j}: s = sorted(R.randint(low, span) for _ in range(n)); s = s[::R.choice([1, -1])]; cw += [x for v in s for x in ([v, 0] if R.random() > lack / 3 else ['M', 4])]
            else: cw += [x for _ in range(n) for x in cell(0 if j in second else low)]
    nw = []
    for _ in range(N * W):
        if R.random() < .2: nw += [0, R.randint(1, 5)]
        else: t = [ord(c) for c in R.choice(NAMES)]; nw += [1, len(t), *t]
    names = R.choice([3, 6, 12])
    if R.random() < .1: lw = [0]
    else:
        rows = []
        for w in range(1, W + 1):
            for _ in range(R.choice([0, 1, 1, 1, 1, 2, 3])):
                if rows and rows[-1][0] == w and R.random() < .6: rows.append(rows[-1]); continue
                rows.append([w, 'M'] if R.random() < .1 else (lambda l: [w, len(l), *l])([R.choice([0, -3, 'M']) if R.random() < .1 else R.randint(1, names) for _ in range(R.choice([0, 1, 2, 5, 9]))]))
        if R.random() < .2: rows.append([W + R.randint(1, 9), 1, 3])
        R.shuffle(rows); lw = [1, len(rows)] + [x for r in rows for x in r]
    vw = []
    for _ in range(V):
        if R.random() < .1: vw.append(0); continue
        rows = []
        for v in range(1, names + 1):
            if R.random() < .15: continue
            for _ in range(R.choice([1, 1, 1, 1, 2, 3])):
                if rows and rows[-1][0] == v and R.random() < .6: rows.append(rows[-1]); continue
                rows.append([v, 'M' if R.random() < .25 else R.randint(-span, span)])
        R.shuffle(rows); vw += [1, len(rows)] + [x for r in rows for x in r]
    pw = []; P = R.randint(0, 5) if F else 0
    for _ in range(P):
        n = R.choice([1, 1, 2, 2, 3, 5]); pw += [R.randint(0, 1), n]
        for _ in range(n):
            f = R.randint(1, len(F)); k = F[f - 1][0]
            if k in (2, 6): a, b = R.choice([-1, 0, 1, 1]), 1
            elif k == 7: a, b = R.randint(0, 4), 1
            elif k == 3: a, b = R.randint(0, 9), R.randint(1, 9)
            elif k == 5: a, b = R.randint(0, 3), R.choice([1, 1, 2])
            else: a, b = R.randint(-span, 2 * span), R.choice([1, 1, 2, 3, 7])
            z = R.choice([1, 1, 1, 6]); pw += [f, R.randint(1, 6), a * z, b * z]
    crit = R.choice([384145882, 384145882, 0, 1, 10**9, R.randint(0, 10**9)])
    return [5, 315, W, R.randint(0, 1), R.randint(0, 1), crit, C, N, V, len(F), P] + cw + nw + lw + vw + [x for f in F for x in f] + pw
def spoil(R, q):
    q = list(q)
    for _ in range(R.choice([1, 1, 1, 2, 3])):
        i = R.randrange(2, len(q)) if R.random() < .97 else R.randrange(2)
        how = R.random()
        if how < .75: q[i] = R.choice(['M', -1, 0, 1, 2, 3, 6, 7, 9, 5, 10**14, 10**14 + 1, -10**14, -10**14 - 1, 10**9 + 1, 10**16, 10**16 + 1, 10**300, 10**300 + 1, -10**300, -10**300 - 1, 1114111, 1114112, 'x', 100001])
        elif how < .85: del q[i]
        elif how < .95: q.insert(i, R.choice([0, 1, 'M']))
        else: del q[R.randrange(2, len(q)):]
        if len(q) < 3: break
    return q
def edges():
    """Long lists and limits, on both sides."""
    def one(cols=(), names=(), lists=(0,), vals=(), figs=(), pats=(), W=1, unk=0, unr=0, crit=384145882):
        return [5, 315, W, unk, unr, crit, len(cols), len(names), len(vals), len(figs), len(pats)] + [x for g in (cols, names, [lists], vals, figs, pats) for y in g for x in y]
    ask = lambda f, op=5, a=0, b=1: [1, 1, f, op, a, b]
    for n in (1, 2, 4, 5, 99, 100, 101, 365, 999, 1000, 1001, 0):
        up = [n] + [x for i in range(n) for x in (i, 0)]
        hole = [n] + [x for i in range(n) for x in ((i, 0) if i == n - 1 else ('M', 1 + i % 5))]
        for col in (up, hole):
            for gaps in (0, 1):
                for t in (0, n // 2, n - 1, n):
                    yield one([col, col], figs=[[1, gaps, 0, 1, 1], [2, gaps, 0, 1, 1], [3, gaps, 0, 2, 1, 2], [4, gaps, 0, 2, 1, 2], [5, gaps, n - 1, 2, 1, 2]], pats=[ask(1, 1, n - 1, 2), ask(2, 1, 1), ask(3, 1, 1), ask(4, 1, n * (n - 1)), ask(5, 1, t), ask(1, 5, t)])
        yield one([[n] + ['M', 4] * n], figs=[[6, 0, 0, 1, 1]], pats=[ask(1)])
    for n in (0, 1, 19, 20, 21, 25):
        yield one([[1, 1, 0]] * n, figs=[[4, 0, 0, n, *range(1, n + 1)]], pats=[ask(1, 1, n)])
        yield one([[1, 1, 0]], figs=[[4, 0, 0, 1, 1]], pats=[[1, n] + [1, 1, 1, 1] * n])
        yield one([[1, 1, 0]], figs=[[4, 0, 0, 1, 1]], pats=[[1, n] + [1, 1, 1, 1] * (n - 1) + [1, 1, 2, 1]] if n else [])
    for n in (99, 100, 101): yield one([[1, 1, 0]], figs=[[4, 0, 0, 1, 1]], pats=[ask(1, 1, 1)] * n)
    for n in (999, 1000, 1001): yield one([[1, 1, 0]], figs=[[4, 0, 0, 1, 1]] * n, pats=[ask(min(n, 1000), 1, 1)]); yield one([[1, 1, 0]], names=[[1, n, *[32] * (n - 4), *map(ord, 'safe')]], figs=[[7, 0, 1, 1, 1]], pats=[ask(1, 1, 0)])
    for n in (300, 9999, 10000, 10001):
        yield one(lists=[1, 1, 1, n, *range(1, n + 1)], vals=[[1, 1, n, 7]], figs=[[8, 0, 0, 1, 1]], pats=[ask(1, 1, 7), ask(1, 1, 8)])
        yield one(lists=[1, 1, 1, n, *range(n, 0, -1)], vals=[[1, n] + [x for v in range(1, n + 1) for x in (v, 7 if v > 1 else 'M')]], figs=[[8, 0, 0, 1, 1]], pats=[ask(1, 1, 7), ask(1, 1, 8)])
    for n in (100, 1000, 5000, 100000, 100001): yield one([[1] + [1, 0] * (n - 1) + [2, 0]], figs=[[1, 0, 0, 1, 1]], pats=[ask(1, 1, 1), ask(1, 1, 2)], W=n)
    for s in (0, 9, 1114111, 1114112, -1): yield one(names=[[1, 5, *map(ord, 'safe'), s]], figs=[[7, 0, 1, 1, 1]], pats=[ask(1, 1, 0)])
    import math
    for up in ([1, 2, 3, 4, 5], [5, 4, 3, 2, 1], [1, 1, 2, 3, 4], [1, 1, 1, 1, 2, 3, 4, 5, 9], [1, 2, 3, 5, 4], [2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3], list(range(11)), list(range(12))):
        k = len(up); s = sum((up[j] > up[i]) - (up[j] < up[i]) for j in range(k) for i in range(j)); var = k * (k - 1) * (2 * k + 5) - sum(t * (t - 1) * (2 * t + 5) for t in collections.Counter(up).values())
        edge = 18 * (abs(s) - 1) ** 2 * 10**8 // var if var else 5
        for crit in {0, edge, edge + 1, max(edge - 1, 0), 10**9, 384145882}:
            if crit <= 10**9: yield one([[k] + [x for v in up for x in (v, 0)]], figs=[[2, 0, 0, 1, 1]], pats=[ask(1, 1, 1), ask(1, 1, -1), ask(1, 1, 0)], crit=crit)

if __name__ == '__main__':
    program, folder, seed, many = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]); R = random.Random(seed); lines = [' '.join(map(str, q)) for q in edges()] if seed == 1 else []
    print(len(lines), 'at the edges')
    for i in range(many):
        q = make(R); lines.append(' '.join(map(str, spoil(R, q) if i % 3 == 0 else q)))
    a, b = f'{folder}/in{seed}', f'{folder}/out{seed}'; open(a, 'w').write('\n'.join(lines) + '\n'); subprocess.run([program, a, b], check=True)
    got = open(b).read().splitlines(); assert len(got) == len(lines), (len(got), len(lines)); differ = 0; codes = collections.Counter(); kinds = collections.Counter(); reasons = collections.Counter()
    for l, g in zip(lines, got):
        mine = answer(l); codes[mine.split()[0]] += 1
        if mine.split()[0] == '0':
            q = read(l); [kinds.update([f[0]]) for f in q['F']]; ws = mine.split(); n = 3 * len(q['P']) + 2
            for w in range(q['W']): reasons.update(f'{ws[1 + w * n + 3 * p]}/{ws[2 + w * n + 3 * p]}' for p in range(len(q['P'])))
        if mine != g.strip():
            differ += 1
            if differ <= 8: print('DIFFER', l[:1500], '\n  own    ', mine[:300], '\n  program', g[:300])
    print(len(lines), 'questions', dict(codes), 'kinds', dict(kinds), 'states', dict(reasons), 'differ', differ)
