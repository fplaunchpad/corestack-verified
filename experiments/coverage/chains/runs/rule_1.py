"""rule_1.md in exact Python, by its author: sections 2 to 8, each a whole chain. Not verified, and it finds no misreading.
A cell is (value, reason); M is a mark. The author of a second program should not open it."""
import re
from fractions import Fraction as Q
M = 'M'
CRIT = 384_145_882
OPS = {'=': lambda a, b: a == b, '!=': lambda a, b: a != b, '>': lambda a, b: a > b, '<': lambda a, b: a < b, '>=': lambda a, b: a >= b, '<=': lambda a, b: a <= b}
BIG = 10**14
class Refused(Exception): pass
def need(ok, why):
    if not ok: raise Refused(why)
def R(a, b=1): return (Q(a) / b + Q(1, 2)).__floor__()
known = lambda v: (v, 0)
gone = lambda r: (M, r)
def cell(c): return c if isinstance(c, tuple) else (c, 0)
def cells(cs): return [cell(c) for c in cs]
def first(cs): return next((r for _, r in cs if r), 0)
def look(cs, low, high): need(all(r in range(6) and (v == M) == (r != 0) and (r or isinstance(v, int) and low <= v <= high) for v, r in cs), 'Range')
def out(f, unit=1): return f if f[1] else known(R(f[0] * unit))

# steps, each the rule of the section named
def row(how, entries, gaps, crit=CRIT):
    """watershed_texts, section 15. entries: (cell, cell). Gives the exact figure and k."""
    use = [(x[0], y[0]) for x, y in entries if not x[1] and not y[1]]; k = len(use); why = first([c for e in entries for c in e])
    if not entries: return gone(5), 0
    if why and (gaps == 'strict' or not k): return gone(why), k
    if how == 'total': return known(Q(sum(x * y for x, y in use))), k
    if how == 'mean': s = sum(y for _, y in use); return (known(Q(sum(x * y for x, y in use)) / s) if s else gone(5)), k
    if how == 'ratios': r = [Q(x) / y for x, y in use if y > 0]; return (known(sum(r) / len(r)) if r else gone(5)), k
    if how == 'trend':
        v = [x for x, _ in use]
        if k < 5: return gone(5), k
        s = sum((b > a) - (b < a) for i, a in enumerate(v) for b in v[i + 1:]); V = k * (k - 1) * (2 * k + 5) - sum(t * (t - 1) * (2 * t + 5) for t in (v.count(a) for a in set(v)))
        return known((s > 0) - (s < 0) if s and 18 * (abs(s) - 1)**2 * 10**8 > V * crit else 0), k
one = lambda cs: [(c, (1, 0)) for c in cs]
def test(c, f): return c if c[1] else known(int(f(c[0])))
def every(cs, unknown):
    """section 12: all conditions hold"""
    if any(c == (0, 0) for c in cs): return known(0)
    return known(1) if not first(cs) else gone(first(cs)) if unknown == 'open' else known(0)
def some(cs, unknown):
    """section 12: a condition of the kind any"""
    if any(c == (1, 0) for c in cs): return known(1)
    return known(0) if not first(cs) or unknown == 'fails' else gone(first(cs))
def nothing(c, absent): return known(0) if c[1] == 2 and absent == 'zero' else c
GAPS, EDGE = ('strict', 'skip'), ('at_least', 'above')
over = lambda edge, limit: (lambda v: v >= limit) if edge == 'at_least' else (lambda v: v > limit)

def land(areas, shares, gaps, absent, single):
    """299. shares[w]: 7 for the slopes and 7 for the plains: shrubs, barren, trees, kharif, not kharif, two, three"""
    need(gaps in GAPS and absent in ('zero', 'missing') and single in ('kharif', 'both'), 'Argument')
    need(1 <= len(areas) <= 10**5, 'Size'); areas = cells(areas); shares = [cells(s) for s in shares]
    look(areas, 0, BIG); look([c for s in shares for c in s], 0, 10**6)
    s = [[nothing(c, absent) for c in r] for r in shares]
    farm = [(row('total', one(r[3:7]), 'strict')[0], row('total', one([r[10], *([r[11]] if single == 'both' else []), r[12], r[13]]), 'strict')[0]) for r in s]
    col = [[r[0], r[1], r[2], f[0], r[7], r[8], r[9], f[1]] for r, f in zip(s, farm)]
    fig = [row('mean', [(r[i], a) for r, a in zip(col, areas)], gaps) for i in range(8)]
    return dict(means=[out(f) for f, _ in fig], k=[k for _, k in fig], farm=[(out(a), out(b)) for a, b in farm])

def drought(areas, years, gaps, unknown, weeks, edge, later, often, spell, among):
    """317. years[w][y]: moderate, severe, dry spells"""
    need(gaps in GAPS and unknown in ('open', 'fails') and 0 <= weeks <= 100 and edge in EDGE and later in EDGE and 0 <= often <= 100 and 0 <= spell <= BIG and among in ('one', 'all'), 'Argument')
    Y = len(years[0]) if years else 0; need(1 <= len(areas) <= 10**5 and 1 <= Y <= 100, 'Size')
    areas = cells(areas); T = [[cells(y) for y in w] for w in years]; look(areas, 0, BIG); look([c for w in T for y in w for c in y[:2]], 0, 100); look([y[2] for w in T for y in w], 0, BIG)
    sums = [[row('total', one(y[:2]), 'strict')[0] for y in w] for w in T]
    count = [row('total', one([test(s, over(edge, weeks)) for s in w]), gaps) for w in sums]
    mean = [row('mean', one([y[2] for y in w]), gaps) for w in T]
    A = [test(c, lambda v: v >= often) for c, _ in count]; B = [test(m, lambda v: v >= spell) for m, _ in mean]
    both = [every(c, unknown) for c in zip(A, B)]; any_ = [some(c, unknown) for c in zip(A, B)]
    e = list(zip(both, areas)); share = []
    for y in range(Y): share.append(row('mean', [((gone(o[1]) if o[1] and among == 'one' else test(w[y], over(later, weeks))), a) for w, o, a in zip(sums, any_, areas) if among == 'all' or o != (0, 0)], gaps))
    return dict(area=out(row('total', e, gaps)[0]), share=out(row('mean', e, gaps)[0], 10**6), years=[out(f, 10**6) for f, _ in share], k=[k for _, k in share],
                both=both, one=any_, count=[out(c) for c, _ in count], known=[k for _, k in count], spell=[m for m, _ in mean])

def fish(areas, years, gaps, unknown, crit, c, d, dry):
    """320. years[w][y]: rabi, zaid, whole"""
    need(gaps in GAPS and unknown in ('open', 'fails') and 0 <= crit <= 10**9 and 1 <= d <= 1000 and 0 <= c <= d and dry in ('out', 'zero'), 'Argument')
    Y = len(years[0]) if years else 0; need(1 <= len(areas) <= 10**5 and 1 <= Y <= 100, 'Size')
    areas = cells(areas); T = [[cells(y) for y in w] for w in years]; look(areas, 0, BIG); look([x for w in T for y in w for x in y], 0, BIG)
    def mean(w, i): return row('ratios', [(known(0), known(1)) if dry == 'zero' and not y[i][1] and y[2] == (0, 0) else (y[i], y[2]) for y in w], gaps)[0]
    r, z = [mean(w, 0) for w in T], [mean(w, 1) for w in T]; t = [row('trend', one([y[2] for y in w]), gaps, crit)[0] for w in T]; score, flag = [], []
    for f in zip(r, z, t):
        h = [test(f[0], lambda v: v > Q(c, d)), test(f[1], lambda v: v > Q(c, d)), test(f[2], lambda v: v != -1)]
        if first(h) and unknown == 'open': score.append(gone(first(h))); flag.append(gone(first(h))); continue
        s = sum(p for p, x in zip((34, 33, 33), h) if x == (1, 0)); score.append(known(s)); flag.append(known(int(s == 100)))
    e = list(zip(flag, areas))
    return dict(share=out(row('mean', e, gaps)[0], 10**6), area=out(row('total', e, gaps)[0]), k=row('total', e, gaps)[1], score=score, flag=flag, rabi=[out(x, 10**6) for x in r], zaid=[out(x, 10**6) for x in z], trend=t, exact=list(zip(r, z)))

def clean(t): return re.sub(' +', ' ', re.sub('[-_\t\n\r]', ' ', ''.join(chr(ord(c) + 32) if 'A' <= c <= 'Z' else c for c in t))).strip(' ')
SCORE = {1: 100, 2: 66, 3: 33}
score = lambda c: c if c[1] else known(SCORE[c[0]])
def band(c, low, high, top): return c if c[1] else known(3 if c[0] < low else 1 if c[0] > high or top == 'in' and c[0] == high else 2)

def works(villages, gaps, absent, irrigation=(330_000, 660_000, 'out'), limits=(100, 300, 'in')):
    """324. villages: (name or None, index, organic score, [numbers of works])"""
    need(gaps in GAPS and absent in ('zero', 'missing') and all(0 <= l <= h <= 10**9 and t in ('in', 'out') for l, h, t in (irrigation, limits)), 'Argument')
    need(1 <= len(villages) <= 10**5 and 1 <= len(villages[0][3]) <= 1000 and all(len(n or '') <= 1000 for n, *_ in villages), 'Size'); res = []
    for n, i, o, w in villages: look(cells([i, o]), 0, 10**6); look(cells(w), 0, 10**6)
    for n, i, o, w in villages:
        i, o = cell(i), cell(o); c = '' if n is None else clean(n)
        water = band(i, *irrigation) if c in ('', 'no data') else known(['high', 'medium', 'low'].index(c) + 1) if c in ('high', 'medium', 'low') else gone(6)
        total, k = row('total', one([nothing(x, absent) for x in cells(w)]), gaps); cl = band(total, *limits); s = score(cl)
        both = row('mean', one([o, s if s[1] else known(10_000 * s[0])]), 'strict')[0]
        res.append(dict(composite=out(both), irrigation=(water, score(water)), works=(cl, s), total=out(total), k=k, exact=both))
    return res

GROUPS = [('far', (1, 2, 3)), ('near', (4, 5, 6)), ('far', (7, 8)), ('near', (9, 10, 11)), ('far', (12, 13, 14, 15)), ('near', (16, 17, 18, 19)), ('near', (20, 21)), ('near', (22,)), ('near', (23,)), ('near', (18,))]
def services(villages, far, near, le=2_000_000, lh=8_000_000):
    """322. villages: 23 distances in mm"""
    top = 20_015_114_000; need(far in GAPS and near in GAPS and 0 <= le <= top and 0 <= lh <= top, 'Argument'); need(1 <= len(villages) <= 10**5, 'Size'); res = []
    for v in villages: need(len(v) == 23, 'Size')
    for v in villages: look(cells(v), 0, top)
    for v in villages:
        v = cells(v); g = []
        for take, l in GROUPS:
            c = [v[i - 1] for i in l]; k = [x for x, r in c if not r]; why = first(c)
            g.append((gone(why) if why and (not k or (far if take == 'far' else near) == 'strict') else known((max if take == 'far' else min)(k)), len(k)))
        e, h = g[0][0], g[1][0]; w = first([e, h]); c = gone(w) if w else known(3 if e[0] > le and h[0] > lh else 1 if e[0] < le and h[0] < lh else 2)
        res.append(dict(distances=[d for d, _ in g], k=[k for _, k in g], cls=c, score=score(c)))
    return res

def tallies(records, gaps):
    """326. records: (settlement, type, households), texts or None"""
    need(gaps in GAPS, 'Argument'); need(len(records) <= 10**6 and all(len(t or '') <= 1000 for r in records for t in r[:2]), 'Size'); look(cells(h for *_, h in records), 0, 10**7)
    def key(t): c = '' if t is None else clean(t); return (1, '') if c in ('', 'na', 'n/a', 'no data') else (0, c)
    ks = [(key(a), key(b)) for a, b, _ in records]; res = []
    for g in sorted(set(ks)):
        mine = [i for i, k in enumerate(ks) if k == g]; f, k = row('total', one([cell(records[i][2]) for i in mine]), gaps)
        res.append((mine[0] + 1, len(mine), out(f), k))
    return res

def layer(lines, key):
    if lines is None: return gone(1)
    v = [l[1] for l in lines if l[0] == key]
    return gone(2) if not v else gone(3) if any(x != v[0] for x in v) else gone(4) if v[0] == M else known(v[0])
def marks(W, lists, by, facts, op, limit, asked, gaps, unknown, absent):
    """319. lists: layer of lists of villages. facts: with `villages` a layer by village, with `works` a layer by watershed of lists of numbers"""
    need(1 <= W <= 10**5 and by in ('villages', 'works') and op in OPS and abs(limit) <= BIG and gaps in GAPS and unknown in ('open', 'fails') and absent in ('zero', 'missing'), 'Argument')
    F = len(facts[0][1]) if by == 'works' and facts else 1; need(1 <= F <= 1000 and len(set(asked)) == len(asked), 'Size')
    need(all(1 <= v <= 10**9 for v in asked) and all(k >= 1 for k, _ in (lists or []) + (facts or [])), 'Range')
    look(cells(gone(4) if v == M else v for _, x in facts or [] for v in (x if by == 'works' else [x])), -BIG if by == 'villages' else 0, BIG if by == 'villages' else 10**6)
    L = [layer(lists, w) for w in range(1, W + 1)]; mark = []
    for w, l in enumerate(L, 1):
        if by == 'villages': mark.append(gone(l[1]) if l[1] else some([test(layer(facts, v), lambda x: OPS[op](x, limit)) for v in dict.fromkeys(v for v in l[0] if v != M and v >= 1)], unknown)); continue
        x = [layer(None if facts is None else [(k, v[i]) for k, v in facts], w) for i in range(F)]
        mark.append(test(row('total', one([nothing(c, absent) for c in x]), gaps)[0], lambda t: OPS[op](t, limit)))
    res = []
    for v in asked:
        p = [m for m, l in zip(mark, L) if not l[1] and v in l[0]]; k = [x for x, r in p if not r]
        res.append((gone(5) if not p else gone(first(p)) if first(p) and (gaps == 'strict' or not k) else known(max(k)), len(k), len(p)))
    return dict(villages=res, numbers=[sum(f[0] == x for f, *_ in res) for x in (1, 0, M)], marks=mark, lost=sum(l[1] > 0 for l in L))
