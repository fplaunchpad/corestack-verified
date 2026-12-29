"""The rule of rule_2.md in exact Python, written by its author. It finds slips in the examples and no misreading.
A figure is (value, reason). A refusal is raised as Refused with its name. Only the refusals that the examples need are here."""
import calendar, datetime, re
from fractions import Fraction as F
M = -10 ** 12
class Refused(Exception): pass
def R(a, b=1): return (F(a) / b + F(1, 2)).__floor__()
def need(ok, name):
    if not ok: raise Refused(name)
def clean(t):
    t = re.sub('[-_\t\n\r]', ' ', ''.join(chr(ord(c) + 32) if 'A' <= c <= 'Z' else c for c in t)); return re.sub(' +', ' ', t).strip(' ')
def cell(layer, key, i=0):
    if layer is None: return M, 1
    v = [l[1][i] for l in layer if l[0] == key]
    if not v: return M, 2
    if any(x != v[0] for x in v): return M, 3
    return (M, 4) if v[0] == M else (v[0], 0)
plain = lambda v: (M, 4) if v == M else (v, 0)
def named(cells, f):
    for c in cells:
        if c[1]: return M, c[1]
    v = f(*(c[0] for c in cells)); return (M, 5) if v is None else (v, 0)
def gapped(places, gaps, f):
    known = [p[0] for p in places if not p[1]]; k, n = len(known), len(places)
    if not n: return (M, 5), 0, 0
    if k == 0 or gaps == 'strict' and k < n: return (M, next(p[1] for p in places if p[1])), k, n
    return (f(known), 0), k, n

MONTHS = 'jan feb mar apr may jun jul aug sep oct nov dec'.split()
def year(t):
    if t is None or not (t := t.strip(' ')): return M, 4
    d = '([0-9]{1,2})'
    if m := re.match(rf'([0-9]{{4}})([-/]){d}\2{d}(?=$|[ T])', t): y, mo, da = m[1], int(m[3]), int(m[4])
    elif m := re.match(rf'{d}-([0-9]{{1,2}}|[A-Za-z]{{3}})-([0-9]{{4}}|[0-9]{{2}})(?=$| )', t):
        y, da = m[3], int(m[1]); mo = int(m[2]) if m[2].isdigit() else MONTHS.index(m[2].lower()) + 1 if m[2].lower() in MONTHS else 0
    else: return M, 6
    y = int(y) + (2000 if len(y) == 2 else 0)
    return (y, 0) if 1900 <= y <= 2200 and 1 <= mo <= 12 and 1 <= da <= calendar.monthrange(y, mo)[1] else (M, 6)
KINDS = ['swc landscape level impact', 'agri impact hh, community', 'plantation', 'irrigation site level impact', 'irrigation site level non rwh', 'household livelihood', 'others hh, community']
def kind(t): return KINDS.index(clean(t)) + 1 if t is not None and clean(t) in KINDS else 0

def seasons(periods, first, last, put, take, gaps):
    need(put in ('start', 'days') and take in ('sum', 'last') and gaps in ('skip', 'strict') and 1900 <= first <= last <= 2200 and last - first < 100, 'Argument'); D = datetime.date; P = []
    for d, l, v in periods:
        try: d = D(*d)
        except ValueError: need(False, 'Range')
        need(1 <= l <= 31 and 1900 <= d.year <= 2201 and (v == M or abs(v) <= 10 ** 9) and (not P or d >= P[-1][0] + datetime.timedelta(P[-1][1])), 'Range'); P.append((d, l, v))
    out = {}
    for y in range(first, last + 1):
        for s, a, b in (('kharif', D(y, 7, 1), D(y, 11, 1)), ('rabi', D(y, 11, 1), D(y + 1, 3, 1)), ('zaid', D(y + 1, 3, 1), D(y + 1, 7, 1))):
            inside = lambda d, l: max(0, (min(b, d + datetime.timedelta(l)) - max(a, d)).days)
            if put == 'days' and take == 'sum': pl = [(M, 4) if v == M else (F(v * inside(d, l), l), 0) for d, l, v in P if inside(d, l)]
            else: pl = [plain(v) for d, l, v in P if a <= d < b]
            f, k, n = gapped(pl, gaps, (lambda x: R(sum(x))) if take == 'sum' else lambda x: x[-1])
            out[s, y] = (*f, k, n, sum(inside(d, l) for d, l, v in P if v != M), (b - a).days)
    return out

def groups(census, rows, la, lb, need_, gaps):
    need(need_ in ('both', 'one') and gaps in ('skip', 'strict') and 0 <= la <= 10 ** 4 and 0 <= lb <= 10 ** 4, 'Argument')
    need(all(1 <= k <= 10 ** 9 and all(v == M or 0 <= v <= 10 ** 8 for v in c) for k, c in census or []) and all(v == M or abs(v) <= 10 ** 9 for v in rows), 'Range')
    vs = list(dict.fromkeys(v for v in rows if v >= 1)); per = []
    for v in vs:
        c = [cell(census, v, i) for i in range(3)]
        per.append(named(c, lambda p, a, b: None if p == 0 or a + b > p else ((10 ** 4 * a > la * p) + (10 ** 4 * b > lb * p), p, a, b)))
    hit = lambda x: x[0] == 2 or need_ == 'one' and x[0] == 1
    fig = [gapped(per, gaps, lambda k, g=g: sum(g(x) for x in k if hit(x))) for g in (lambda x: 1, lambda x: x[1], lambda x: x[2], lambda x: x[3], lambda x: x[1] - x[2] - x[3])]
    return sum(v < 1 for v in rows), [(v, *((M, p[1]) if p[1] else (p[0][0], 0))) for v, p in zip(vs, per)], [f[0] for f in fig], *fig[0][1:]

def back(W, lists, marks, asked, gaps):
    need(gaps in ('skip', 'strict') and 1 <= W <= 10 ** 5, 'Argument'); need(len(set(asked)) == len(asked), 'Size')
    need(all(1 <= v <= 10 ** 9 for v in asked) and all(m[0] in (0, 1, M) for _, m in marks or []) and all(k >= 1 for k, _ in (lists or []) + (marks or [])), 'Range')
    L = [cell(lists, w) for w in range(1, W + 1)]; per = [gapped([cell(marks, w + 1) for w, l in enumerate(L) if not l[1] and v in l[0]], gaps, max) for v in asked]
    return [(*f, k, n) for f, k, n in per], [sum(p[0][0] == x for p in per) for x in (1, 0, M)], sum(l[1] > 0 for l in L)

def fish(r, z, t, l):
    need(0 <= l <= 10 ** 6, 'Argument'); need(all(x == M or 0 <= x <= 10 ** 6 for x in (r, z)) and t in (-1, 0, 1, M), 'Range')
    s = named([plain(r), plain(z), plain(t)], lambda r, z, t: 34 * (r > l) + 33 * (z > l) + 33 * (t != -1)); return s, (s[0] if s[1] else int(s[0] == 100), s[1])

SCORE = {1: 100, 2: 66, 3: 33, M: M}
def classes(lines, use, low=0, high=0, top='in'):
    need(use in ('name', 'number', 'either') and top in ('in', 'out') and 0 <= low <= high <= 10 ** 9, 'Argument'); need(all(v == M or 0 <= v <= 10 ** 9 for _, v in lines), 'Range'); out = []
    for name, v in lines:
        c = '' if name is None else clean(name); a = (M, 4) if c in ('', 'no data') else (['high', 'medium', 'low'].index(c) + 1, 0) if c in ('high', 'medium', 'low') else (M, 6)
        b = (M, 4) if v == M else (3 if v < low else 1 if v > high or top == 'in' and v == high else 2, 0)
        f = b if use == 'number' or use == 'either' and a[1] == 4 else a; out.append((*f, SCORE[f[0]]))
    return out
def school(e, h, le=2000, lh=8000):
    f = named([plain(e), plain(h)], lambda e, h: 3 if e > le and h > lh else 1 if e < le and h < lh else 2); return (*f, SCORE[f[0]])

def same(records):
    def key(t): c = '' if t is None else clean(t); return (1, '') if c in ('', 'na', 'n/a', 'no data') else (0, c)
    ks = [(key(a), key(b)) for a, b in records]; order = sorted(set(ks)); return [order.index(k) + 1 for k in ks], [ks.index(k) + 1 for k in order]

def rest(shares, least=5000):
    need(0 <= least <= 10 ** 6, 'Argument'); need(len(shares) <= 1000, 'Size'); need(all(s == M or 0 <= s <= 10 ** 6 for s in shares), 'Range')
    o = sorted(range(len(shares)), key=lambda i: (shares[i] == M, -shares[i])); why = 5 if not shares else 4 if M in shares else 0; x = 10 ** 6 - sum(shares)
    return [(i + 1, M if shares[i] == M else R(shares[i], 100)) for i in o], *([(M, why)] * 3 if why else [(R(x, 100), 0), (int(x > least), 0), (int(x < -least), 0)])

def stresses(W, lines):
    if lines is None: return [(M, 1)] * (W + 1)
    need(all(1 <= w <= W for *_, l in lines for w in l), 'Range')
    return [(len({p for p, k, l in lines if k == 1 and w in l}), 0) for w in range(1, W + 1)] + [(len({p for p, k, l in lines if k == 1}), 0)]

def mixed(c):
    there = [M if x == M else int(x > 0) for x in c]; g = there.count(1); return ((2, 0) if g >= 2 else (M, 4) if M in there else (1, 0) if g else (M, 5)), there
def units(a): need(a == M or 0 <= a <= 10 ** 11, 'Range'); return (M, M) if a == M else (R(390_625_000 * a, 158_080_329), R(a, 10_000))
def status(records, with_):
    need(with_ in ('alone', 'approved', 'later'), 'Argument'); out = []
    for side in (1, 2):
        s = [t for i, t, o in records if i == side and not o]; more = {'alone': (2,), 'approved': (2, 3), 'later': (2, 3, 4, 5)}[with_]
        out.append([s.count(1), sum(t in more for t in s), s.count(3), s.count(4), s.count(5), s.count(M)])
    return *out, sum(o for *_, o in records)
