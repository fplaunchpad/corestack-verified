"""The rule once more in Python, for made-up questions: model(LINE) is the answer, and made(RANDOM) a question. It is written from the words of the rule
and shares nothing with the proof. Dates are those of the calendar of Python, texts are those of Python, and sums of fractions are fractions."""
import calendar, datetime, itertools, re
from fractions import Fraction
M = -10 ** 12; KEY = 10 ** 9
def R(a, b=1): return (2 * a + b) // (2 * b)
class No(Exception): pass
class Refused(Exception): pass
class Odd: pass
ODD = Odd()
def word(w): return int(w) if re.fullmatch('-?[0-9]+', w) else ODD
# The numbers and the bags of a line of each table, and how many arguments there are.
SHAPES = {3: (0, (0, 2)), 4: (5, (5, 0)), 5: (4, (1, 0), (4, 0)), 6: (2, (1, 0), (1, 1), (2, 0)), 7: (1, (3, 0)), 8: (4, (1, 1)), 9: (2, (2, 0)), 10: (0, (0, 2)), 11: (1, (1, 0)), 12: (1, (2, 1)), 13: (0, (4, 0)), 14: (0, (1, 0)), 15: (1, (3, 0))}
TEXTS = (3, 8, 10)

def table(w, shape):
    """A table from the front of the words: None, or its lines, each its numbers and then its bags, which are None for M."""
    there = next(w, None)
    if there not in (0, 1): raise No
    if there == 0: return None
    n = next(w, None)
    if n in (None, ODD) or n < 0: raise No
    lines = []
    for _ in range(n):
        line = []
        for _ in range(shape[0]):
            v = next(w, None)
            if v is None: raise No
            line.append(v)
        for _ in range(shape[1]):
            k = next(w, None)
            if k in (None, ODD) or (k < 0 and k != M): raise No
            b = None if k == M else list(itertools.islice(w, min(k, 10 ** 9)))
            if b is not None and len(b) < k: raise No
            line.append(b)
        lines.append(line)
    return lines
def model(line):
    try: return ' '.join(map(str, answer([word(w) for w in re.split('[ \t\r]+', line) if w])))
    except No: return '2'
    except Refused as e: return str(e)
def answer(w):
    if len(w) < 9 or w[0] not in SHAPES: raise No
    kind = w[0]; n, *shapes = SHAPES[kind]; args = w[1:6]
    if any(v is ODD or v for v in args[n:]): raise No
    rest = iter(w[6:]); tables = [table(rest, shapes[i] if i < len(shapes) else (1, 0)) for i in range(3)]
    if next(rest, None) is not None or any(t is not None for t in tables[len(shapes):]) or (tables[0] is None and kind != 12): raise No
    if kind in TEXTS:
        for l in tables[0]:
            for b in l[shapes[0][0]:]:
                if b and any(c is ODD or not (0 <= c < 0xd800 or 0xe000 <= c < 0x110000) for c in b): raise No
        tables[0] = [[None if b is None else ''.join(map(chr, b)) if isinstance(b, list) else b for b in l] for l in tables[0]]
    args = args[:n]; refuse(kind, args, tables, tables[0] or [])
    return [0, *FIGURES[kind](*args, *tables[:len(shapes)])]

LIMITS = {4: [(1900, 2200), (1900, 2200), (0, 1), (0, 1), (0, 1)], 5: [(0, 10_000), (0, 10_000), (0, 1), (0, 1)], 6: [(1, 100_000), (0, 1)], 7: [(0, 10 ** 6)], 8: [(0, 2), (0, KEY), (0, KEY), (0, 1)], 9: [(0, 20_015_114)] * 2, 11: [(0, 10 ** 6)], 12: [(1, 100_000)], 15: [(0, 2)]}
P8 = (0, 10 ** 8)
VALUES = {4: [[(1900, 2201), (1, 12), (1, 31), (1, 31), (-KEY, KEY, M)]], 5: [[(-KEY, KEY, M)], [(1, KEY), (*P8, M), (*P8, M), (*P8, M)]], 6: [[(1, KEY)], [(1, 10 ** 999)], [(1, 10 ** 999), (0, 1, M)]], 7: [[(0, 10 ** 6, M), (0, 10 ** 6, M), (-1, 1, M)]], 8: [[(0, KEY, M)]],
          9: [[(0, 20_015_114, M)] * 2], 11: [[(0, 10 ** 6, M)]], 12: [[(1, KEY), (0, 1)]], 13: [[(0, 10 ** 7, M)] * 4], 14: [[(0, 10 ** 11, M)]], 15: [[(1, 2), (1, 5, M), (0, 1)]]}
def refuse(kind, a, tables, one):
    if any(v is ODD or not lo <= v <= hi for v, (lo, hi) in zip(a, LIMITS.get(kind, []))) or (kind == 4 and not a[0] <= a[1] < a[0] + 100) or (kind == 8 and a[1] > a[2]): raise Refused(11)
    longest = 100_000 if kind in (6, 12) else 1000
    if len(one) > {4: 10_000, 11: 1000}.get(kind, 10 ** 7) or any(t and len(t) > 10 ** 7 for t in tables[1:]) or any(isinstance(b, (str, list)) and len(b) > longest for t in tables for l in t or [] for b in l): raise Refused(12)
    if kind == 6 and len({l[0] for l in one if l[0] is not ODD}) < sum(l[0] is not ODD for l in one): raise Refused(12)
    for t, limits in zip(tables, VALUES.get(kind, [])):
        for l in t or []:
            if any(v is ODD or not (lo <= v <= hi or v in m) for v, (lo, hi, *m) in zip(l, limits)): raise Refused(13)
            if kind == 6 and t is tables[1] and l[1] and ODD in l[1]: raise Refused(13)
            if kind == 12 and (l[2] is None or any(v is ODD or not 1 <= v <= a[0] for v in l[2])): raise Refused(13)
    if kind == 4:
        free = datetime.date(1, 1, 1)
        for y, m, d, n, _ in one:
            try: first = datetime.date(y, m, d)
            except ValueError: raise Refused(13)
            if first < free: raise Refused(13)
            free = first + datetime.timedelta(n)

def cells(t, key, fields):
    """The cells of the fields of a key: a value and a reason."""
    if t is None: return [(M, 1)] * len(fields)
    l = t.get(key, [])
    out = []
    for j in fields:
        v = {tuple(x[j]) if isinstance(x[j], list) else M if x[j] is None else x[j] for x in l}; out.append((M, 2) if not v else (M, 3) if len(v) > 1 else (M, 4) if v == {M} else (v.pop(), 0))
    return out
def by_key(t):
    if t is None: return None
    d = {}
    for l in t: d.setdefault(l[0], []).append(l)
    return d
def gaps_of(skip, whys):
    known = whys.count(0)
    return 5 if not whys else 0 if known == len(whys) or (skip and known) else next(w for w in whys if w)
def fig(why, v): return [M, why] if why else [v(), 0]
def clean(t): return re.sub(' +', ' ', re.sub('[-_\t\n\r]', ' ', re.sub('[A-Z]', lambda c: c[0].lower(), t))).strip(' ')

MONTHS = 'jan feb mar apr may jun jul aug sep oct nov dec'.split()
KINDS = ['swc landscape level impact', 'agri impact hh, community', 'plantation', 'irrigation site level impact', 'irrigation site level non rwh', 'household livelihood', 'others hh, community']
def year(t):
    if t is None or not t.strip(' '): return [M, 4]
    t = t.strip(' '); N = '([0-9]{1,2})'; Y = '([0-9]{4}|[0-9]{2})'
    if m := re.match(rf'([0-9]{{4}})(?:-{N}-|/{N}/){N}(?:$|[ T])', t, re.S): y, m1, m2, d = m.groups(); mo = m1 or m2
    elif m := re.match(rf'{N}-(?:{N}|([A-Za-z]{{3}}))-{Y}(?:$| )', t, re.S): d, mo, name, y = m.groups(); mo = mo or (MONTHS.index(name.lower()) + 1 if name.lower() in MONTHS else 0)
    else: return [M, 6]
    if t.endswith('\n') and m.end() == len(t) - 1: return [M, 6]
    y, mo, d = int(y) + (2000 if len(y) == 2 else 0), int(mo), int(d)
    return [y, 0] if 1900 <= y <= 2200 and 1 <= mo <= 12 and 1 <= d <= calendar.monthrange(y, mo)[1] else [M, 6]
def works(l): return [n for s, k in l for n in [*year(s), KINDS.index(clean(k)) + 1 if k is not None and clean(k) in KINDS else 0]]
def seasons(a, b, put, take, gaps, l):
    out = []; day = datetime.timedelta(1); ps = [(datetime.date(y, m, d), n, v) for y, m, d, n, v in l]
    for y in range(a, b + 1):
        for first, end in ((datetime.date(y, 7, 1), datetime.date(y, 11, 1)), (datetime.date(y, 11, 1), datetime.date(y + 1, 3, 1)), (datetime.date(y + 1, 3, 1), datetime.date(y + 1, 7, 1))):
            mine = [(p, n, v, max(0, (min(p + n * day, end) - max(p, first)).days)) for p, n, v in ps if p < end and p + n * day > first]; places = [x for x in mine if (put and not take) or first <= x[0] < end]; why = gaps_of(gaps, [4 * (v == M) for _, _, v, _ in places]); good = [x for x in places if x[2] != M]
            out += [*fig(why, lambda: good[-1][2] if take else R(*(sum(Fraction(v * c, n) for _, n, v, c in good) if put else Fraction(sum(v for _, _, v, _ in good))).as_integer_ratio())), len(good), len(places), sum(c for _, _, v, c in mine if v != M), (end - first).days]
    return out
def villages(la, lb, one, gaps, rows, census):
    census = by_key(census); keys = list(dict.fromkeys(v for v, in rows if v > 0)); levels = []; sums = [0] * 5
    for v in keys:
        c = cells(census, v, (1, 2, 3)); (p, _), (a, _), (b, _) = c; why = next((w for _, w in c if w), 0) or (5 if not p or a + b > p else 0); levels.append((why, (a * 10_000 > la * p) + (b * 10_000 > lb * p) if not why else M))
        if not why and levels[-1][1] >= 2 - one: sums = [s + x for s, x in zip(sums, (1, p, a, b, p - a - b))]
    whys = [w for w, _ in levels]; why = gaps_of(gaps, whys)
    return [sum(v < 1 for v, in rows), *(n for s in sums for n in fig(why, lambda: s)), whys.count(0), len(keys), *(n for v, (w, l) in zip(keys, levels) for n in (v, l, w))]
def marks(W, gaps, asked, lists, marks_):
    lists, marks_ = by_key(lists), by_key(marks_); where = {}; none = 0
    for w in range(1, W + 1):
        (l, why), = cells(lists, w, (1,)); none += why > 0
        if not why:
            for v in set(l): where.setdefault(v, []).append(cells(marks_, w, (1,))[0])
    out = [];
    for v, in asked: c = where.get(v, []); why = gaps_of(gaps, [w for _, w in c]); out.append([*fig(why, lambda: max(m for m, w in c if not w)), sum(not w for _, w in c), len(c)])
    return [sum(o[0] == v for o in out) for v in (1, 0, M)] + [none] + [n for o in out for n in o]
def fish(l, lines):
    out = []
    for r, z, t in lines: why = 4 * (M in (r, z, t)); s = 34 * (r > l) + 33 * (z > l) + 33 * (t >= 0); out += fig(why, lambda: s) + fig(why, lambda: int(s == 100))
    return out
def scored(v, why): return [v if not why else M, why, M if why else {1: 100, 2: 66, 3: 33}[v]]
def topics(use, low, high, top, lines):
    out = []
    for v, t in lines:
        t = clean(t or ''); name = (0, 4) if t in ('', 'no data') else (['high', 'medium', 'low'].index(t) + 1, 0) if t in ('high', 'medium', 'low') else (0, 6)
        number = (0, 4) if v == M else (3 if v < low else 1 if v > high or (v == high and not top) else 2, 0); out += scored(*(number if use == 1 or (use == 2 and name[1] == 4) else name))
    return out
def schools(le, lh, lines): return [n for e, h in lines for n in scored(3 if e > le and h > lh else 1 if e < le and h < lh else 2, 4 * (M in (e, h)))]
def settlements(l):
    def name(t): t = clean(t or ''); return (1, '') if t in ('', 'na', 'n/a', 'no data') else (0, t)
    keys = [(name(s), name(t)) for s, t in l]; groups = {k: i for i, k in enumerate(sorted(set(keys)), 1)}; first = {}
    for i, k in enumerate(keys, 1): first.setdefault(k, i)
    return [len(groups), *(groups[k] for k in keys), *(first[k] for k in groups)]
def shares(least, l):
    l = [v for v, in l]; rest = 10 ** 6 - sum(l); why = 5 if not l else 4 * (M in l); order = sorted(range(len(l)), key=lambda i: l[i], reverse=True)
    return [*fig(why, lambda: R(rest, 100)), *fig(why, lambda: int(rest > least)), *fig(why, lambda: int(rest < -least)), *(n for i in order for n in (i + 1, M if l[i] == M else R(l[i], 100)))]
def patterns(W, l):
    if l is None: return [M, 1] * (W + 1)
    where = [set() for _ in range(W + 1)]
    for p, k, ws in l:
        if k:
            for w in [0, *ws]: where[w].add(p)
    return [n for s in where for n in (len(s), 0)]
def mixture(l):
    out = []
    for g in l: n = sum(v > 0 for v in g); out += [*((2, 0) if n > 1 else (M, 4) if M in g else (1, 0) if n else (M, 5)), *(M if v == M else int(v > 0) for v in g)]
    return out
def areas(l): return [n for v, in l for n in [*fig(4 * (v == M), lambda: R(v * 10 ** 12, 4840 * 9144 ** 2)), *fig(4 * (v == M), lambda: R(v, 10_000))]]
def status(as_, l):
    c = lambda side, *s: sum(a == side and b in s and not o for a, b, o in l)
    return [n for side in (1, 2) for n in (c(side, 1), c(side, *((2,), (2, 3), (2, 3, 4, 5))[as_]), c(side, 3), c(side, 4), c(side, 5), c(side, M))] + [sum(o for _, _, o in l)]
FIGURES = {3: works, 4: seasons, 5: villages, 6: marks, 7: fish, 8: topics, 9: schools, 10: settlements, 11: shares, 12: patterns, 13: mixture, 14: areas, 15: status}

# {1 Made-up questions}
def ask(kind, args, *tables):
    """The words of a question. A table is None or its lines, each its numbers and then its bags: a text, a list or None. A line that is a tuple is written as it is."""
    q = [kind, *args, *[0] * (5 - len(args))]
    for t in (*tables, None, None)[:3]: q += [0] if t is None else [1, len(t), *(n for l in t for v in l for n in ([M] if v is None else [len(v), *(map(ord, v) if isinstance(v, str) else v)] if isinstance(v, (str, list)) else [v]))]
    return q
STAMPS = ['2019-07-05 12:04', '05-Jul-19', '5-7-2019', '2019/7/5', ' 2019-07-05T10', '29-02-2020', '29-02-2019', '29-2-1900', '31-APR-20', '30-apr-2020 x', '2201-1-1', '1899-12-31', '5-13-2019', '13-5-2019', '19-07-05', '1-1-1', '1-1-001', '2019-1-011', '\t5-7-2019', '', '  ', 'x', '1-JaN-2200', '1-abc-2000', '2019-7/5', '2020-12-31T']
NAMES = ['asha', 'Asha ', '-ASHA_', 'ash a', 'aba', 'asha nagar', 'NA', 'n/a', 'na ', 'No Data', 'no-data', '', ' ', 'nodata', 'a', 'b', 'ab', 'a b', '\u0130', '\u00e9', 'e\u0301', '\U0001f600', '\uffff', 'a\xa0b', 'high', 'High', 'LOW', 'medium', 'very high', 'z', 'Z\t', *KINDS[:3], 'Agri Impact - HH, Community']
def made(r):
    near = lambda *l: r.choice(l); kind = near(*SHAPES); few = lambda n=7: range(near(0, 1, 2, 3, n, n)); name = lambda: None if r.random() < .1 else near(*NAMES) if r.random() < .8 else ''.join(near(*'ab -_NHhigZ\u00a0') for _ in range(r.randrange(5))); gap = lambda *l: near(*l, *l, M)
    some = lambda t: None if r.random() < .08 else t
    if kind == 3: q = ask(3, [], [[None if r.random() < .05 else near(*STAMPS) if r.random() < .6 else ''.join(near(near('', '', '', ' '), *'0123') + near('1', '2', '9', '3') if i % 2 == 0 else near('-', '-', '-', '/', '', ' ', '-may-', '-Jun-') for i in range(5)) + near('', '19', ' ', 'T'), near(name(), *KINDS)] for _ in few()])
    elif kind == 4:
        a = near(1900, 1999, 2019, 2099, 2196); day = datetime.date(a, near(1, 5, 6), near(1, 30, 15, 28)); l = []
        for _ in range(near(0, 1, 5, 20, 60)): n = near(14, 14, 14, 1, 31, 7, 30, r.randrange(1, 32)); l.append([day.year, day.month, day.day, n, gap(5, 0, 7, -3, r.randrange(-99, 99), KEY)]); day += datetime.timedelta(n + near(0, 0, 0, 0, 1, 30) - (r.random() < .002))
        q = ask(4, [a, a + near(0, 1, 2, 3), r.randrange(2), r.randrange(2), r.randrange(2)], l)
    elif kind == 5: v = lambda: r.randrange(1, 9); q = ask(5, [near(1700, 0, 5000, 10_000), near(3300, 0, 2500), r.randrange(2), r.randrange(2)], [[near(v(), v(), v(), M, 0, -4)] for _ in few(12)], some([[v(), gap(100, 100, 100, 100, 0), gap(17, 18, 50, 25), gap(33, 34, 25, 50, 51)] for _ in few(9)]))
    elif kind == 6: v = lambda: r.randrange(1, 9); q = ask(6, [near(1, 3, 6), r.randrange(2)], [[k] for k in r.sample(range(1, 11), near(0, 2, 6))] + ([[1]] if r.random() < .03 else []), some([[r.randrange(1, 8), None if r.random() < .06 else [near(v(), v(), v(), v(), 0, M) for _ in few(5)]] for _ in few(6)]), some([[r.randrange(1, 8), gap(0, 1)] for _ in few(6)]))
    elif kind == 7: q = ask(7, [near(300_000, 0, 10 ** 6)], [[gap(300_000, 300_001, 0, 10 ** 6), gap(300_000, 300_001, 1), gap(-1, 0, 1)] for _ in few()])
    elif kind == 8: q = ask(8, [r.randrange(3), near(5, 0), near(5, 9, KEY), r.randrange(2)], [[gap(0, 4, 5, 6, 9, 10), near(name(), 'high', ' Low', 'MEDIUM', None)] for _ in few()])
    elif kind == 9: q = ask(9, [near(0, 5), near(0, 5, 20_015_114)], [[gap(0, 4, 5, 6), gap(0, 4, 5, 6)] for _ in few()])
    elif kind == 10: q = ask(10, [], [[name(), near(None, name(), 'pond')] for _ in few(12)])
    elif kind == 11: q = ask(11, [near(0, 5000, 50)], [[near(*[0, 50, 49, 200_000, 200_000, 400_000, 150] * 2, M, 10 ** 6)] for _ in few(6)] or [[999_950]])
    elif kind == 12: W = near(1, 3, 5); q = ask(12, [W], some([[r.randrange(1, 6), near(0, 1, 1), [r.randrange(1, W + 1) for _ in few(4)]] for _ in few(9)]))
    elif kind == 13: q = ask(13, [], [[near(0, 0, 0, 1, 5, M) for _ in range(4)] for _ in few()])
    elif kind == 14: q = ask(14, [], [[gap(r.randrange(10 ** 11), r.randrange(20_000), 5000, 0, 10 ** 11)] for _ in few()])
    else: q = ask(15, [r.randrange(3)], [[near(1, 2), near(1, 2, 3, 4, 5, M), near(0, 0, 0, 1)] for _ in few(12)])
    if r.random() < .22:  # one or two words are changed, one left out, or one put in
        for _ in range(near(1, 1, 2)):
            i = r.randrange(len(q)); how = r.random(); v = near(0, 1, 2, -1, M, M - 1, 3, 4, KEY, KEY + 1, 10 ** 11 + 1, 'x', '1.5', 1001, 10 ** 7 + 1, 10 ** 8 + 1, 10 ** 6 + 1, 0xd800)
            q = q[:i] + ([v] if how < .8 else [] if how < .9 else [v, q[i]]) + q[i + 1:]
            if not q: break
    return q
