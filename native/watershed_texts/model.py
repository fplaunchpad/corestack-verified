"""The rule a third time, in Python and in its own way, for the tests: examples.py compares it with the program on inputs made by chance.

A cell is (value, reason), with None for the letter M. Each section is a function that gives an answer as a flat list of values, or a refusal as a number:
2 no question, 11 Argument, 12 Size, 13 Range. `line` writes the words of a question. Fractions are exact, logarithms have 150 digits."""
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as F
from math import isqrt
import resource
getcontext().prec = 160
A14, NO = 10**14, (None, 5)
def angle(n, unit=10**80):
    """The angle whose tangent is 1 / n, in units of 10^-80: 1/n - 1/(3 n^3) + 1/(5 n^5) - ..."""
    power, k, total = unit//n, 1, 0
    while power: total += power//k if k % 4 == 1 else -(power//k); power //= n*n; k += 2
    return total
# Machin: a quarter of pi is four times the angle of 1/5 less that of 1/239. Good to more than 75 digits, and no digit of it stands in this folder's proofs.
PI = F(4*(4*angle(5)-angle(239)), 10**80)
def R(a, b=1): return (2*F(a)/F(b)+1)//2
def fig(why, v): return (None, why) if why else (int(v), 0)
def first(cells): return next((r for _, r in cells if r), 0)
def flat(*figures): return [x for f in figures for x in f]
def holds(op, x, y): return [x == y, x != y, x > y, x < y, x >= y, x <= y][op-1]
def bad(cells, low, high): return any(not 0 <= r <= 5 or (v is None) == (r == 0) or v is not None and not low <= v <= high for v, r in cells)
def gapped(cells, gaps):
    """The reason of a figure over a list with gaps, and the known values."""
    known = [v for v, r in cells if not r]
    return (5 if not cells else 0 if gaps and known else first(cells)), known
def group(op, limit, c, d, edge, gaps, members):
    if not (1 <= op <= 6 and -A14 <= limit <= A14 and 1 <= d <= 1000 and 0 <= c <= d and edge in (0, 1) and gaps in (0, 1)): return 11
    if members is None: return flat(*[(None, 1)]*5)
    if len(members) > 10**7: return 12
    if bad(members, -A14, A14): return 13
    why, known = gapped(members, gaps); h = sum(holds(op, x, limit) for x in known); k = len(known); quorum = F(c, d)
    return flat((len(members), 0), (k, 0), (h, 0), fig(why, why or R(10**6*h, k)), fig(why, why or (F(h, k) > quorum if edge else F(h, k) >= quorum)))
def circle(p, a):
    if bad([p], 0, 10**10) or bad([a], 0, A14): return 13
    why = first([p, a]) or (5 if a[0] == 0 else 0)
    # 10 P / (2 sqrt(pi A)) + 1/2, from the square of it
    return flat(fig(why, why or (isqrt(int(100*p[0]**2/(PI*a[0])))+1)//2))
def side(axis, lon, lat, x, y):
    if axis not in (0, 1): return 11
    if bad([lon, x], -180*10**9, 180*10**9) or bad([lat, y], -90*10**9, 90*10**9): return 13
    if first([lon, lat, x, y]): return flat((None, first([lon, lat, x, y])))
    e, n = (x[0] > lon[0])-(x[0] < lon[0]), (y[0] > lat[0])-(y[0] < lat[0])
    return [0 if not axis and 0 in (e, n) else [(0, 0), (0, 1), (1, 1), (1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0), (-1, 1)].index((e, n)), 0]
def largest(least, top, areas):
    if not (0 <= least <= A14 and 0 <= top <= 10**6): return 11
    if areas is None: return flat(*[(None, 1)]*4)
    if len(areas) > 10**6: return 12
    if bad(areas, 0, A14): return 13
    big = sorted((-v, i+1) for i, (v, r) in enumerate(areas) if not r and v >= least)
    return [len(areas), 0, len(big), 0, sum(r > 0 for _, r in areas), 0, int(0 < top < len(big) and big[top-1][0] == big[top][0]), 0]+[i for _, i in big[:top]]
def divergence(a, b):
    s, t, d = sum(a), sum(b), Dec(0)
    for x, y in zip(a, b):
        p, q = Dec(x)/s, Dec(y)/t
        for u in (p, q):
            if u: d += u*(u/((p+q)/2)).ln()/2
    return d
def mix(on, limit, a, b):
    if on not in (0, 1) or not 0 <= limit <= 1000: return 11
    if len(a) != 5 or len(b) != 5: return 12
    if bad(a+b, 0, 10**6): return 13
    v, w = [x or 0 for x, _ in a], [x or 0 for x, _ in b]; why = first(a+b) or (0 if sum(v) and sum(w) else 5); out = [None, why]
    if not why:
        t = Dec(limit)/1000
        out = [int(divergence(v, w) > (t if on else t*t)) if limit else int(any(F(x, sum(v)) != F(y, sum(w)) for x, y in zip(v, w))), 0]
    for cells, l in ((a, v), (b, w)):
        why = first(cells) or (0 if sum(l) else 5); order = sorted(range(5), key=lambda i: (-l[i], i))
        out += flat(fig(why, order[0]+1), fig(why, order[1]+1), fig(why, l.count(max(l))))
    return out
def parts(op, limit, whole, l):
    if not (1 <= op <= 6 and 0 <= limit <= 10**16): return 11
    if not 1 <= len(l) <= 100: return 12
    if bad([whole]+l, 0, A14): return 13
    s = sum(v or 0 for v, _ in l); t = whole[0]; one, two = first(l), first(l+[whole])
    def share(names, x): why = first(names+[whole]) or (5 if t == 0 else 0); return fig(why, why or R(10**6*x, t))
    rest = max(0, (t or 0)-s)
    return flat(fig(one, s), fig(one, holds(op, s, limit)), fig(two, rest), fig(two, s > (t or 0)), *[share([c], c[0] or 0) for c in l], share(l, s), share(l, rest))
def drought(weeks, edge, gaps, limit, ratio, on, years):
    if not (0 <= weeks <= 100 and 0 <= limit <= A14 and {edge, gaps, ratio, on} <= {0, 1}): return 11
    if len(years) > 200: return 12
    if any(bad(y[:2], 0, 100) or bad(y[2:], -A14, A14) for y in years): return 13
    lead = 0 if gaps else first([c for y in years for c in y[:2]]); groups = [], []; none = 0; out = []; means = []; drops = []; falls = []
    for y in years:
        if first(y[:2]): none += 1
        else: total = y[0][0]+y[1][0]; groups[0 if (total > weeks if edge else total >= weeks) else 1].append(y[2:])
    for g in groups:
        def used(columns):
            rows = [[y[c] for c in columns] for y in g]; ok = [[v for v, _ in r] for r in rows if not first(r)]
            return lead or (5 if not g else 0 if gaps and ok else first([c for r in rows for c in r])), ok
        ra, a = used([0]); rb, b = used([1]); r, ab = used([0, 1]); sa = sum(x for x, _ in ab); sb = sum(x for _, x in ab)
        some = [F(y, x) for x, y in ab if x > 0]; quotient = r or (5 if sa <= 0 else 0); rp = quotient if not ratio else r or (0 if some else 5)
        mean = F(sum(x for x, in a), len(a)) if a else 0
        out += [len(g), *fig(ra, R(mean)), len(a), *fig(ra, (mean > 0)-(mean < 0)), len(a), *fig(rb, rb or R(sum(x for x, in b), len(b))), len(b),
                *fig(rp, rp or R(10**6*sum(some)/len(some) if ratio else F(10**6*sb, sa))), len(ab), *fig(quotient, quotient or R(10**6*(sa-sb), sa)), len(ab)]
        means.append((ra, mean)); drops.append((quotient, 0 if quotient else F(sa-sb, sa))); falls.append((r, F(sa-sb, len(ab)) if ab else 0))
    (r1, m1), (r2, m2) = means; why = r1 or r2; e = m2-m1; (r3, d1), (r4, d2) = falls if on else drops
    return [none]+out+flat(fig(why, R(e)), fig(why, e > limit), fig(why or (5 if m2 <= 0 else 0), why or m2 <= 0 or R(10**6*e, m2)), fig(r3 or r4, (d1 > d2)-(d1 < d2)))
def water(zero, flat_, balance, trend, aquifer, stage):
    if not {zero, flat_} <= {0, 1}: return 11
    if bad([balance], -A14, A14) or bad([trend], -1, 1) or bad([aquifer], 0, 1) or bad([stage], 0, 4): return 13
    why = first([balance, trend]); b, t = balance[0] or 0, trend[0] or 0
    row = 0 if b > 0 or b == 0 and not zero else 1 if b == 0 else 2; column = 0 if t > 0 else 1 if t == 0 and flat_ else 2
    if aquifer == (0, 0): text = (0, 0)
    else: why2 = first([aquifer, stage]) or (5 if stage[0] == 4 else 0); text = fig(why2, (stage[0] or 0)+1)
    return flat(fig(why, 3*row+column+1), text)
def latest(w, filled, years, W, table, sums):
    """`table` has for each column its years, and for each year the cells of all watersheds."""
    C = len(table); Y = len(table[0]) if table else 0
    if not (1 <= w <= W and {filled, years} <= {0, 1}) or any(not 1 <= c <= C for s in sums for c in s) or any(len(set(s)) < len(s) for s in sums): return 11
    if not (W <= 10**5 and 1 <= C <= 20 and 1 <= Y <= 100 and len(sums) <= 20 and all(sums)): return 12
    if bad([c for f in table for y in f for c in y], -A14, A14): return 13
    full = [{i+1 for i, y in enumerate(f) if any(r == 0 and (filled or v) for v, r in y)} for f in table]; shared = max(set.intersection(*full), default=0); out = []; figures = []
    for f, ok in zip(table, full):
        y = shared if years else max(ok, default=0); c = f[y-1][w-1] if y else (None, 1 if all(r == 1 for l in f for _, r in l) else 5); figures.append(c); out += [y, *c]
    for s in sums: l = [figures[c-1] for c in s]; out += fig(first(l), sum(v or 0 for v, _ in l))
    return out
def patterns(unknown, kinds, table, sheds):
    """A cell is ((up, down), reason), a figure of the kind any is a reason or a list of cells, and a pattern (counted, [(figure, op, (up, down)), ...])."""
    top = 10**300; out = []
    def is_fraction(f): return -top <= f[0] <= top and 1 <= f[1] <= top
    if unknown not in (0, 1) or any(c not in (0, 1) or any(not 1 <= f <= len(kinds) or not 1 <= op <= 6 or not is_fraction(l) for f, op, l in cs) for c, cs in table): return 11
    if len(sheds) > 10**5 or not 1 <= len(kinds) <= 1000 or len(table) > 100 or any(not 1 <= len(cs) <= 20 for _, cs in table) or any(isinstance(x, list) and len(x) > 10**4 for s in sheds for x in s): return 12
    def wrong(c): return not 0 <= c[1] <= 5 or (c[0] is None) == (c[1] == 0) or c[0] is not None and not is_fraction(c[0])
    if any(not 1 <= x <= 5 if isinstance(x, int) else any(map(wrong, x)) if isinstance(x, list) else wrong(x) for s in sheds for x in s): return 13
    for s in sheds:
        intensity = open_ = 0
        for counted, cs in table:
            states = []
            for f, op, l in cs:
                x = s[f-1]; test = lambda c: holds(op, F(*c), F(*l))
                if isinstance(x, int): state = None, x
                elif isinstance(x, list): state = (1, 0) if any(c and test(c) for c, _ in x) else fig(first(x), 0)
                else: state = (int(test(x[0])), 0) if x[0] else x
                states.append((0, 0) if state[1] and unknown else state)
            p = (0, 0) if (0, 0) in states else fig(first(states), 1); out += [*p, states.count((1, 0))]; intensity += bool(counted) and p == (1, 0); open_ += bool(counted) and p[1] > 0
        out += [intensity, open_]
    return out
# Sections 15 to 17. An entry of a row is a pair (x, y) of cells, and a figure is (reason, fraction).
def used(l): return [(x[0], y[0]) for x, y in l if not x[1] and not y[1]]
def why_row(gaps, l): return 5 if not l else 0 if gaps and used(l) else first([c for e in l for c in e])
def sign(x): return (x > 0)-(x < 0)
def trend(crit, v):
    """-1, 0 or 1. The two sides of the test are compared as fractions, V as a sum over the different values."""
    s = sum(sign(b-a) for i, a in enumerate(v) for b in v[i+1:]); n = len(v)
    V = n*(n-1)*(2*n+5)-sum(v.count(x)*(v.count(x)-1)*(2*v.count(x)+5) for x in set(v))
    return 0 if not s or F(18*(abs(s)-1)**2) <= F(crit, 10**8)*V else sign(s)
def row(how, gaps, crit, l):
    """The reason, A, B and k."""
    u = used(l); k = len(u); why = why_row(0 if how == 7 else gaps, l); a, b = 0, 1
    if how == 1: a = sum(x*y for x, y in u)
    elif how in (2, 3): a, b = sum(x*y if how == 2 else x for x, y in u), sum(y for _, y in u)
    elif how == 4:
        some = [(x, y) for x, y in u if y > 0]; whole = 1
        for _, y in some: whole *= y
        a, b = sum(x*(whole//y) for x, y in some), len(some)*whole
    elif how == 5: v = [x for x, _ in u]; a = min(v, key=lambda x: (-v.count(x), x), default=0)
    elif k < 5: b = 0
    else: v = [x for x, _ in u]; a = trend(crit, v if how == 6 else [sum(v[:i+1]) for i in range(k)])
    return why or (0 if b else 5), a, b, k
def ones(l): return [(c, (1, 0)) for c in l]
def cell(f, scale=1): why, a, b, _ = f; return fig(why, why or R(scale*a, b))
def rows(c, how, gaps, scale, crit, n, table):
    if not (1 <= how <= 7 and gaps in (0, 1) and 1 <= scale <= 10**6 and 0 <= crit <= 10**9) or c == 2 and (how > 4 or any((e[1][0] or 0) < 0 for r in table for e in r)): return 11
    if not (1 <= len(table) <= 10**6 and n <= (100 if how == 4 else 1000 if how > 4 else 10**6)): return 12
    if bad([x for r in table for e in r for x in e], -A14, A14): return 13
    out = []
    for r in table: f = row(how, gaps, crit, r if c == 2 else ones(e[0] for e in r)); out += [*cell(f, scale), *((None, None) if f[0] else f[1:3]), f[0], f[3]]
    return out
NAMES = {'hard rock': 0, 'alluvium': 1, 'alluvial': 1}, {'safe': 0, 'semi critical': 1, 'critical': 2, 'over exploited': 3, 'not assessed': 4, 'not accessed': 4}
def code(table, name):
    if isinstance(name, int): return None, name
    small = ''.join(chr(ord(c)+32) if 'A' <= c <= 'Z' else ' ' if c in '-_\t\n\r' else c for c in (x if isinstance(x, str) else chr(x) for x in name)); text = ' '.join(w for w in small.split(' ') if w)
    return (None, 4) if text in ('', 'no data') else (NAMES[table][text], 0) if text in NAMES[table] else (None, 5)
def refused_names(l):
    """A name is a reason or a text. A text can be a list of the numbers of its characters, also of numbers that are none."""
    if any(not isinstance(n, int) and len(n) > 1000 for n in l): return 12
    if any(not 1 <= n <= 5 if isinstance(n, int) else any(not 0 <= (ord(c) if isinstance(c, str) else c) <= 1114111 for c in n) for n in l): return 13
def names(table, l):
    if table not in (0, 1): return 11
    if not 1 <= len(l) <= 10**5: return 12
    if (r := refused_names(l)): return r
    return flat(*[x for n in l for x in (code(table, n), (code(table, n)[0], None if code(table, n)[1] else 1), (code(table, n)[1],))])
# Of each entry: its cells once and in a year, each with its range, and whether it has years. A watershed is (once, years), and `w` its number.
WEEKS, AMOUNT, AREA, SHARE = (0, 100), (-A14, A14), (0, A14), (0, 10**6)
CELLS = {307: ([], [AMOUNT]), 305: ([AREA], [AREA]), 311: ([AREA], [AMOUNT]), 316: ([AREA], [AREA]*2), 308: ([], [WEEKS]*2+[AMOUNT]*5), 306: ([AREA], [AREA]*4+[WEEKS]*2), 304: ([AREA], [AREA]*3), 300: ([SHARE]*6+[(0, 3)], None),
         312: ([], [WEEKS]*3), 313: ([WEEKS, AREA]+[SHARE]*5, None), 298: ([AREA]+[SHARE]*5, None), 297: ([], [AMOUNT])}
def flag(x): return x in (0, 1)
def quorum(c, d): return 1 <= d <= 1000 and 0 <= c <= d
ARGUMENTS = {307: lambda W, turn, gaps, crit, zero, flat_: turn in (1, 2) and flag(gaps) and 0 <= crit <= 10**9 and flag(zero) and flag(flat_), 305: lambda W, least, gaps, crit: 0 <= least <= A14 and flag(gaps) and 0 <= crit <= 10**9,
             311: lambda W, turn, gaps, crit, unknown, unrated: turn in (1, 2) and flag(gaps) and 0 <= crit <= 10**9 and flag(unknown) and flag(unrated), 316: lambda W, gaps, crit, unknown, c, d: flag(gaps) and 0 <= crit <= 10**9 and flag(unknown) and quorum(c, d),
             308: lambda W, weeks, edge, gaps, ratio: 0 <= weeks <= 100 and flag(edge) and flag(gaps) and flag(ratio), 306: lambda W, w, filled, gaps, weeks, edge, on, crit: 1 <= w <= W and flag(filled) and flag(gaps) and 0 <= weeks <= 100 and flag(edge) and on in (0, 1, 2) and 0 <= crit <= 10**9,
             304: lambda W, gaps, low, high, c, d: flag(gaps) and 0 <= low <= 10**6 and 0 <= high <= 10**6 and quorum(c, d), 300: lambda W, trees, shrubs, farms, single: all(0 <= x <= 10**6 for x in (trees, shrubs, farms)) and flag(single), 312: lambda W, weeks, edge: 0 <= weeks <= 100 and flag(edge),
             313: lambda W, gaps, weigh: flag(gaps) and flag(weigh), 298: lambda W, w, on, limit, gaps: 1 <= w <= W and flag(on) and 0 <= limit <= 1000 and flag(gaps), 297: lambda W, gaps, *limits: flag(gaps) and all(0 <= x <= A14 for x in limits)}
def exact(f): return ((f[1], f[2]) if not f[0] else None, f[0])
def state(unknown, *conditions):
    """Section 12 for one watershed whose figures are fractions, one for each condition (figure, op, limit)."""
    return tuple(patterns(unknown, [0]*len(conditions), [(1, [(i+1, op, l) for i, (_, op, l) in enumerate(conditions)])], [[c for c, _, _ in conditions]])[:2])
def ground(turn, gaps, crit, zero, flat_, sheds):
    out, steps = [], []
    for _, years in sheds:
        l = ones(y[0] for y in years); total, change = row(1, gaps, crit, l), row(5+turn, gaps, crit, l); why = total[0] or change[0]
        out += flat(fig(why, why or 3*(0 if total[1] > 0 or total[1] == 0 and not zero else 1 if total[1] == 0 else 2)+(0 if change[1] > 0 else 1 if change[1] == 0 and flat_ else 2)+1))
        steps += [*cell(total), *cell(row(2, gaps, crit, l)), *cell(change), total[3]]
    return out+steps
def bodies(least, gaps, crit, sheds):
    trends = [cell(row(6, gaps, crit, ones(y[0] for y in years))) for _, years in sheds]; large = group(3, least, 0, 1, 0, 1, [once[0] for once, _ in sheds]); falls = group(1, -1, 0, 1, 0, gaps, trends)
    return [large[4], *falls[6:8], large[2], falls[4], falls[2]]+flat(*trends)
def marked(gaps, states, sheds):
    l = [(s, once[0]) for s, (once, _) in zip(states, sheds)]; return flat(cell(row(1, gaps, 0, l)), cell(row(2, gaps, 0, l), 10**6))
def stress(turn, gaps, crit, unknown, unrated, labels, sheds):
    states, steps = [], []
    for (_, years), aquifer, class_ in zip(sheds, labels[::2], labels[1::2]):
        change = row(5+turn, gaps, crit, ones(y[0] for y in years)); a, c = code(0, aquifer), code(1, class_)
        states.append(state(unknown, ((None, 4) if unrated and c == (4, 0) else (c[0] is not None and (c[0], 1) or None, c[1]), 2, (0, 1)), (exact(change), 1, (-1, 1))))
        steps += flat(states[-1], tuple(water(0, 0, (0, 0), (0, 0), a, c)[2:]), c, cell(change))
    return marked(gaps, states, sheds)+steps
def risk(gaps, crit, unknown, c, d, sheds):
    states, steps = [], []
    for _, years in sheds: part, whole = row(4, gaps, crit, [tuple(y) for y in years]), row(6, gaps, crit, ones(y[1] for y in years)); states.append(state(unknown, (exact(part), 4, (c, d)), (exact(whole), 1, (-1, 1)))); steps += flat(states[-1], cell(part, 10**6), cell(whole))
    return marked(gaps, states, sheds)+steps
def seasons(weeks, edge, gaps, ratio, sheds):
    out, none = [], []
    for _, years in sheds:
        change = [(cell(row(1, 0, 0, ones(y[4:]))),) for y in years]; rain = drought(weeks, edge, gaps, 0, ratio, 0, [y[:4] for y in years]); level = drought(weeks, edge, gaps, 0, ratio, 0, [[*y[:2], (c[0] and max(-A14, min(A14, c[0])), c[1]), (0, 0)] for y, (c,) in zip(years, change)])
        # The change of a year can be three times as large as section 9 takes, so its mean and its sign are made here from the years of the group.
        for g in (0, 1):
            at = 1+16*g; mine = [c for y, (c,) in zip(years, change) if not first(y[:2]) and (y[0][0]+y[1][0]-(weeks if edge else weeks-1) > 0) == (g == 0)]
            why = level[at+2]; known = [v for v, r in mine if not r]; mean = F(sum(known), len(known) or 1); out += [rain[at], *rain[at+1:at+4], *fig(why, why or R(mean)), len(known), *fig(why, sign(mean)), len(known), *rain[at+10:at+13]]
        none.append(rain[0])
    return out+none
def surface(w, filled, gaps, sheds):
    whole = [[s[1][y][3] for s in sheds] for y in range(len(sheds[0][1]))]; year, *figure = latest(w, filled, 0, len(sheds), [whole], []); area = sheds[w-1][0][0]; figure = tuple(figure)
    share = lambda l: cell(row(3, gaps, 0, l), 10**6)
    return [year, *flat(figure, share([(figure, area)]), *[share([(y[i], area) for y in sheds[w-1][1]]) for i in (1, 2)], *[share([(s[1][y][i], s[1][y][3]) for s in sheds]) for y in range(len(whole)) for i in range(3)])]
def surface_and_falls(w, filled, gaps, weeks, edge, on, crit, sheds):
    years = sheds[w-1][1]; start = surface(w, filled, gaps, sheds); t = cell(row(6, gaps, crit, ones(y[0] for y in years))); falls = []; counts = []
    said = lambda by: drought(weeks, edge, gaps, 0, 0, by, [[*y[4:], *y[:2]] for y in years]); one = said(0)
    # Section 9 has the fall as an area in no figure, so it is made here from the years of the group.
    for g in (0, 1):
        mine = [y[:2] for y in years if not first(y[4:]) and (y[4][0]+y[5][0]-(weeks if edge else weeks-1) > 0) == (g == 0)]; both = [a[0]-b[0] for a, b in mine if not a[1] and not b[1]]
        why = (0 if gaps else first([c for y in years for c in y[4:]])) or (5 if not mine else 0 if gaps and both else first([c for y in mine for c in y])); counts.append(len(mine)); falls += [*one[14+16*g:17+16*g], *fig(why, why or R(sum(both), len(both)))]
    return start[:9]+falls+(list(t) if t[1] and on == 2 else said(int(t[0] == 1) if on == 2 else on)[-2:])+list(t)+counts+[one[0]]+start[9:]
def crops(gaps, low, high, c, d, sheds):
    classes = []; shares = []
    for once, years in sheds:
        why, a, b, _ = row(3, gaps, 0, [(y[1], once[0]) for y in years]); classes.append(fig(why, why or (1 if F(a, b)*10**6 <= low else 3 if F(a, b)*10**6 >= high else 2)))
    for y in range(len(sheds[0][1])):
        l = [[*s[1][y], s[0][0]] for s in sheds]; whole = [[v for v, _ in r] for r in l if not first(r)]; land = sum(r[3] for r in whole); why = 0 if gaps and whole else first([c for r in l for c in r]); why = why or (0 if land else 5)
        parts_ = [sum(r[i] for r in whole) for i in range(3)]; shares += [fig(why, why or R(10**6*x, land)) for x in (*parts_, max(0, land-sum(parts_)))]
    each = [group(1, v, c, d, 0, gaps, classes) for v in (1, 2, 3)]; why = each[0][9]
    return flat(fig(why, next((v for v, e in zip((1, 2, 3), each) if e[8] == 1), 0)))+[e[4] for e in each]+flat(*shares, *classes)
def advice(trees, shrubs, farms, single, sheds):
    out, steps = [], []; whole = lambda c: (None if c[1] else (c[0], 1), c[1])
    for once, _ in sheds:
        crops = row(1, 0, 0, ones(c for i, c in enumerate(once[2:6]) if single or i != 1)); above = exact(crops), 3, (farms, 1)
        out += [*state(0, (whole(once[0]), 3, (trees, 1))), *state(0, (whole(once[1]), 3, (shrubs, 1))), *state(0, (whole(once[6]), 2, (0, 1)), (whole(once[6]), 2, (2, 1)), above)]; steps += [*cell(crops), *state(0, above)]
    return out+steps
def rain(gaps, first_, second, third, fourth, sheds):
    means = [row(2, gaps, 0, ones(y[0] for y in years)) for _, years in sheds]
    return flat(*[fig(why, why or sum(F(a, b) >= l for l in (first_, second, third, fourth))) for why, a, b, _ in means])+[x for f in means for x in (*cell(f), f[3])]
def weighted(weeks, edge, sheds):
    out = []
    for _, years in sheds:
        for y in years: why = first(y[1:]); out += flat(cell(row(2, 0, 0, [(x, (i, 0)) for i, x in enumerate(y, 1)]), 10**4), fig(why, why or drought(weeks, edge, 0, 0, 0, 0, [[*y[1:], (0, 0), (0, 0)]])[1]))
    return out
def landform(gaps, weigh, sheds):
    codes = [s[0][0] for s in sheds]; best = row(5, gaps, 0, ones(codes)); known = [v for v, r in codes if not r]
    return flat(cell(best), *[cell(row(2, gaps, 0, [(s[0][i], s[0][1] if weigh else (1, 0)) for s in sheds])) for i in range(2, 7)])+[0 if best[0] else known.count(best[1]), len(known)]
def apart(w, on, limit, gaps, sheds):
    means = [cell(row(2, gaps, 0, [(s[0][i], s[0][0]) for s in sheds])) for i in range(1, 6)]; return mix(on, limit, sheds[w-1][0][1:], means)+flat(*means)
ENTRIES = {307: ground, 305: bodies, 311: stress, 316: risk, 308: seasons, 306: surface_and_falls, 304: crops, 300: advice, 312: weighted, 313: landform, 298: apart, 297: rain}
def entry(e, Y, arguments, sheds, *labels):
    """`labels` are the names of 311, two for each watershed."""
    once, yearly = CELLS[e]; W = len(sheds)
    if not ARGUMENTS[e](W, *arguments): return 11
    if not (1 <= W <= 10**5 and (1 <= Y <= 100 if yearly else Y == 0)): return 12
    refused = refused_names(labels[0]) if labels else None
    if refused == 12: return 12
    if refused or any(bad([c], *r) for a, years in sheds for l, ranges in ((a, once), *((y, yearly) for y in years)) for c, r in zip(l, ranges)): return 13
    return ENTRIES[e](*arguments, *labels, sheds)
# Figures 1 to 13 of the published table, and its eight patterns. 1 ha is 10^8 square centimetres.
HA = 10**8
KINDS = [0]*10+[1, 1, 0]
PUBLISHED = [(1, [(1, 2, (0, 1)), (2, 1, (-1, 1))]), (1, [(3, 5, (2, 1)), (4, 5, (2, 1))]), (1, [(5, 4, (30, 100)), (6, 1, (-1, 1))]), (1, [(7, 3, (30*HA, 1)), (8, 3, (30*HA, 1))]),
             (1, [(9, 3, (50*HA, 1))]), (1, [(10, 5, (1, 1))]), (0, [(11, 3, (17, 1)), (12, 3, (33, 1))]), (0, [(13, 4, (100, 1))])]
def words(*l):
    out = []
    for x in l: out += words(*x) if isinstance(x, (list, tuple)) else ['M' if x is None else str(x)]
    return out
def spelled(l): return [[0, n] if isinstance(n, int) else [1, len(n), [ord(c) if isinstance(c, str) else c for c in n]] for n in l]
def line(kind, *l):
    """The words of a question of a section, from the same arguments as its function."""
    if kind == 3: *a, m = l; a += [int(m is not None), len(m or []), m or []]
    elif kind == 6: least, top, m = l; a = [least, top, int(m is not None), len(m or []), m or []]
    elif kind == 7: on, limit, x, y = l; a = [on, limit, len(x), len(y), x, y]
    elif kind == 8: op, limit, whole, x = l; a = [op, limit, len(x), whole, x]
    elif kind == 9: *a, y = l; a += [len(y), y]
    elif kind == 11: w, filled, years, W, table, sums = l; a = [w, filled, years, W, len(table), len(table[0]) if table else 0, len(sums), table, [[len(s), s] for s in sums]]
    elif kind in (12, 120):
        unknown, kinds, table, sheds = l
        def cell(c): return [c[0] or (None, None), c[1]]
        rows = [[cell(x) if isinstance(x, tuple) else [0, x] if isinstance(x, int) else [1, len(x), [cell(c) for c in x]] for x in s] for s in sheds]
        a = [unknown, len(sheds), rows] if kind == 120 else [unknown, len(sheds), len(kinds), len(table), kinds, [[c, len(cs), cs] for c, cs in table], rows]
    elif kind == 15: c, *a, n, table = l; a = [c, *a, len(table), n, [e[:c] for r in table for e in r]]
    elif kind == 16: table, x = l; a = [table, len(x), spelled(x)]
    elif kind == 17: e, Y, arguments, sheds, *labels = l; a = [e, len(sheds), Y, arguments, *map(spelled, labels), sheds]
    else: a = l
    return ' '.join(words(kind, *a))
def large_stack():
    """Programs started from here may use as much stack as the system lets the caller have. On x86_64 Linux the program has no more than this limit, and a line of 1,000,000 cells needs 65 MB."""
    _, most = resource.getrlimit(resource.RLIMIT_STACK)
    try: resource.setrlimit(resource.RLIMIT_STACK, (most, most))
    except (ValueError, OSError): pass
SECTIONS = {3: group, 4: circle, 5: side, 6: largest, 7: mix, 8: parts, 9: drought, 10: water, 11: latest, 12: patterns, 120: patterns, 15: rows, 16: names, 17: entry}
def answer(kind, *l):
    a = SECTIONS[kind](*l); return str(a) if isinstance(a, int) else ' '.join(words(0, a))
