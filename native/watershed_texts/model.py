"""The rule a third time, in Python and in its own way, for the tests: examples.py compares it with the program on inputs made by chance.

A cell is (value, reason), with None for the letter M. Each section is a function that gives an answer as a flat list of values, or a refusal as a number:
2 no question, 11 Argument, 12 Size, 13 Range. `line` writes the words of a question. Fractions are exact, logarithms have 150 digits."""
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as F
from math import isqrt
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
# Figures 1 to 13 of the published table, and its eight patterns. 1 ha is 10^8 square centimetres.
HA = 10**8
KINDS = [0]*10+[1, 1, 0]
PUBLISHED = [(1, [(1, 2, (0, 1)), (2, 1, (-1, 1))]), (1, [(3, 5, (2, 1)), (4, 5, (2, 1))]), (1, [(5, 4, (30, 100)), (6, 1, (-1, 1))]), (1, [(7, 3, (30*HA, 1)), (8, 3, (30*HA, 1))]),
             (1, [(9, 3, (50*HA, 1))]), (1, [(10, 5, (1, 1))]), (0, [(11, 3, (17, 1)), (12, 3, (33, 1))]), (0, [(13, 4, (100, 1))])]
def words(*l):
    out = []
    for x in l: out += words(*x) if isinstance(x, (list, tuple)) else ['M' if x is None else str(x)]
    return out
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
    else: a = l
    return ' '.join(words(kind, *a))
SECTIONS = {3: group, 4: circle, 5: side, 6: largest, 7: mix, 8: parts, 9: drought, 10: water, 11: latest, 12: patterns, 120: patterns}
def answer(kind, *l):
    a = SECTIONS[kind](*l); return str(a) if isinstance(a, int) else ' '.join(words(0, a))
