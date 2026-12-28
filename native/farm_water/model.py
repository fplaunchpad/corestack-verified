"""The rule once more in Python, on fractions, written from its words and not from the proofs. A test, for other ways of saying the same.
model(line) gives the line that is expected; model_maps(numbers) the reason, or the values and places."""
import calendar, math, random
from fractions import Fraction as F
M = -10 ** 18
R = lambda q: math.floor(q + F(1, 2))
K = dict(enumerate([2019969684, 3440359873, 5680578163, 8140359873, 10160608479, 11200000000, 10980030316, 9559640127, 7319421837, 4859640127, 2839391521, 1800000000], 1))
odd = lambda v, low, high: v != M and not low <= v <= high

def section3(gaps, y, x, *aet):
    if not 1900 <= y <= 2098: return [31]
    if len(aet) != 12: return [32]
    if any(odd(a, 0, 10 ** 6) for a in aet): return [33]
    if odd(x, 0, 30000): return [34]
    when = [(y, m) for m in range(7, 13)] + [(y + 1, m) for m in range(1, 7)]
    w = [None if M in (a, x) else a * 10 ** 10 + x * K[m] for a, (_, m) in zip(aet, when)]
    days = [calendar.monthrange(*t)[1] for t in when]; known = [(v, d) for v, d in zip(w, days) if v is not None]
    s = sum(v * d for v, d in known); t = sum(d for _, d in known)
    year = None if not known or gaps == 1 and len(known) < 12 else F(s * sum(days), t) if gaps == 2 else F(s)
    # The exact year is given over the days of the known months, and not in lowest terms.
    over, under = (M, 1) if year is None else (year * t, t) if gaps == 2 else (year, 1)
    unit = lambda v: M if v is None else R(F(v) / 10 ** 10)
    return [0, *map(unit, w), unit(year), len(known), *(M if v is None else v for v in w), int(over), under]

def index(water, demand):
    """The index and the exact ratio, before it is cut."""
    if water is None or not demand: return M, None
    q = F(water) / demand; return R(10000 * min(q, 1)), q
def section4(water, decide, annual, aetyear, petyear, over, under, *months):
    if len(months) != 36: return [41]
    aet, pet, w = months[::3], months[1::3], months[2::3]; year = None if over == M * under else F(over, under)
    if any(odd(v, 0, 10 ** 6) for v in (*aet, *pet)): return [42]
    if any(odd(v, 0, 5 * 10 ** 16) for v in w): return [43]
    if odd(aetyear, 0, 10 ** 9) or odd(petyear, 0, 10 ** 9) or year is not None and not 0 <= year <= 2 * 10 ** 19: return [44]
    out = []; cut = 0; mais = []
    for a, p, c in zip(aet, pet, w):
        raw = None if a == M else F(a); fixed = None if c == M else F(c, 10 ** 10)
        m, q = index((raw, fixed, raw if fixed is None else fixed)[water], None if p == M else p)
        if q is None: cls = M
        else: cut += q > 1; v = F(m, 10000) if decide else q; cls = 2 if v <= F(1, 4) else 1 if v <= F(1, 2) else 0
        out += [m, cls]; mais.append(m)
    season = [m for m in mais[:4] if m != M]
    top = (None if aetyear == M else aetyear) if annual == 0 else (None if year is None else year / 10 ** 10)
    return [0, *out, R(F(sum(season), len(season))) if season else M, index(top, None if petyear == M else petyear)[0], cut]

def years(first, need, dry, n, values):
    """The reasons of sections 5 and 6, and the years that count: for each the indices and the classes that are there."""
    reasons = iter(range(first, first + 6))
    if not 1 <= need <= 4: return next(reasons)
    next(reasons)
    if dry is not None:
        if not 1 <= dry <= 4: return next(reasons)
        next(reasons)
    if n > 1000: return next(reasons)
    next(reasons)
    if len(values) != 8 * n: return next(reasons)
    next(reasons); pairs = list(zip(values[::2], values[1::2]))
    if any(odd(m, 0, 10000) or odd(c, 0, 2) for m, c in pairs): return next(reasons)
    next(reasons)
    if any((m == M) != (c == M) for m, c in pairs): return next(reasons)
    return [y for i in range(n) if len(y := [p for p in pairs[4 * i:4 * i + 4] if p[0] != M]) >= need]
def figures(n, chosen):
    if not n: return [0, 0, 0, M, M]
    if not chosen: return [1, n, 0, M, M]
    means = [F(sum(m for m, _ in y), len(y)) for y in chosen]; return [2, n, len(chosen), R(F(100 * n, len(chosen))), R(sum(means) / len(means))]
def section5(need, dry, n, *values):
    y = years(51, need, dry, n, values); return [y] if isinstance(y, int) else [0, *figures(len(y), [v for v in y if sum(c > 0 for _, c in v) >= dry])]
def section6(need, kind, n, *values):
    y = years(61, need, None, n, values)
    if isinstance(y, int): return [y]
    type_ = lambda v: max(c for _, c in v) if kind else max(range(3), key=lambda k: (sum(c == k for _, c in v), k))
    return [0, *(f for k in (1, 2) for f in figures(len(y), [v for v in y if type_(v) == k]))]

def model(line):
    try: l = [int(w) for w in line.split() if w.lstrip('-').isdigit() or 1 / 0]
    except (ZeroDivisionError, ValueError): return '1'
    ok = lambda n, *choices: len(l) >= n and all(0 <= l[i] <= high for i, high in choices)
    f = {3: section3, 4: section4, 5: section5, 6: section6}.get(l[0] if l else 0)
    good = {3: ok(4, (1, 2)), 4: ok(8, (1, 2), (2, 1), (3, 1)) and l[7] > 0, 5: ok(4), 6: ok(4, (2, 1))}.get(l[0] if l else 0)
    return ' '.join(map(str, f(*l[1:]) if good else [2]))

def model_maps(l):
    """[l] are all numbers of a file: low, by, K, B, P, two for each map, and the values."""
    if len(l) < 5 or l[0] not in (0, 1) or l[1] not in (0, 1): return 1
    low, by, k, b, p = l[:5]
    if not (1 <= k <= 100 and 1 <= b <= 100 and 1 <= p <= 10 ** 8): return 21
    if len(l) != 5 + 2 * k + k * b * p or l[5:5 + 2 * k] != [b, p] * k: return 22
    v = l[5 + 2 * k:]
    if any(odd(x, -10 ** 12, 10 ** 12) for x in v): return 23
    maps = [[v[i * b * p + j * p:i * b * p + j * p + p] for j in range(b)] for i in range(k)]
    there = lambda x: x != M and (x >= 0 if low else x > -9999 * 10 ** 6); out = []
    for j in range(b):
        for q in range(p):
            if by: ks = [i for i in range(k) if any(there(maps[i][c][q]) for c in range(b))][:1]
            else: ks = range(k)
            ks = [i for i in ks if there(maps[i][j][q])]; out.append((maps[ks[0]][j][q], ks[0] + 1) if ks else (M, 0))
    return out

# {1 Made-up questions}  Few different values, so that limits, ties and missing numbers are common.

def made(r):
    s = r.choice([3, 4, 4, 5, 6]); gone = r.choice([0, 0, .1, .5, .95]); wild = r.random() < .15
    def v(*l): return r.choice([-1, -2, M - 1, M + 1, 10 ** 17, 2 * 10 ** 19, 10 ** 30]) if wild and r.random() < .05 else M if r.random() < gone else r.choice(l) if len(l) > 2 or r.random() < .3 else r.randint(*l)
    if s == 3:
        l = [3, r.randint(0, 2), r.choice([1899, 1900, 1999, 2000, 2018, 2019, 2098, 2099, 2004]) if wild else r.randint(1900, 2098), v(0, 30000), *(v(0, 10 ** 6) if r.random() < .3 else v(0, 60000) for _ in range(12))]
    elif s == 4:
        pet = r.choice([1, 40000, 3, 10 ** 6]); a = lambda: v(0, pet // 4, pet // 2, pet, pet // 2 + 1, pet // 4 + 1, min(pet + 1, 10 ** 6), r.randint(0, pet))
        q = r.choice([1, 1, 61, 7, 365]); l = [4, r.randint(0, 2), r.randint(0, 1), r.randint(0, 1), v(0, 5, 10 ** 9, 4 * 10 ** 6), v(0, 371, 10 ** 9, 8 * 10 ** 6), M * q if r.random() < .1 else v(0, 6 * 10 ** 16, 2 * 10 ** 19 * q, 2 * 10 ** 19 * q + 1 if wild else 5, 11315 * 10 ** 10, r.randint(0, 10 ** 17)), q]
        for _ in range(12): l += [a(), v(pet, 0, pet, pet), M if r.random() < .2 else a() * 10 ** 10 + r.choice([0, 1, -1, 5]) if r.random() < .8 else v(0, 5 * 10 ** 16)]
        l = [M if j > 7 and x < M // 2 and not wild else x for j, x in enumerate(l)]
    else:
        n = r.choice([0, 1, 2, 3, 8, 9]); l = [s, r.randint(1, 4), r.randint(1, 4) if s == 5 else r.randint(0, 1), n]
        for _ in range(4 * n): m = v(0, 2500, 5000, 10000, 1, r.randint(0, 10000)); l += [m, M if m == M and r.random() < .999 else r.choice([0, 0, 1, 2])]
    if wild and r.random() < .3: i = r.randrange(len(l)); l[i] += r.choice([1, -1])
    if wild and r.random() < .1: l.pop() if r.random() < .5 else l.append(5)
    return l
def made_maps(r):
    k, b, p = r.randint(1, 4), r.randint(1, 4), r.randint(1, 4); low, by = r.randint(0, 1), r.randint(0, 1); some = [M, M, -9999 * 10 ** 6, -9999 * 10 ** 6 + 1, -1, 0, 1, 10 ** 12, -10 ** 12, r.randint(0, 10 ** 12)]
    l = [low, by, k, b, p] + [b, p] * k + [r.choice(some) for _ in range(k * b * p)]
    if r.random() < .1: i = r.randrange(len(l)); l[i] += r.choice([1, -1, 10 ** 12 + 1, 2 ** 62, -2 ** 62])
    if r.random() < .05: l.pop()
    return l
