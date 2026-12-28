"""The rule of ../rule.md in Python, on whole numbers. The author of the second program should not open it."""
M = -10**12
CODE = dict(way=0, edge=1000, spread=0, start=1, stop=None, end=None, reach=2, fill=0, latest=0, always=0, least=1)


class Refused(Exception): pass


def need(c):
    if not c: raise Refused


def R(a, b): return (2 * a + b) // (2 * b)


def nearest(top, u, v):
    """The whole number r with r - 1/2 <= sign(top) * sqrt(u / v) < r + 1/2, for u >= 0 and v > 0."""
    from math import isqrt
    r = isqrt(u // v)                      # |z| rounded down
    if top >= 0: return r + (4 * u >= (2 * r + 1) ** 2 * v)
    return -(r + (4 * u > (2 * r + 1) ** 2 * v))


def balance(rain, pet): return [M if M in (p, e) else p - e for p, e in zip(rain, pet)]


def fires(frp, days, blank=1):
    need(1 <= len(frp) == len(days) <= 60 and blank in (0, 1))
    f, d = [x for x in frp if x != M], [x for x in days if x != M]
    n = lambda k: len(frp) if blank else len(k)
    return (R(100 * sum(f), n(f)) if f else M, max(f) if f else M, R(1000 * sum(d), n(d)) if d else M)


def levels(index, a):
    """z in thousandths and the kind of each year: E event, N normal, O neither, U unknown."""
    e = a['edge']
    if a['way'] == 3: return [M] * len(index), ['U' if x == M else 'E' if x > e else 'N' if abs(x) < e else 'O' for x in index]
    if a['way']:
        s = 1 if a['way'] == 1 else -1
        return [M] * len(index), ['U' if x == M else 'E' if s * x > s * e else 'N' for x in index]
    base = [x for x in index[a['start'] - 1:a['stop']] if x != M]
    n, S = len(base), sum(base)
    D = n * sum(x * x for x in base) - S * S
    z, kind = [], []
    for x in index:
        if x == M or D == 0: z.append(M); kind.append('U'); continue
        t = n * x - S
        u, v = (t * t * (n - 1), D * n) if a['spread'] else (t * t, D)
        z.append(nearest(t, 10**6 * u, v))
        far = 10**6 * u - e * e * v
        kind.append('N' if far < 0 else 'E' if far > 0 and t > 0 else 'O')
    return z, kind


def forest(trees, a):
    E, w = a['end'], a['reach']
    t = [x == 1 for x in trees[:E]]
    def near(i):
        before, after = any(t[max(0, i - w):i]), any(t[i + 1:i + 1 + w])
        return (before and after) if a['fill'] else (before or after)
    c = [t[i] or near(i) for i in range(E)]
    j = E
    if a['latest']:
        while j and not c[j - 1]: j -= 1
    i = j
    while i and c[i - 1]: i -= 1
    return (c, (j - i, i + 1, j)) if j > i else (c, (0, 0, 0))


def step(top, low):
    """1 below 95%, 2 below 100%, 3 below 105%, else 4."""
    return 1 if 100 * top < 95 * low else 2 if top < low else 3 if 100 * top < 105 * low else 4


def pixel(index, trees, green, **k):
    a = dict(CODE, **k); Y = len(index)
    a['stop'] = a['stop'] or Y; a['end'] = a['end'] or Y
    need(1 <= Y <= 60 and len(trees) == Y and len(green) == Y + 1)
    need(a['way'] in (0, 1, 2, 3) and all(a[x] in (0, 1) for x in ('spread', 'fill', 'latest', 'always')))
    need(1 <= a['start'] <= a['stop'] <= Y and 1 <= a['end'] <= Y and 0 <= a['reach'] <= 10 and 1 <= a['least'] <= 60)
    need(1 <= a['edge'] <= 10_000 if a['way'] == 0 else (1 if a['way'] == 3 else -10**8) <= a['edge'] <= 10**8)
    need(all(x == M or (0 <= x <= 10**7 if a['way'] == 0 else abs(x) <= 10**8) for x in index))
    need(all(x in (0, 1, M) for x in trees) and all(x == M or 0 <= x <= 10**6 for x in green))
    z, kind = levels(index, a)
    tree, (length, first, last) = forest(trees, a)
    inside = lambda y: length > 0 and first <= y <= last
    base = [green[y - 1] for y in range(a['start'], a['stop'] + 1)
            if kind[y - 1] == 'N' and green[y - 1] != M and (a['always'] or inside(y))]
    S, c = sum(base), len(base)
    good = c >= a['least'] and S > 0
    years = []
    for y in range(1, a['end'] + 1):
        none = (M, M, M, M)
        if not inside(y): years.append((0,) + none); continue
        if kind[y - 1] == 'U': years.append((1,) + none); continue
        if kind[y - 1] != 'E': years.append((2,) + none); continue
        ye, yn = green[y - 1], green[y]
        if not good or M in (ye, yn): years.append((3,) + none); continue
        d, e = ye * c - S, yn * c - S
        sg = lambda v: 1 if v >= 0 else -1
        rt = sg(d) * R(1000 * S, max(abs(d), c)); q = step(ye * c, S)
        if q > 1: years.append((4, rt, M, q, 0)); continue
        re = sg(e) * R(1000 * max(abs(d), c), max(abs(e), c))
        s = step(yn * c, S)
        years.append((4, rt, re, 1, (1 if yn <= ye else 2) if s == 1 else s + 1))
    q = [v[3] for v in years if v[0] == 4]; s = [v[4] for v in years if v[0] == 4 and v[4] > 0]
    return dict(z=z, kind=kind, tree=[int(x) for x in tree], run=(length, first, last), base=R(S, c) if good else M, count=c, years=years,
                mean=(R(sum(q), len(q)) if q else M, (R(sum(s), len(s)) if s else 0) if q else M))


def areas(watersheds, where, size, years):
    """years: for each pixel its list of (state, rt, re, q, s). Square metres, or M for a watershed without pixels, by watershed, year, and state 0-4, q 1-4, s 1-5."""
    n = len(years[0]) if years else 0
    out = [[dict(state=[0] * 5, q=[0] * 5, s=[0] * 6) for _ in range(n)] for _ in range(watersheds)]
    for w, a, h in zip(where, size, years):
        need(0 <= w <= watersheds and len(h) == n)
        if not w: continue
        for y, v in enumerate(h):
            o = out[w - 1][y]; o['state'][v[0]] += a
            if v[0] == 4: o['q'][v[3]] += a; o['s'][v[4]] += a
    return [[{k: [R(x, 10_000) if i in where else M for x in (v if k == 'state' else v[1:])] for k, v in o.items()} for o in w] for i, w in enumerate(out, 1)]
