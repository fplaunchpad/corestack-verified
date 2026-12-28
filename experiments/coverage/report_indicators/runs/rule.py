# The two rules in exact Python, written from rule_1.md and rule_2.md. A figure is (value, reason).
from fractions import Fraction as F
from math import floor
M = -10**12
R = lambda a, b: floor(F(a) / F(b) + F(1, 2))
ok = lambda v: (v, 0)
no = lambda r: (M, r)

# A layer is None or a list of (key, fields).
def cell(layer, key, field):
    if layer is None: return no(1)
    seen = [f[field] for k, f in layer if k == key]
    if not seen: return no(2)
    if any(v != seen[0] for v in seen): return no(3)
    return no(4) if seen[0] == M else ok(seen[0])

def figure(cells, f):
    for c in cells:
        if c[1]: return c
    v = f(*[c[0] for c in cells])
    return no(5) if v is None else ok(v)

# The known values of a list with gaps, its reason, k and n.
def known(cells, gaps):
    n, good = len(cells), [c[0] for c in cells if not c[1]]
    bad = [c[1] for c in cells if c[1]]
    r = 5 if n == 0 else bad[0] if bad and (gaps == "strict" or not good) else 0
    return good, r, len(good), n

# ---- rule 1
read = lambda x, marks: M if x is None or x in marks else x
def write(xs, mark):
    if mark is not None and mark in xs: return "Clash"
    return [mark if x == M else x for x in xs]

def worse(farm, crops, w): return figure([cell(farm, w, "fb"), cell(farm, w, "fs")] + [cell(crops, w, c) for c in ("ds", "td", "ts")], lambda *v: sum(v))
def low_yield(farm, crops, w, second, L=3 * 10**9):
    two = ["all"] if second == "all" else ["ds", "td", "ts"]
    return figure([cell(farm, w, "fb"), cell(farm, w, "fs")] + [cell(crops, w, c) for c in two], lambda a, b, *v: int(a + b > L and sum(v) > L))
def trees_change(gain, loss, w, part=75):
    return cell(gain, w, "up"), cell(loss, w, "down"), cell(loss, w, "farm"), figure([cell(loss, w, "down")], lambda d: R(part * d, 100))

TABLES = {
    "aquifer": {"hard rock": 0, "alluvium": 1, "alluvial": 1},
    "groundwater": {"safe": 0, "semi critical": 1, "critical": 2, "over exploited": 3, "not assessed": 4, "not accessed": 4},
    "drainage": {"excessively drained": 0, "somewhat excessively drained": 0, "well drained": 1, "moderately well drained": 1, "poorly drained": 2, "very poorly drained": 2, "imperfectly drained": 3},
    "texture": {**dict.fromkeys(["sand", "loamy sand", "sandy loam"], 0), **dict.fromkeys(["silt", "silt loam", "loam"], 1),
                **dict.fromkeys(["sandy clay loam", "silty clay loam", "clay loam"], 2), **dict.fromkeys(["clay (heavy)", "silty clay", "clay", "sandy clay"], 3)}}
def code(name, table):
    t = "".join(chr(ord(c) + 32) if "A" <= c <= "Z" else " " if c in "-_\t\n\r" else c for c in name or "")
    t = " ".join(p for p in t.split(" ") if p)
    if t in ("", "no data"): return no(4)
    return ok(TABLES[table][t]) if t in TABLES[table] else no(6)
LAND = ["Broad Sloppy and Hilly", "Mostly Plains", "Mostly Hills and Valleys", "Broad Plains and Slopes"]
def landform(c): return no(4) if c == M else ok(LAND[c]) if 0 <= c <= 3 else no(6)

def mean_share(layer, w, years, gaps):
    a = cell(layer, w, "A")
    v, r, k, n = known([cell(layer, w, y) for y in years], gaps)
    r = a[1] or (5 if a[0] == 0 else r)
    return (no(r) if r else ok(R(10000 * sum(v), k * a[0]))), k, n
def cropped_share(layer, crops, w): return figure([cell(layer, w, "A"), cell(crops, w, "C")], lambda a, c: None if a == 0 else R(10000 * c, a))
def upstream(layer, w):
    c = cell(layer, w, "up")
    return c if c[1] else no(4) if M in c[0] else ok(len(set(c[0]) - {w}))
def fires(layer, w, quiet):
    c = cell(layer, w, "fires")
    return ok(0) if quiet and c[1] == 4 else c

P = [5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95]
def low(layer, w, t, edge):
    c = [cell(layer, w, i) for i in range(11)]
    r = next((x[1] for x in c if x[1]), 0)
    v = [x[0] for x in c]
    C = cell(layer, w, "C")
    if not r and any(a > b for a, b in zip(v, v[1:])): return no(5), no(5), no(5), C if C[1] else no(5)
    if r: return no(r), no(r), no(r), no(r)
    j = sum(x <= t if edge == "with" else x < t for x in v)
    if j == 0: x, lo, hi = F(0), 0, 5
    elif j == 11: x, lo, hi = F(100), 95, 100
    else: x, lo, hi = P[j-1] + F((P[j] - P[j-1]) * (t - v[j-1]), v[j] - v[j-1]), P[j-1], P[j]
    return ok(R(100 * x, 1)), ok(lo), ok(hi), figure([C], lambda a: R(x * a, 100))

def tree_mean(lulc, change, w, gaps):
    v, r, k, n = known([cell(lulc, w, y) for y in (2017, 2018, 2019)], gaps)
    X = sum(v)
    share = lambda f: no(r) if r else figure([cell(change, w, f)], lambda d: None if X == 0 else R(10000 * k * d, X))
    return (no(r) if r else ok(R(X, k))), k, n, share("d"), share("g")
def streams(layer, w):
    c = cell(layer, w, "len")
    return c if c[1] else no(4) if M in c[0] else ok(sum(c[0]))
def ever(layer, w, years, e, year):
    for y in sorted(years, reverse=True):
        c = cell(layer, w, y)
        if not c[1] and (y == e if year == "asked" else y <= e): return c, y
    s = cell(layer, w, "s")
    return (s, M) if s[1] else (ok(10000 * s[0]), 0)
def weeks(layer, w):
    c = cell(layer, w, "labels")
    if c[1]: return [c] * 5
    if not c[0]: return [no(5)] * 5
    n = [c[0].count(i) for i in range(4)]
    return [ok(x) for x in n + [len(c[0]) - sum(n)]]

# ---- rule 2
def village(D, A, G, v, what, of):
    if what == "bank": return figure([cell(D, v, x) for x in "abc"], lambda *x: max(x) if of == "all" else min(x))
    if what == "coop": return cell(D, v, "o")
    if what == "animals": return figure([cell(A, v, "l"), cell(A, v, "s")], lambda l, s: 3 * l + s)
    return cell(G, v, "g")
def villages(lists, D, A, G, w, what, over, of="all", gaps="skip"):
    c = cell(lists, w, "villages")
    if c[1]: return c, 0, 0
    vs = list(dict.fromkeys(x for x in c[0] if x >= 1))
    f = [village(D, A, G, v, what, of) for v in vs]
    if not vs: return no(5), 0, 0
    if over == "first": return f[0], int(f[0][1] == 0), len(vs)
    v, r, k, n = known(f, gaps)
    return (no(r) if r else ok(max(v))), k, n

def features(layer, W, S):
    if layer is None or layer and not any(l[1] for l in layer):
        return [no(1)] * W, [no(1)] * W, [no(1)] * (S + 1)
    full = [l for l in layer if l[1]]
    n = [sum(l[0] == w for l in full) for w in range(1, W + 1)]
    inside = [l for l in full if 1 <= l[0] <= W]
    return [ok(int(x > 0)) for x in n], [ok(x) for x in n], [ok(sum(l[2] == s for l in inside)) for s in list(range(1, S + 1)) + [M]]

def heights(H, areas, W, weigh, gaps):
    ws = range(1, W + 1)
    relief = [figure([cell(H, w, "hi"), cell(H, w, "lo")], lambda h, l: None if h < l else h - l) for w in ws]
    if weigh == "equal": v, r, k, n = known([figure([cell(H, w, "m")], lambda m: (m, 1)) for w in ws], gaps)
    else: v, r, k, n = known([figure([cell(H, w, "m"), cell(areas, w, "A")], lambda m, a: (m * a, a)) for w in ws], gaps)
    B, D = sum(x[0] for x in v), sum(x[1] for x in v)
    r = r or (5 if D == 0 else 0)
    rel = [figure([cell(H, w, "m"), (0, 0) if not r else no(r)], lambda m, _: R(m * D - B, D)) for w in ws]
    return relief, (no(r) if r else ok(R(B, D))), k, n, rel

def panchayats(ours, source):
    f = lambda x: M if x < 1 else x
    blank = sum(f(v) == M for v in ours)
    own = {f(v) for v in ours} - {M}
    src = {(f(v), f(g)) for v, g in source if f(v) != M and f(g) != M}
    one = {p for p in src if p[0] in own}
    gps = {g for _, g in one}
    lines = [(1, v, g) for v, g in one] + [(2, v, g) for v, g in src if v not in own and g in gps]
    lines += [(3, v, M) for v in own - {v for v, _ in one}]
    lines.sort(key=lambda l: (l[2] == M, l[2], l[1]))
    return lines, blank, sum(sum(p[0] == v for p in one) > 1 for v in own)
