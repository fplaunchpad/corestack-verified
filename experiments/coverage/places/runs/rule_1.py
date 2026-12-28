"""rule_1.md in Python with fractions, by the author of the rule. Slow and plain, for the examples and comparisons.
Positions are whole numbers in 10^-15 degree. None is missing. An outline is a list of parts, a part a list of rings."""
from fractions import Fraction as F
from decimal import Decimal, getcontext

getcontext().prec = 60
UNIT = 10**15


class Refused(Exception):
    pass


def near(v):
    return (2 * v.numerator + v.denominator) // (2 * v.denominator) if isinstance(v, F) else v


def edges(ring):
    return [(ring[i], ring[(i + 1) % len(ring)]) for i in range(len(ring))]


def crossings(ring, y):
    return [F(a[0]) + (y - a[1]) * F(b[0] - a[0]) / (b[1] - a[1]) for a, b in edges(ring) if (a[1] > y) != (b[1] > y)]


def holds(outline, p):
    x, y = p
    return any(sum(sum(c > x for c in crossings(r, y)) % 2 for r in part) % 2 for part in outline)


def meet_edges(e, f):
    (a, b), (c, d) = e, f
    def turn(p, q, r):
        v = (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
        return (v > 0) - (v < 0)
    def on(p, q, r):
        return turn(p, q, r) == 0 and min(p[0], q[0]) <= r[0] <= max(p[0], q[0]) and min(p[1], q[1]) <= r[1] <= max(p[1], q[1])
    if on(a, b, c) or on(a, b, d) or on(c, d, a) or on(c, d, b):
        return True
    return turn(a, b, c) * turn(a, b, d) < 0 and turn(c, d, a) * turn(c, d, b) < 0


def all_edges(outline):
    return [e for part in outline for r in part for e in edges(r)]


def touch(s, t):
    es, et = all_edges(s), all_edges(t)
    return (any(meet_edges(e, f) for e in es for f in et) or any(holds(t, e[0]) for e in es) or any(holds(s, f[0]) for f in et))


def touch_point(s, p):
    return holds(s, p) or any(meet_edges(e, (p, p)) for e in all_edges(s))


def shared(s, t):
    es = all_edges(s) + all_edges(t)
    ys = {F(p[1]) for e in es for p in e}
    for i, (a, b) in enumerate(es):
        for c, d in es[:i]:
            n = (b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0])
            if n:
                k = F((c[0] - a[0]) * (d[1] - c[1]) - (c[1] - a[1]) * (d[0] - c[0]), n)
                if 0 <= k <= 1:
                    ys.add(a[1] + k * (b[1] - a[1]))
    ys, total = sorted(ys), F(0)
    for lo, hi in zip(ys, ys[1:]):
        y = (lo + hi) / 2
        xs = sorted(crossings_of(es, y))
        for u, v in zip(xs, xs[1:]):
            m = ((u + v) / 2, y)
            if u < v and holds(s, m) and holds(t, m):
                total += (v - u) * (hi - lo)
    return total


def crossings_of(es, y):
    return [F(a[0]) + (y - a[1]) * F(b[0] - a[0]) / (b[1] - a[1]) for a, b in es if (a[1] > y) != (b[1] > y)]


def regions(rows):
    out = {}
    for n, o in rows:
        out.setdefault(n, [])
        out[n] = out[n] + o
    return out


def clean(text):
    if text is None:
        return ""
    t = "".join(chr(ord(c) + 32) if "A" <= c <= "Z" else " " if c in "-_\t\n\r" else c for c in text)
    return " ".join(w for w in t.split(" ") if w)


def of_tehsil(lines, asked, watersheds, meet, least):
    if meet not in ("touch", "share") or not 0 <= least <= 10**6 or any(clean(a) == "" for a in asked):
        raise Refused("Argument")
    want = [clean(a) for a in asked]
    found = [o for names, o in lines if [clean(n) for n in names] == want]
    blank = sum(any(clean(n) == "" for n in names) for names, _ in lines)
    land = [p for o in found for p in o]
    out, empty = [], 0
    for n, o in sorted(regions(watersheds).items()):
        a = shared(o, o)
        s = shared(o, land)
        empty += a == 0
        ok = touch(o, land) if meet == "touch" else s > 0 and s * 10**6 >= least * a
        if ok:
            out.append((n, None if a == 0 else near(s * 10**6 / a)))
    return len(found), blank, empty, out


def of_features(watersheds, features, pick):
    if pick not in ("first", "largest"):
        raise Refused("Argument")
    regs = regions(watersheds)
    out = []
    for f in features:
        if f is None or isinstance(f, list) and not any(r for part in f for r in part):
            out.append((3, 0, None, 0))
            continue
        if isinstance(f, tuple):
            part = {n: F(holds(o, f)) for n, o in regs.items()}
            whole = F(1)
        else:
            whole = shared(f, f)
            part = {n: shared(o, f) for n, o in regs.items()}
        if pick == "first":
            got = next((n for n, o in regs.items() if (touch_point(o, f) if isinstance(f, tuple) else touch(o, f))), 0)
        else:
            best = max(part.values(), default=0)
            got = min(n for n in part if part[n] == best) if best > 0 else 0
        if not got:
            out.append((2, 0, None, 0))
        else:
            out.append((1, got, None if whole == 0 else near(part[got] * 10**6 / whole), sum(v > 0 for n, v in part.items() if n != got)))
    return out


def works(outlines, points):
    flags = [None if p is None else int(any(holds(o, p) for o in outlines)) for p in points]
    return flags, flags.count(1), flags.count(0), flags.count(None)


def inventory(villages, facilities):
    regs = regions([(max(n or 0, 0), o) for n, o in villages])
    seen, out, repeats, lost, twice, inside = set(), [], 0, 0, 0, 0
    for n, p, name in facilities:
        if n in seen:
            repeats += 1
            continue
        seen.add(n)
        if p is None:
            lost += 1
            continue
        own = int(clean_blank(name))
        got = sorted(v for v, o in regs.items() if v and holds(o, p))
        twice += len(got) > 1
        if not got and 0 in regs and holds(regs[0], p):
            got = [0]
        inside += bool(got)
        out += [(n, v, own) for v in got]
    return out, inside, twice, repeats, lost


def clean_blank(name):
    return clean(name) != ""


def inner_point(outline):
    best = None
    for part in outline:
        ys = [p[1] for r in part for p in r]
        if not ys:
            continue
        mid = F(min(ys) + max(ys), 2)
        lo = max(y for y in ys if y <= mid)
        hi = min((y for y in ys if y > mid), default=None)
        if hi is None:
            continue
        y = F(lo + hi, 2)
        xs = sorted(c for r in part for c in crossings(r, y))
        for w, e in zip(xs[::2], xs[1::2]):
            if e > w and (best is None or e - w > best[0]):
                best = (e - w, near((w + e) / 2), near(y))
    return None if best is None else best[1:]


def cos(x):
    x = x * x
    term, total, k = Decimal(1), Decimal(1), 0
    while abs(term) > Decimal(10) ** -55:
        k += 2
        term = -term * x / (k * (k - 1))
        total += term
    return total


PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494459")
RADIUS = Decimal("6371008.8")


def metres(p, q):
    r = PI / 180 / UNIT
    a = (1 - cos(r * (p[1] - q[1]))) / 2 + cos(r * p[1]) * cos(r * q[1]) * (1 - cos(r * (p[0] - q[0]))) / 2
    limit = lambda d: (1 - cos(Decimal(2 * d + 1) / (2 * RADIUS))) / 2   # below it: at most d metres
    lo, hi = 0, 20015114   # half the way round
    while lo < hi:
        m = (lo + hi) // 2
        if a < limit(m):
            hi = m
        else:
            lo = m + 1
    return lo


def nearest(points, facilities, classes):
    out = []
    for v in points:
        row = []
        for k in range(1, classes + 1):
            d = [(metres(v, p), i) for i, (c, p) in enumerate(facilities, 1) if c == k and p is not None] if v is not None else []
            if v is None:
                row.append((3, 0, None, 0))
            elif not d:
                row.append((2, 0, None, 0))
            else:
                b = min(d)
                row.append((1, b[1], b[0], int(sum(x[0] == b[0] for x in d) > 1)))
        out.append(row)
    return out


def group(distances, members, take, gaps):
    known = [(distances[c - 1], c) for c in members if distances[c - 1] is not None]
    k, n = len(known), len(members)
    if k == 0 or gaps == "strict" and k < n:
        return None, 0, k, n
    best = (max if take == "far" else min)(d for d, _ in known)
    return best, next(c for d, c in known if d == best), k, n
