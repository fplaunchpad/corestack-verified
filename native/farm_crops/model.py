"""A second program for the same questions, in Python, for the tests: [answer] takes a line of the input and gives the line that is wanted. It is not proved.
The calendar is that of Python. For section 2 it does not search like the proved program: it goes over all heights at which something can change."""
import datetime, itertools, random
from fractions import Fraction as Q
NO, BIG, DAY = -10**18, 10**18, 86_400
epoch = datetime.date(1970, 1, 1)
july = {y: (datetime.date(y, 7, 1) - epoch).days for y in range(1899, 2101)}

# {1 Section 2}

def edges(ring): return list(zip(ring, ring[1:] + ring[:1]))
def on(e, x, y):
    (ax, ay), (bx, by) = e; return min(ax, bx) <= x <= max(ax, bx) and min(ay, by) <= y <= max(ay, by) and (bx - ax) * (y - ay) == (by - ay) * (x - ax)
def east(e, x, y):
    (ax, ay), (bx, by) = e; return (ay > y) != (by > y) and ax + Q((y - ay) * (bx - ax), by - ay) > x
def on_land(land, x, y):
    parts = [p for shed in land for p in shed]
    return any(on(e, x, y) for p in parts for r in p for e in edges(r)) or any(sum(sum(east(e, x, y) for e in edges(r)) % 2 for r in p) % 2 for p in parts)
def shadow(e, s, h):
    """The x of the south-west corners at the height h of the squares that the edge meets, from and to; None when there are none."""
    (ax, ay), (bx, by) = e; low, high = max(h, min(ay, by)), min(h + s, max(ay, by))
    if low > high: return None
    at = (lambda y: ax + Q((y - ay) * (bx - ax), by - ay)) if ay != by else None
    xs = (at(low), at(high)) if at else (ax, bx)
    return min(xs) - s, max(xs)
def outside(land, s, x, y):
    if on_land(land, x, y): return False
    all_ = [e for shed in land for p in shed for r in p for e in edges(r) if min(e[0][0], e[1][0]) <= x + s and max(e[0][0], e[1][0]) >= x - s and min(e[0][1], e[1][1]) <= y + s and max(e[0][1], e[1][1]) >= y - s]
    def open_(h):
        """Some x from x - s to x is in no shadow at the height h."""
        reach, some = x - s, False
        for a, b in sorted(filter(None, (shadow(e, s, h) for e in all_))):
            if b < x - s: continue
            if a > reach: break
            reach, some = max(reach, b), True
        return not some or reach < x
    marks = sorted({Q(y - s), Q(y), *(Q(v) for e in all_ for p in e for v in (p[1], p[1] - s) if y - s <= v <= y)}); heights = set(marks)
    for a, b in zip(marks, marks[1:]):  # between two of them each end of a shadow is a straight line
        p, q = a + (b - a) / 3, a + 2 * (b - a) / 3; ends = [(Q(x), Q(x)), (Q(x - s), Q(x - s))]
        for e in all_:
            u, v = shadow(e, s, p), shadow(e, s, q)
            if u: ends += zip(u, v)
        ends = list(dict.fromkeys(ends)); inner = set()
        for (u, v), (k, l) in itertools.combinations(ends, 2):
            if (u - k) != (v - l):
                h = p + (q - p) * (u - k) / ((u - k) - (v - l))
                if a < h < b: inner.add(h)
        inner = [a, *sorted(inner), b]; heights |= {*inner, *((c + d) / 2 for c, d in zip(inner, inner[1:]))}
    return any(map(open_, sorted(heights, key=lambda h: h.denominator)))

# {1 Sections 4 and 5}

def crop_year(start, end, shift):
    part = lambda y: min(end, july[y + 1] * DAY - shift) - max(start, july[y] * DAY - shift)
    return max(((part(y), -y) for y in range(1899, 2100)))
def lines(shift, first, l):
    found = {}
    for place, (farm, start, end, *crops) in enumerate(l, 1):
        if farm and crops[0] and end > start:
            part, y = crop_year(start, end, shift); order = (part, crops[3]) if first == 0 else (crops[3], part)
            found.setdefault((farm, -y), []).append(((*order, -start, -place), [place, *crops, (start + shift) // DAY, (end + shift) // DAY, part]))
    return [v for k in sorted(found) for v in (*k, *max(found[k])[1], len(found[k]))]

# {1 All questions}

def answer(line):
    l = []
    for w in line.replace('\r', ' ').replace('\t', ' ').split(' '):
        if w: l.append(int(w) if w.isascii() and w.removeprefix('-').isdigit() else None)
    try: r = reply(l)
    except (IndexError, TypeError): r = [2]
    return ' '.join(map(str, r))
ok = lambda a, b, *vs: all(v is not None and a <= v <= b for v in vs)
or_no = lambda a, b, *vs: all(v == NO or ok(a, b, v) for v in vs)
time = lambda *vs: ok(-2_208_988_800, 4_102_444_799, *vs)
shifted = lambda v: ok(-50_400, 50_400, v)
def first(reasons, figures):
    for n, good in reasons:
        if not good: return [n]
    return [0, *figures()]
def reply(l):
    kind, at = l[0], 1
    def take(n=1):
        nonlocal at
        if n < 0 or at + n > len(l): raise IndexError
        at += n; return l[at - n:at]
    def several(read):
        n = take()[0]
        if n < 0: raise IndexError
        return [read() for _ in range(n)]
    def end():
        if at != len(l): raise IndexError
    corner = lambda: tuple(take(2))
    if kind == 2:
        t = take()[0]; land = several(lambda: several(lambda: several(lambda: several(corner)))); points = several(corner); end()
        there = lambda ps: all(ok(-180 * 10**15, 180 * 10**15, x) and ok(-90 * 10**15, 90 * 10**15, y) for x, y in ps)
        return first(((21, ok(0, 10**12, t)), (22, land), (23, all(s and all(p and all(len(r) >= 3 for r in p) for p in s) for s in land)), (24, there(c for s in land for p in s for r in p for c in r)), (25, there(points))),
                     lambda: (1 if on_land(land, x, y) else 0 if outside(land, 2 * t, x, y) else 2 for x, y in points))
    if kind == 3:
        cut, blank = take(2)
        if cut not in (0, 1) or blank not in (0, 1): return [2]
        r = several(lambda: take(5)); end()
        def figures():
            in_ = [(n, v) for n, v in enumerate(r) if not (cut and not v[1])]; left = [(n, v) for n, v in in_ if blank or v[0]]; groups = {}
            for n, v in left: groups.setdefault(v[0], []).append((v[2], v[3], v[4], -n))
            kept = {-max(g)[3] for g in groups.values()}
            return [*(int(n in kept) for n in range(len(r))), sum(len(g) > 1 for g in groups.values()), len(in_) - len(left)]
        return first(((31, all(ok(0, 10**9, v[0]) for v in r)), (32, all(ok(0, 1, v[1]) for v in r)), (33, all(or_no(-10**12, 10**12, v[2]) and or_no(0, BIG, v[3], v[4]) for v in r))), figures)
    if kind == 4:
        start, stop, shift = take(3); end()
        def figures():
            if stop <= start: return [0]
            part, y = crop_year(start, stop, shift); return [1, -y, part]
        return first(((41, time(start, stop)), (42, shifted(shift))), figures)
    if kind == 5:
        shift, order = take(2)
        if order not in (0, 1): return [2]
        p = several(lambda: take(9)); end()
        return first(((51, shifted(shift)), (52, all(ok(0, 10**9, v[0]) for v in p)), (53, all(time(v[1], v[2]) for v in p)), (54, all(ok(0, 10**9, *v[3:6]) for v in p)), (55, all(or_no(0, BIG, *v[6:]) for v in p))), lambda: lines(shift, order, p))
    if kind == 6:
        a, b = take(2); end()
        def figures():
            n = max(0, (b - a) // 364); days = [a + 364 * i for i in range(n)]; year = lambda d: (epoch + datetime.timedelta(d)).year
            return [n, *(v for d in days for v in (d, d + 364, year(d))), a + 364 * n, *(range(a, a + 364 * n + 1, 14) if n else ())]
        return first(((61, ok(-25_567, 47_481, a, b)),), figures)
    return [2]

# {1 Made-up questions}

def flat(land): return [len(land)] + [v for s in land for v in [len(s)] + [v for p in s for v in [len(p)] + [v for r in p for v in [len(r)] + [v for c in r for v in c]]]]
def made(r):
    """A question made with the random numbers of r. One of ten has one number changed."""
    kind = r.choice((2, 2, 3, 4, 5, 6))
    if kind == 2:
        n = r.choice((4, 8, 15)); c = lambda: (r.randint(-n, n), r.randint(-n, n)); box = lambda a, b, w, h: [(a, b), (a + w, b), (a + w, b + h), (a, b + h)]
        ring = lambda: r.choice((lambda: [c() for _ in range(r.randint(3, 6))], lambda: box(*c(), r.randint(0, n), r.randint(0, n))))()
        q = [2, r.randint(0, n // 2), *flat([[[ring() for _ in range(r.choice((1, 1, 2)))] for _ in range(r.choice((1, 1, 2)))] for _ in range(r.randint(1, 3))]), 5, *(v for _ in range(5) for v in c())]
    elif kind == 3:
        n = r.randint(0, 12); q = [3, r.randint(0, 1), r.randint(0, 1), n, *(v for _ in range(n) for v in (r.randint(0, 3), r.choice((1, 1, 0)), *(r.choice((NO, 0, 1, 2)) for _ in range(3))))]
    elif kind == 4: start = r.choice((july[r.randint(1901, 2098)] * DAY + r.randint(-3, 3), r.randint(-2_208_988_800, 4_102_444_799))); q = [4, start, min(4_102_444_799, start + r.choice((r.randint(-3, 5), r.randint(0, 2 * 366 * DAY), r.randint(0, 10**9)))), r.choice((0, 19_800, r.randint(-50_400, 50_400)))]
    elif kind == 5:
        n = r.randint(0, 12); base = july[2019] * DAY; q = [5, r.choice((0, 19_800, -1)), r.randint(0, 1), n]
        for _ in range(n): start = base + r.choice((-2, -1, 0, 1, 2)) * r.choice((1, 100 * DAY, 366 * DAY)); q += [r.choice((0, 7, 7, 8, 10**9)), start, start + r.choice((0, 1, 2, 3, 200 * DAY, 400 * DAY)), r.randint(0, 3), r.randint(0, 3), 0, r.choice((NO, 0, 1, 2)), NO, 5]
    else: a = r.randint(-25_567, 47_481); q = [6, a, min(47_481, a + r.choice((364 * r.randint(0, 30) + r.randint(-1, 1), r.randint(-400, 9000))))]
    if r.random() < 0.1: q[r.randrange(1, len(q))] = r.choice((-1, 2, 10**9 + 1, 10**18 + 1, -10**18 - 1, -10**18, 10**13, 10**20, 'x', '1.5'))
    return q
