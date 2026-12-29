"""The rule once more, with the exact fractions of Python, slow and plain, for tests. It takes the numbers of a file and shares no code with the program.
A shared area is added up from strips between the latitudes of all corners and crossings. A distance is worked out to 45 digits.
Where the rule lets a program give up, at less than 10^-15 m from a half, `model` gives a set of answers for the line."""
import random
from decimal import Decimal, ROUND_FLOOR, getcontext
from fractions import Fraction as Q
getcontext().prec = 60
MIL = 10**6; LAST = 20_015_114; NONE = (0, 'M', 0)

# {1 The file}
class No(Exception): pass
def read(l):
    at = 0
    def take():
        nonlocal at
        if at >= len(l): raise No
        at += 1; return l[at - 1]
    def many(f):
        n = take()
        if n < 0 or n > len(l): raise No
        return [f() for _ in range(n)]
    def row():
        n = take()
        if n == -1: return None
        if n < -1 or n > len(l): raise No
        return [take() for _ in range(n)]
    def number():
        k = take()
        if k not in (0, 1): raise No
        return take() if k else None
    def place():
        k = take()
        if k == 0: return None
        if k == 1: return (take(), take())
        if k == 2: return many(lambda: many(lambda: many(lambda: (take(), take()))))
        raise No
    def line(): return (number(), many(row), place())
    s, a, b, c = take(), take(), take(), take(); q = s, a, b, c, many(row), many(line), many(line)
    if at != len(l): raise No
    return q
def shape(p): return isinstance(p, list)
def form(q):
    s, a, b, c, asked, one, two = q
    if not 3 <= s <= 9: return False
    if len(asked) != (3 if s == 3 else 0) or s != 9 and c or s not in (3, 9) and b or s in (5, 6, 7) and a: return False
    if s == 7 and (len(one) != 1 or two): return False
    rule = {3: ((0, 3, 'o'), (1, 0, 'o')), 4: ((1, 0, 'o'), (0, 0, 'opm')), 5: ((0, 0, 'o'), (0, 0, 'pm')), 6: ((2, 0, 'o'), (1, 1, 'pm')), 7: ((0, 0, 'o'), (0, 0, 'o')), 8: ((0, 0, 'pm'), (1, 0, 'pm')), 9: ((2, 0, 'm'), (0, 1, 'm'))}[s]
    for l, (n, r, w) in zip((one, two), rule):
        for number, rows, p in l:
            if n < 2 and (number is not None) != bool(n) or len(rows) != r or ('o' if shape(p) else 'm' if p is None else 'p') not in w: return False
    return s != 9 or all(r[0] is not None for _, r, _ in two)

# {1 Refusals}
def name(t):
    """The words of a text, each with small letters. One without a word is blank. A number that is no Unicode character is a letter like others."""
    words = [[]]
    for c in t or ():
        if c in (32, 45, 95, 9, 10, 13): words.append([])
        else: words[-1].append(c + 32 if 65 <= c <= 90 else c)
    return [w for w in words if w]
def refusal(q):
    s, a, b, c, asked, one, two = q; both = one + two
    if s == 3 and (a not in (0, 1) or not 0 <= b <= MIL or any(not name(t) for t in asked)) or s == 4 and a not in (0, 1) or s == 8 and not 1 <= a <= 1000 or s == 9 and (a not in (0, 1) or b not in (0, 1) or not 1 <= c <= 1000): return 10
    if s == 9:
        if len(two) > 1000 or len(one) != c or any(len(set(r[0])) != len(r[0]) for _, r, _ in two): return 11
    elif any(t is not None and len(t) > 1000 for t in asked + [t for _, r, _ in both for t in r]): return 11
    points = [c for _, _, p in both for c in (sum((r for part in p for r in part), []) if shape(p) else [p] if p else [])]
    if any(abs(x) > 180 * 10**15 or abs(y) > 60 * 10**15 for x, y in points): return 12
    low = {3: (1, 10**9), 4: (1, 10**9), 8: (1, a), 9: (0, LAST)}
    for second, l in enumerate((one, two)):
        lo, hi = low.get(s) or ((1, 10**12) if second else (-10**9, 10**9))
        if any(n is not None and not lo <= n <= hi for n, _, _ in l): return 12
    if s == 9 and any(not 1 <= k <= c for _, r, _ in two for k in r[0]): return 12
    return 0

# {1 Shapes}
def edges(ring): return list(zip(ring, ring[1:] + ring[:1]))
def x_at(e, y): (ax, ay), (bx, by) = e; return ax + Q(bx - ax) * (y - ay) / (by - ay)
def inside(p, o):
    x, y = p
    def ring(r): return sum((a[1] > y) != (b[1] > y) and x_at((a, b), y) > x for a, b in edges(r)) % 2
    return any(sum(map(ring, part)) % 2 for part in o)
def all_edges(o): return [e for part in o for r in part for e in edges(r)]
def side_of(p, e): (ax, ay), (bx, by) = e; v = (bx - ax) * (p[1] - ay) - (by - ay) * (p[0] - ax); return (v > 0) - (v < 0)
def on(p, e): return side_of(p, e) == 0 and all(min(a, b) <= v <= max(a, b) for a, b, v in zip(*e, p))
def meet(e, f): return on(e[0], f) or on(e[1], f) or on(f[0], e) or on(f[1], e) or side_of(e[0], f) * side_of(e[1], f) < 0 and side_of(f[0], e) * side_of(f[1], e) < 0
def corners(o): return [c for part in o for r in part for c in r]
def touch(o, r): return any(meet(e, f) for e in all_edges(o) for f in all_edges(r)) or any(inside(c, r) for c in corners(o)) or any(inside(c, o) for c in corners(r))
def at_point(p, o): return inside(p, o) or any(on(p, e) for e in all_edges(o))
def intervals(o, y):
    """Where the points of the outline are at the latitude `y`, on which no corner lies."""
    out = []
    for part in o: xs = sorted(x_at(e, y) for e in all_edges([part]) if (e[0][1] > y) != (e[1][1] > y)); out += zip(xs[::2], xs[1::2])
    out.sort(); joined = []
    for a, b in out:
        if joined and a <= joined[-1][1]: joined[-1][1] = max(b, joined[-1][1])
        else: joined.append([a, b])
    return joined
def shared(o, r):
    """In square units. Between two neighbours of the latitudes the width in both is linear, so the middle one counts."""
    es = all_edges(o) + all_edges(r); ys = {Q(c[1]) for c in corners(o) + corners(r)}
    for i, e in enumerate(es):
        for f in es[i + 1:]:
            (ax, ay), (bx, by) = e; (cx, cy), (dx, dy) = f; d = (bx - ax) * (dy - cy) - (by - ay) * (dx - cx)
            if d: t = Q((cx - ax) * (dy - cy) - (cy - ay) * (dx - cx), d); u = Q((cx - ax) * (by - ay) - (cy - ay) * (bx - ax), d); 0 <= t <= 1 and 0 <= u <= 1 and ys.add(ay + t * (by - ay))
    ys = sorted(ys); out = Q(0)
    for lo, hi in zip(ys, ys[1:]):
        m = (lo + hi) / 2; a, b = intervals(o, m), intervals(r, m); out += (hi - lo) * sum((max(0, min(p[1], q[1]) - max(p[0], q[0])) for p in a for q in b), Q(0))
    return out
def nearest(v): return (2 * v.numerator + v.denominator) // (2 * v.denominator)
def share(a, b): return nearest(MIL * a / b) if b else 'M'
def regions(l):
    out = {}
    for n, _, o in l: out.setdefault(n, []).extend(o)
    return out

# {1 The sections}
def three(q):
    _, touches, least, _, asked, one, two = q; asked = [name(t) for t in asked]; blank = [any(not name(t) for t in r) for _, r, _ in one]
    found = [o for (_, r, o), b in zip(one, blank) if not b and [name(t) for t in r] == asked]; t = sum(found, []); w = regions(two); own = {n: shared(o, o) for n, o in w.items()}
    out = [(len(found), sum(blank), sum(a == 0 for a in own.values()))]
    for n in sorted(w):
        s = shared(w[n], t)
        if touch(w[n], t) if touches else s > 0 and MIL * s >= least * own[n]: out.append((n, share(s, own[n])))
    return out
def four(q):
    _, first, _, _, _, one, two = q; w = regions(one); out = []
    for _, _, f in two:
        if f is None or shape(f) and not corners(f): out.append((3, *NONE)); continue
        lies = {n: shared(f, o) if shape(f) else Q(inside(f, o)) for n, o in w.items()}; whole = shared(f, f) if shape(f) else Q(1)
        if first: can = [n for n, o in w.items() if (touch(f, o) if shape(f) else at_point(f, o))]
        else: can = sorted((n for n in w if lies[n] > 0), key=lambda n: (-lies[n], n))
        out.append((1, can[0], share(lies[can[0]], whole), sum(v > 0 for n, v in lies.items() if n != can[0])) if can else (2, *NONE))
    return out
def five(q):
    area = [o for _, _, o in q[5]]; r = ['M' if p is None else int(any(inside(p, o) for o in area)) for _, _, p in q[6]]
    return [(r.count(1), r.count(0), r.count('M'))] + [(v,) for v in r]
def six(q):
    v = {}; rest = []
    for n, _, o in q[5]: (v.setdefault(n, []) if n is not None and n > 0 else rest).extend(o)
    seen = set(); pairs = []; held = two = again = lost = 0
    for n, (t,), p in q[6]:
        if n in seen: again += 1; continue
        seen.add(n)
        if p is None: lost += 1; continue
        w = [k for k in sorted(v) if inside(p, v[k])]; two += len(w) > 1; w = w or ([0] if inside(p, rest) else []); held += bool(w); pairs += [(n, k, int(bool(name(t)))) for k in w]
    return [(held, two, again, lost)] + pairs
def seven(q):
    best = None
    for part in q[5][0][2]:
        ys = [y for r in part for _, y in r]
        if not ys or min(ys) == max(ys): continue
        mid = Q(min(ys) + max(ys), 2); level = Q(max(y for y in ys if y <= mid) + min(y for y in ys if y > mid), 2)
        xs = sorted(x_at(e, level) for e in all_edges([part]) if (e[0][1] > level) != (e[1][1] > level))
        for a, b in zip(xs[::2], xs[1::2]):
            if b > a and (best is None or b - a > best[0]): best = b - a, (a + b) / 2, level
    return [tuple(map(nearest, best[1:])) if best else ('M', 'M')]
def arctan(x):
    """Halved until it is small, then the series."""
    k = 0
    while abs(x) > Decimal('0.01'): x = x / (1 + (1 + x * x).sqrt()); k += 1
    s = t = x; n = 1
    while abs(t) > Decimal(10) ** -58: t = -t * x * x; n += 2; s += t / n
    return s * 2**k
PI = 16 * arctan(Decimal(1) / 5) - 4 * arctan(Decimal(1) / 239)
def wave(x):
    """Sine and cosine."""
    s = t = Decimal(1); n = 0; out = [Decimal(0), Decimal(1)]
    while abs(t) > Decimal(10) ** -58 or n < 4: n += 1; t = t * x / n; out[1 - n % 2] += -t if n % 4 in (2, 3) else t
    return out
def distance(p, q):
    a, b, c, d = (Decimal(v) * PI / (180 * 10**15) for v in (*p, *q)); h = wave((b - d) / 2)[0] ** 2 + wave(b)[1] * wave(d)[1] * wave((a - c) / 2)[0] ** 2; h = min(h, Decimal(1)); rest = max(1 - h, Decimal(0)).sqrt()
    return 2 * Decimal('6371008.8') * (arctan(h.sqrt() / rest) if rest > h else PI / 2 - arctan(rest / h.sqrt()))
def rounded(d): return int((d + Decimal('0.5')).to_integral_value(ROUND_FLOOR))
def eight(q):
    out = []
    for _, _, p in q[5]:
        for k in range(1, q[1] + 1):
            l = [(i + 1, distance(p, f)) for i, (n, _, f) in enumerate(q[6]) if n == k and f] if p else []
            if p is None: out.append((3, *NONE)); continue
            if not l: out.append((2, *NONE)); continue
            m = min(rounded(d) for _, d in l); at = [i for i, d in l if rounded(d) == m]; answer = (1, at[0], m, int(len(at) > 1))
            close = any(abs(d - m - Decimal('0.5')) < Decimal(10) ** -15 or abs(d - m + Decimal('0.5')) < Decimal(10) ** -15 for _, d in l); out.append({answer, (4, *NONE)} if close else answer)
    return out
def nine(q):
    _, near, skip, _, _, one, two = q; d = [n for n, _, _ in one]; out = []
    for _, (g,), _ in two:
        known = [(d[k - 1], k) for k in g if d[k - 1] is not None]; k, n = len(known), len(g)
        out.append(('M', 0, k, n) if not k or not skip and k < n else (*(min if near else max)(known, key=lambda p: p[0]), k, n))
    return out
def model(l):
    try: q = read(l)
    except No: return [(1,)]
    if not form(q): return [(1,)]
    r = refusal(q); return [(r,)] if r else [(0,)] + {3: three, 4: four, 5: five, 6: six, 7: seven, 8: eight, 9: nine}[q[0]](q)
def lines(text): return [tuple('M' if w == 'M' else int(w) for w in l.split(' ')) for l in text.split('\n')[:-1]]
def agrees(want, text):
    got = lines(text)
    return len(got) == len(want) and all(g in w if isinstance(w, set) else g == w for g, w in zip(got, want)) and text == ''.join(' '.join(map(str, l)) + '\n' for l in got)

# {1 Made-up questions}  On a coarse grid, so that sides meet, corners fall together and shares are equal.
def outline(r, size, unit, depth=2):
    def c(): return (r.randint(-size, size) * unit, r.randint(-size, size) * unit)
    def ring():
        k = r.random()
        if k < .55: x, y = c(); w, h = r.randint(1, size) * unit, r.randint(1, size) * unit; return [(x, y), (x + w, y), (x + w, y + h), (x, y + h)][::r.choice([1, -1])]
        return [c() for _ in range(r.choice([0, 1, 2, 3, 3, 4, 5]))]
    return [[ring() for _ in range(r.choice([0, 1, 1, 1, 2]))] for _ in range(r.choice([0, 1, 1, 1, depth]))]
def made(r):
    """The parts of a question, as `numbers` of ask.py takes them."""
    s = r.randrange(3, 10); unit = r.choice([1, 10**6 + 3, 10**13, 10**15]); size = r.choice([2, 4, 9])
    def shape_(): return outline(r, size, unit)
    def spot(): return None if r.random() < .1 else (r.randint(-size, size) * unit, r.randint(-size, size) * unit)
    def text(): return None if r.random() < .05 else ''.join(r.choice('aAbB  -_\t\n\r\x0b\xa0') for _ in range(r.choice([0, 1, 2, 2, 3, 5])))
    def some(f, most=5): return [f() for _ in range(r.randrange(most + 1))]
    bad = r.random() < .1; a = r.choice([-1, 2, 0, 1]) if bad else r.randrange(2); n = lambda hi=6: r.choice([0, -1, 10**9 + 1, 10**12 + 1]) if bad and r.random() < .2 else r.randint(1, hi)
    if s == 3: names = [r.choice(['a', 'A_', 'b', 'a b']) for _ in range(3)]; return (s, a, r.choice([0, 0, 1, 10_000, 500_000, MIL, MIL + bad])), dict(asked=[text() if r.random() < .1 else t for t in names], one=some(lambda: (None, [text() if r.random() < .15 else r.choice([t, t.upper(), ' ' + t]) for t in names], shape_()), 3), two=some(lambda: (n(), [], shape_())))
    if s == 4: return (s, a), dict(one=some(lambda: (n(), [], shape_())), two=some(lambda: (None, [], shape_() if r.random() < .6 else spot())))
    if s == 5: return (s,), dict(one=some(lambda: (None, [], shape_())), two=some(lambda: (None, [], spot()), 8))
    if s == 6: return (s,), dict(one=some(lambda: (r.choice([None, 0, -3, -9999, 1, 2, 3, 4]), [], shape_())), two=some(lambda: (n(), [text()], spot()), 8))
    if s == 7: return (s,), dict(one=[(None, [], outline(r, size, unit, 4))])
    if s == 8: k = r.choice([0, 1001]) if bad and r.random() < .5 else r.randint(1, 3); return (s, k), dict(one=some(lambda: (None, [], spot()), 3), two=some(lambda: (n(max(k, 1) + bad), [], spot()), 6))
    k = r.randint(1, 6); return (s, a, r.randrange(2), k + (bad and r.random() < .3)), dict(one=[(r.choice([None, r.randrange(4), LAST, LAST + bad, -bad]), [], None) for _ in range(k)], two=some(lambda: (None, [r.sample(range(1, k + 1 + bad), r.randint(0, k)) + ([1, 1] if bad and r.random() < .1 else [])], None)))
