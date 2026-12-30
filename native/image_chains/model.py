"""Sections 2 to 6 of the rule once more, in Python with fractions, written from its words and not from the Vox files. It is a second program to test against and
no proof. values(q) takes the numbers of a line of `values` or `cells`, None for M, and dates(l) those of a file of `dates`. Both give the numbers of the answer."""
import datetime, decimal, math, statistics
from fractions import Fraction as F
NOTHING, WINDOW, ZONE, SIZE, SENSOR, TIME, QUALITY, VALUE, SCALE = 2, *range(11, 19)
PLACE, IMAGE, NUMBER, LEAST = 14, 15, 16, 17
G = 10 ** 9; LAST = 84_005; DAY = 86_400_000; EPOCH = datetime.date(1970, 1, 1); OPEN = object()
class NoQuestion(Exception): pass
class Words:
    def __init__(self, q): self.q = q; self.i = 0
    def value(self):
        if self.i == len(self.q): raise NoQuestion
        self.i += 1; return self.q[self.i - 1]
    def number(self):
        v = self.value()
        if v is None: raise NoQuestion
        return v
    def numbers(self, n): return [self.number() for _ in range(n)]
    def flag(self):
        v = self.number()
        if v not in (0, 1): raise NoQuestion
        return v == 1
    def many(self, what):
        n = self.number()
        if not 0 <= n <= len(self.q): raise NoQuestion
        return [what() for _ in range(n)]
    def end(self):
        if self.i != len(self.q): raise NoQuestion
def off(low, v, high): return v is not None and not low <= v <= high
def nearest(v): return math.floor(v + F(1, 2))
def first_of(month):
    """The first day of a month that is counted from January 1970."""
    return (datetime.date(1970 + month // 12, month % 12 + 1, 1) - EPOCH).days
def windows(w, zone):
    """The pairs of days, or the number of a refusal."""
    way, p, q, r, s, how = w
    if not 0 <= way <= 3 or not 0 <= how <= 2 or way != 3 and (s or how) or way in (0, 2) and r or way == 2 and q: raise NoQuestion
    if way == 0:
        if off(0, p, LAST) or off(0, q, LAST) or q < p: return WINDOW
        l = [(p, q)]
    elif way == 1:
        if off(1970, p, 2199) or off(1, q, 12) or r > 0 and 12 * p + q - 2 + r >= 12 * 2199 + 11: return WINDOW
        if off(-720, zone, 840): return ZONE
        if off(1, r, 1000): return SIZE
        k = 12 * (p - 1970) + q - 1; l = [(first_of(k + i), first_of(k + i + 1)) for i in range(r)]
    elif way == 2:
        if off(1970, p, 2198): return WINDOW
        l = [(first_of(12 * (p - 1970) + 6), first_of(12 * (p - 1970) + 18))]
    else:
        if off(0, p, LAST) or off(0, q, LAST) or q < p or off(1, r, 366) or off(1, s, 366): return WINDOW
        l = [(b, min(b + s, q) if how == 0 else b + s) for b in range(p, q + 1, r)]; kept = [w for w in l if how != 2 or w[1] <= q]
        if any(e > LAST for _, e in kept): return WINDOW
        if off(-720, zone, 840): return ZONE
        if len(l) > 1000: return SIZE
        l = kept
    return ZONE if off(-720, zone, 840) else l

# {1 Sections 2, 4 and 5}
T16 = 10 ** 16; T12 = 10 ** 12
def tanh_figure(s, t, a, b):
    """The nearest number to (tanh s + tanh t) / 2 a / b, or OPEN when it is within 10^-30 of a half."""
    if s == t == 0: return 0
    c = decimal.Context(prec=120)
    def tanh(x):
        if x == 0: return decimal.Decimal(0)
        if x > 200: x = F(200)      # its distance to 1 is far below 10^-30 / 10^9
        e = c.exp(c.divide(decimal.Decimal(-2 * x.numerator), decimal.Decimal(x.denominator))); return c.divide(c.subtract(1, e), c.add(1, e))
    v = F(c.add(tanh(s), tanh(t))) * a / (2 * b); half = math.floor(v) + F(1, 2)
    return OPEN if abs(v - half) <= F(1, 10 ** 30) else nearest(v)
def images(q):
    w = Words(q); what = w.number()
    if not 1 <= what <= 4: raise NoQuestion
    way = w.numbers(6); zone = w.number(); below, zero = w.flag(), w.flag(); a, b = w.number(), w.number()
    line = lambda: (w.flag(), w.numbers(3))
    def limits(): return w.numbers(3) if w.flag() else None
    sensors = w.many(lambda: (w.many(w.number), w.many(line), w.many(line), limits()))
    stored = lambda: (w.value(), w.number())
    shots = w.many(lambda: (w.number(), w.number(), w.many(w.value), stored(), stored())); w.end()
    named = lambda s: sensors[s[1] - 1] if 1 <= s[1] <= len(sensors) else None
    if any(named(s) and len(named(s)[0]) != len(s[2]) for s in shots): raise NoQuestion
    days = windows(way, zone)
    if isinstance(days, int): return [days]
    if off(1, len(sensors), 8) or len(shots) > 10_000 or any(len(m) > 4 or len(p) > 3 or len(q) > 3 for m, p, q, _ in sensors): return [SIZE]
    def odd(s):
        m, p, q, r = s
        return any(off(0, v, 65_535) for v in m) or any(off(1, k[0], G) or off(-T12, k[1], T12) or off(1, k[2], G) for _, k in p + q) or r and (off(-T12, r[0], T12) or off(-T12, r[1], T12) or r[0] > r[1] or off(1, r[2], G))
    if any(map(odd, sensors)) or not all(map(named, shots)): return [SENSOR]
    if any(off(0, s[0], 10 ** 13) for s in shots): return [TIME]
    if any(off(0, v, 65_535) for s in shots for v in s[2]): return [QUALITY]
    if any(off(-T16, n, T16) or off(0, e, 149) for s in shots for n, e in s[3:]): return [VALUE]
    if off(1, a, G) or off(1, b, G): return [SCALE]
    def value(n, lines, r):
        if n[0] is None: return None
        y = F(n[0], 2 ** n[1])
        for back, (m, c, d) in lines: y = (d * y - c) / m if back else (m * y + c) / d
        return None if r and not F(r[0], r[2]) <= y <= F(r[1], r[2]) else y
    seen = []
    for s in shots:
        m, p, q, r = named(s); clear = all(v is not None and v & k == 0 for v, k in zip(s[2], m)); x, y = (value(s[3], p, r), value(s[4], q, r)) if clear else (None, None)
        seen.append((s[0], x, y, None if x is None or y is None or not below and (x < 0 or y < 0) else (x - y) / (x + y) if x + y else F(0) if zero else None))
    out = [0]
    for f, t in days:
        l = [s for s in seen if f * DAY - zone * 60_000 <= s[0] < t * DAY - zone * 60_000]; n = len(l)
        if what == 1:
            P, Q = ([s[i] for s in l if s[i] is not None] for i in (1, 2)); counts = [n, len(P), len(Q)]
            if not n: out += [None, 1]
            elif not P or not Q: out += [None, 2]
            else:
                P, Q = sum(P) / len(P), sum(Q) / len(Q)
                out += [None, 3] if not below and (P < 0 or Q < 0) else [0 if zero else None, 4] if P + Q == 0 else [nearest((P - Q) / (P + Q) * a / b), 0]
        else:
            D = [s[3] for s in l if s[3] is not None]; counts = [n, len(D)]
            if not n: out += [None, 1]
            elif not D: out += [None, 2]
            elif what == 4: k = sorted(d * d for d in D); r = tanh_figure(k[(len(k) - 1) // 2], k[len(k) // 2], a, b); out += [OPEN, OPEN] if r is OPEN else [r, 0]
            else: out += [nearest((statistics.median(D) if what == 2 else sum(D) / len(D)) * a / b), 0]
        out += counts
    return out

# {1 Section 6}
def months(q):
    w = Words(q); way = w.numbers(6); right, up, lo, hi = w.numbers(4); leave, days_, mean = w.flag(), w.flag(), w.flag(); least, a, b = w.numbers(3)
    shots = w.many(lambda: (w.number(), w.number(), [w.value() for _ in range(4)])); w.end()
    days = windows(way, 0)
    if isinstance(days, int): return [days]
    if len(shots) > 1000: return [SIZE]
    if off(0, right, G) or off(0, up, G): return [PLACE]
    if any(off(0, d, LAST) or off(1, s, 8) for d, s, _ in shots) or any(n[0] < d[0] + d[1] for d, n in zip(shots, shots[1:])): return [IMAGE]
    if any(off(-10 ** 6, v, 10 ** 6) for _, _, l in shots for v in l) or off(-G, lo, G) or off(-G, hi, G) or lo > hi: return [NUMBER]
    if off(1, least, 366): return [LEAST]
    if off(1, a, G) or off(1, b, G): return [SCALE]
    u, v = F(right, G), F(up, G); parts = [(1 - u) * (1 - v), u * (1 - v), (1 - u) * v, u * v]
    def value(l):
        there = [(p, x) for p, x in zip(parts, l) if p and x is not None and lo <= x <= hi]
        return None if not there or not leave and len(there) < sum(p > 0 for p in parts) else sum(p * x for p, x in there) / sum(p for p, _ in there)
    seen = [(d, s, value(l)) for d, s, l in shots]; out = [0]
    for f, t in days:
        shared = [(max(0, min(d + s, t) - max(d, f)) if days_ else s if f <= d < t else 0, s, x) for d, s, x in seen]
        inside = [k for k, (d, s, x) in zip(shared, seen) if (k[0] > 0 if days_ else f <= d < t)]; known = [k for k in inside if k[2] is not None]; n = len(known); C = sum(k[0] for k in known)
        if not inside: out += [None, 1, 0, 0]
        elif not known: out += [None, 2, 0, 0]
        elif days_ and C < least: out += [None, 3, n, C]
        else:
            total = sum(x * F(c, s) for c, s, x in known); out += [nearest((total / (C if days_ else 8 * n) if mean else total) * a / b), 0, n, C]
    return out
def values(q):
    try: return images(q)
    except NoQuestion: return [NOTHING]
def cells(q):
    try: return months(q)
    except NoQuestion: return [NOTHING]

# {1 Section 3}  A file is 5, A, length, 3, C, a', b', 1, n, G, I, lo, hi, least, a, b, G lengths, the lists, n weights, C maps, I images, C years, I days.
M = -10 ** 18; T13 = 10 ** 13
def dates(l):
    if len(l) < 16 or l[0] != 5 or l[3] != 3 or l[7] != 1: return [1]
    A, length = l[1:3]; C, a2, b2 = l[4:7]; n, g, I, lo, hi, least, a, b = l[8:16]
    if off(0, n, 10 ** 7) or off(1, C, 1000) or C * n > G or off(1, g, 300) or off(0, I, 1000) or n * I > G: return [11]
    long_ = l[16:16 + g]
    if len(long_) < g: return [2]
    if any(k != -1 and off(1, k, 256) for k in long_): return [11]
    r = l[16 + g:]; lists = []
    for k in long_: lists.append(None if k == -1 else r[:k]); r = r[max(k, 0):]
    if len(r) != n * (1 + C + I) + C + I or len(l) != 16 + g + sum(max(k, 0) for k in long_) + len(r): return [2]
    weight, r = r[:n], r[n:]; maps = [r[i * n:i * n + n] for i in range(C)]; r = r[C * n:]; shots = [r[i * n:i * n + n] for i in range(I)]; r = r[I * n:]; years, days = r[:C], r[C:]
    if any(off(1, w, 10 ** 12) for w in weight): return [12]
    if any(c != M and off(0, c, 255) for m in maps for c in m) or any(off(0, c, 255) for k in lists if k is not None for c in k): return [13]
    if off(-T13, lo, T13) or off(-T13, hi, T13) or lo > hi: return [14]
    if any(v != M and off(-T13, v, T13) for s in shots for v in s): return [15]
    if off(0, least, 10 ** 6): return [16]
    if off(1, a, G) or off(1, b, 10 ** 12): return [17]
    if off(1, a2, G) or off(1, b2, 10 ** 12): return [19]
    if off(0, A, LAST) or off(1, length, 366) or any(off(1970, y, 2199) for y in years) or len(set(years)) < C or any(off(0, d, LAST) or d < A for d in days): return [20]
    crop = [(EPOCH + datetime.timedelta(A + length * (max(0, -(-(d - A) // length) - 1)))).year for d in days]
    if any(y not in years for y in crop): return [18]
    W = sum(weight); out = [0, *crop, n, W]; share = lambda x, y: nearest(F(10 ** 6 * x, y)) if y else None
    inside = lambda m, k: [i for i in range(n) if k is None or maps[m][i] != M and maps[m][i] in k]; S = lambda p: sum(weight[i] for i in p)
    for m in range(C):
        out.append(sum(w for w, c in zip(weight, maps[m]) if c == M))
        for k in lists: p = inside(m, k); out += [len(p), S(p), share(S(p), W), nearest(F(S(p) * a2, b2))]
    for t, y in enumerate(crop):
        for k in lists:
            p = inside(years.index(y), k); known = [i for i in p if shots[t][i] != M and lo <= shots[t][i] <= hi]; K = S(known); why = 1 if not n else 2 if not p else 3 if not known else 4 if K * 10 ** 6 < least * S(p) else 0
            out += [None if why else nearest(F(a * sum(weight[i] * shots[t][i] for i in known), K * b)), why, len(known), K, share(K, S(p))]
    return out
