"""`pet of a month` of rule_11.md once more, in Python with fractions, written from its words and not from the Vox files. It is a second program to test against and no proof.
pet(q) takes the numbers of a line, None for M, and gives those of the answer. The cosine is worked out in decimals of 80 digits, and `WIDE` says how far its bounds are from it."""
import datetime, decimal, functools, math
from fractions import Fraction as F
NOTHING, WINDOW, SIZE, POSITION, BLOCK, IMAGE, VALUE, LEAST, SCALE, CELLS = 2, 11, *range(13, 21)
G = 10 ** 9; LAST = 84_005; EPOCH = datetime.date(1970, 1, 1); WIDE = F(1, 10 ** 40)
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
    def end(self):
        if self.i != len(self.q): raise NoQuestion
def off(low, v, high): return v is not None and not low <= v <= high
def nearest(v): return math.floor(v + F(1, 2))
def first_of(month): return (datetime.date(1970 + month // 12, month % 12 + 1, 1) - EPOCH).days
def windows(w):
    """The pairs of days, or the number of a refusal."""
    way, p, q, r, s, how = w
    if not 0 <= way <= 3 or not 0 <= how <= 2 or way != 3 and (s or how) or way in (0, 2) and r or way == 2 and q: raise NoQuestion
    if way == 0: return WINDOW if off(0, p, LAST) or off(0, q, LAST) or q < p else [(p, q)]
    if way == 1:
        if off(1970, p, 2199) or off(1, q, 12) or r > 0 and 12 * p + q - 2 + r >= 12 * 2199 + 11: return WINDOW
        k = 12 * (p - 1970) + q - 1; return SIZE if off(1, r, 1000) else [(first_of(k + i), first_of(k + i + 1)) for i in range(r)]
    if way == 2: return WINDOW if off(1970, p, 2198) else [(first_of(12 * (p - 1970) + 6), first_of(12 * (p - 1970) + 18))]
    if off(0, p, LAST) or off(0, q, LAST) or q < p or off(1, r, 366) or off(1, s, 366): return WINDOW
    l = [(b, min(b + s, q) if how == 0 else b + s) for b in range(p, q + 1, r)]; kept = [w for w in l if how != 2 or w[1] <= q]
    return WINDOW if any(e > LAST for _, e in kept) else SIZE if len(l) > 1000 else kept

# {1 The place}
@functools.cache
def cosine(degrees):
    """The cosine of a fraction of degrees, by its series."""
    with decimal.localcontext() as c:
        c.prec = 80; pi = decimal.Decimal('3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803')
        x = decimal.Decimal(degrees.numerator) / decimal.Decimal(degrees.denominator) * pi / 180; t = s = decimal.Decimal(1)
        for k in range(1, 60, 2): t = -t * x * x / (k * (k + 1)); s += t
        return F(s)
def bounds(x, y):
    """The column C between two fractions, which are equal where it is one."""
    if x == 0 or y == 0 or abs(y) == 60: l = [x * (1 if y == 0 else F(1, 2))] * 2 if x else [0, 0]
    else: l = sorted(x * (cosine(y) + d) for d in (-WIDE, WIDE))
    return [240 * (180 + v) - F(1, 2) for v in l]

# {1 The question}
def pet(q):
    try: return month(q)
    except NoQuestion: return [NOTHING]
def month(q):
    w = Words(q); way = w.numbers(6)
    if w.flag():
        west, north, size, under, column, row = w.numbers(6); odd = off(1, size, 10 ** 18) or off(1, under, 10 ** 18) or off(0, column, 10 ** 7) or off(0, row, 10 ** 7)
        x, y = west + (column + F(1, 2)) * size, north - (row + F(1, 2)) * size
    else: x, y, under = w.numbers(3); odd = off(1, under, 10 ** 18)
    left, top, wide, high, lo, hi = w.numbers(6); leave, by_days, mean = w.flag(), w.flag(), w.flag(); least, a, b, n = w.numbers(4)
    if n < 0: raise NoQuestion
    shots = []
    for _ in range(n): d, s = w.numbers(2); shots.append((d, s, [w.value() for _ in range(max(wide, 0) * max(high, 0))]))
    w.end(); days = windows(way)
    if isinstance(days, int): return [days]
    if n > 1000: return [SIZE]
    if odd or abs(x) > 180 * under or abs(y) > 60 * under: return [POSITION]
    if off(1, wide, 400) or off(1, high, 400) or left < 0 or top < 0 or left + wide > 86_400 or top + high > 43_200: return [BLOCK]
    if any(off(0, d, LAST) or off(1, s, 8) for d, s, _ in shots) or any(m[0] < d[0] + d[1] for d, m in zip(shots, shots[1:])): return [IMAGE]
    if any(off(-10 ** 6, v, 10 ** 6) for *_, l in shots for v in l) or off(-G, lo, G) or off(-G, hi, G) or lo > hi: return [VALUE]
    if off(1, least, 366): return [LEAST]
    if off(1, a, G) or off(1, b, G): return [SCALE]
    ends = bounds(F(x) / under, F(y) / under); L = 240 * (90 - F(y) / under) - F(1, 2); r = math.floor(L); down = L - r; k = math.floor(ends[0])
    if ends[0] < ends[1] and (ends[0] == k or ends[1] >= k + 1): return [0, None, r, *[None, 5, None, None] * len(days)]
    parts = [[((k, r + 1), (1 - u) * down), ((k + 1, r + 1), u * down), ((k, r), (1 - u) * (1 - down)), ((k + 1, r), u * (1 - down))] for u in (e - k for e in ends)]
    if any(p and not (0 <= c - left < wide and 0 <= l - top < high) for (c, l), p in parts[1]): return [CELLS]
    def seen(l):
        """Whether all four are there, and the value at each bound; None without a value."""
        valid = lambda c, i: v if (v := l[(i - top) * wide + c - left]) is not None and lo <= v <= hi else None
        there = [[(p, valid(*c)) for c, p in e if p] for e in parts]; known = [[(p, v) for p, v in e if v is not None] for e in there]; whole = len(known[0]) == len(there[0])
        return None if not known[0] or not whole and not leave else (whole, [sum(p * v for p, v in e) / sum(p for p, _ in e) for e in known])
    images = [(d, s, seen(l)) for d, s, l in shots]; out = [0, k, r]
    for f, t in days:
        inside = [(c, s, v) for d, s, v in images if (c := max(0, min(d + s, t) - max(d, f)) if by_days else s if f <= d < t else 0)]; known = [i for i in inside if i[2]]; n = len(known); C = sum(c for c, *_ in known)
        why = 1 if not inside else 2 if not known else 3 if by_days and C < least else 0
        if why: out += [None, why, n, C]; continue
        over = 1 if not mean else C if by_days else 8 * n
        shared = sorted(sum(v[1][e] * F(c, s) for c, s, v in known if v[0]) for e in (0, 1)); own = [sum(pick(v[1]) * F(c, s) for c, s, v in known if not v[0]) for pick in (min, max)]
        g, h = (nearest((x + y) / over * a / b) for x, y in zip(shared, own)); out += [g, 0, n, C] if g == h else [None, 5, n, C]
    return out
