"""From forest maps to distances, changes, classes and slopes.

Written from the words of experiments/coverage/additionality/rule_1.md alone. Standard
library only. Every number is a whole number or a Fraction, or a pair of bounds.

    maps(...)      program A, sections 2 to 6
    classes(...)   program B, section 7
    slope(...)     program C, section 8

A refusal is the exception Refused. Its reason is the program, the number of the reason in
section 9, and the name of the input, such as 'A5 s1'.
"""
import math
from fractions import Fraction
from functools import lru_cache

NEW = 25_000                      # side of a new pixel, mm
MOST_PIXELS = 16_777_216
DEGREE = 10**15                   # units in a degree
MISSING = -1_000_000              # for a height and for a slope
DIGITS = 40                       # decimal places of the bounds
NAMES = ('inside', 'division', 's1', 's2', 's3')
VALUES = {'inside': (0, 1), 'division': (0, 999), 's1': (-1, 1), 's2': (-1, 1), 's3': (-1, 1)}


class Refused(Exception):
    def __init__(self, reason):
        super().__init__(reason)
        self.reason = reason


def within(v, low, high):
    return type(v) is int and low <= v <= high


def check(ok, reason):
    if not ok:
        raise Refused(reason)


# ---------------------------------------------------------------- bounds

class Bounds:
    """A real number between lo / s and hi / s, with s a power of ten and lo, hi whole.

    Every operation rounds lo down and hi up. So if the bounds of the operands hold, the
    bounds of the result hold."""
    __slots__ = ('lo', 'hi', 's')

    def __init__(self, lo, hi, s):
        self.lo, self.hi, self.s = lo, hi, s

    @staticmethod
    def of(v, digits):
        v, s = Fraction(v), 10**digits
        return Bounds(math.floor(v * s), math.ceil(v * s), s)

    def __add__(self, o):
        return Bounds(self.lo + o.lo, self.hi + o.hi, self.s)

    def __neg__(self):
        return Bounds(-self.hi, -self.lo, self.s)

    def __sub__(self, o):
        return self + -o

    def __mul__(self, o):
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Bounds(min(p) // self.s, -(-max(p) // self.s), self.s)

    def __truediv__(self, o):
        assert o.lo > 0 or o.hi < 0
        q = [Fraction(a * self.s, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return Bounds(math.floor(min(q)), math.ceil(max(q)), self.s)

    def times(self, n):
        """By a whole number, without rounding."""
        a, b = self.lo * n, self.hi * n
        return Bounds(min(a, b), max(a, b), self.s)

    def over(self, n):
        """By a whole number above 0."""
        return Bounds(self.lo // n, -(-self.hi // n), self.s)

    def root(self):
        assert self.lo >= 0
        return Bounds(math.isqrt(self.lo * self.s), math.isqrt(self.hi * self.s) + 1, self.s)

    def wider(self, by):
        return Bounds(self.lo - by, self.hi + by, self.s)

    def low(self):
        return Fraction(self.lo, self.s)

    def high(self):
        return Fraction(self.hi, self.s)


def arctan_of_one_over(n, digits):
    """1/n - 1/(3 n^3) + ...: the terms change sign and fall, so what is left out is
    smaller than the first term left out."""
    power, total, i = Bounds.of(Fraction(1, n), digits), Bounds(0, 0, 10**digits), 0
    while power.hi > 1:
        term = power.over(2 * i + 1)
        total = total - term if i % 2 else total + term
        power, i = power.over(n * n), i + 1
    return total.wider(power.hi)


@lru_cache(None)
def pi(digits):
    """Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    return arctan_of_one_over(5, digits).times(16) - arctan_of_one_over(239, digits).times(4)


def radians(degrees, digits):
    """degrees is a Fraction."""
    return pi(digits).times(degrees.numerator).over(180 * degrees.denominator)


def series(x, first):
    """The sine (first = 1) or the cosine (first = 0) of x, for 0 <= x <= 2, by Taylor at
    0. Every derivative of both is at most 1 in size, so what is left out is at most the
    size of the first term left out."""
    one = Bounds(x.s, x.s, x.s)
    term, total, square, n = x if first else one, Bounds(0, 0, x.s), x * x, first
    sign = 1
    while term.hi > 1:
        total = total + term if sign > 0 else total - term
        term, n, sign = (term * square).over((n + 1) * (n + 2)), n + 2, -sign
    return total.wider(term.hi)


def sine(degrees, digits):
    s = series(radians(abs(degrees), digits), 1)
    return -s if degrees < 0 else s


def artanh(z):
    """z + z^3/3 + ..., for 0 <= z < 1/2. What is left out is at most the first term left
    out, times 1 / (1 - z^2), which is below 2."""
    assert 0 <= z.hi < z.s // 2
    power, total, square, n = z, Bounds(0, 0, z.s), z * z, 1
    while power.hi > 1:
        total, power, n = total + power.over(n), power * square, n + 2
    return total.wider(2 * power.hi)


# ---------------------------------------------------------------- 3. moving the maps

A_MM = 6_378_137_000
FLAT = 1 / Fraction('298.257223563')
E2 = FLAT * (2 - FLAT)


@lru_cache(None)
def fixed(digits):
    """k, e and a (1 - e^2) / (2 k)."""
    k = Bounds.of(Fraction(3, 4), digits).root() / Bounds.of(1 - E2 / 4, digits).root()
    return k, Bounds.of(E2, digits).root(), Bounds.of(A_MM * (1 - E2) / 2, digits) / k


@lru_cache(200_000)
def north(units, digits=DIGITS):
    """Bounds for north, in mm, of a latitude in units."""
    if units < 0:
        return -north(-units, digits)
    _, e, scale = fixed(digits)
    sin = sine(Fraction(units, DEGREE), digits)
    if sin.lo < 0:
        sin = Bounds(0, sin.hi, sin.s)      # the sine is not below 0 here
    one = Bounds.of(1, digits)
    return scale * (sin / (one - Bounds.of(E2, digits) * sin * sin) + artanh(e * sin) / e)


def width_of(dx, digits=DIGITS):
    """Bounds for w, in mm, of a width in units."""
    return (fixed(digits)[0] * pi(digits)).times(A_MM * dx).over(180 * DEGREE)


class Lengths:
    """w times a whole number, and down(r), as a pair of bounds in mm."""

    def __init__(self, kind, y0, dx, dy, digits):
        self.metres, self.y0, self.dx, self.dy, self.digits = kind == 'metres', y0, dx, dy, digits
        self.known = {}
        if not self.metres:
            self.w, self.top = width_of(dx, digits), north(y0, digits)

    def east(self, c):
        if self.metres:
            return c * self.dx, c * self.dx
        w = self.w.times(c)
        return w.low(), w.high()

    def down(self, r):
        if self.metres:
            return r * self.dy, r * self.dy
        if r not in self.known:
            d = self.top - north(self.y0 - r * self.dy, self.digits)
            self.known[r] = d.low(), d.high()
        return self.known[r]


def pixels(length):
    """The number of new pixels for a length, and whether both bounds give it."""
    low, high = (math.ceil(Fraction(v) / NEW) for v in length)
    return low, low == high


def last_not_beyond(place, side, count, p):
    """The largest i from 0 to count for which bound number `side` of place(i) is at most p.
    place(0) is 0 and p is above 0, so i = 0 holds."""
    low, high = 0, count + 1
    while high - low > 1:
        mid = (low + high) // 2
        if place(mid)[side] <= p:
            low = mid
        else:
            high = mid
    return low


def sources(place, count, new):
    """For each of the new rows or columns the source, -1 for none, and whether all are
    decided. place(i) are the bounds of line i. Where it is not decided, the smallest
    possible number is given, and -1 is smaller than any row."""
    out, sure = [], True
    end = place(count)
    for i in range(new):
        p = NEW * i + NEW // 2
        if p >= end[0]:
            out.append(-1)
            sure = sure and p >= end[1]
            continue
        first = last_not_beyond(place, 1, count, p)     # surely not beyond
        last = last_not_beyond(place, 0, count, p)      # perhaps not beyond
        out.append(first)
        sure = sure and first == last
    return out, sure


def columns_of(lengths, count, new):
    """As sources, by a division."""
    if lengths.metres:
        low = high = Fraction(lengths.dx)
    else:
        low, high = lengths.w.low(), lengths.w.high()
        if low <= 0:
            return sources(lengths.east, count, new)
    out, sure = [], True
    a, b, c, d = low.numerator, low.denominator, high.numerator, high.denominator
    for j in range(new):
        q = NEW * j + NEW // 2
        most, least = q * b // a, q * d // c
        if most >= count:
            out.append(-1)
            sure = sure and least >= count
        else:
            out.append(least)
            sure = sure and least == most
    return out, sure


def grid_size(kind, H, W, y0, dx, dy, digits=DIGITS):
    lengths = Lengths(kind, y0, dx, dy, digits)
    rows, sure_r = pixels(lengths.down(H))
    columns, sure_c = pixels(lengths.east(W))
    return lengths, rows, columns, sure_r and sure_c


def new_grid(kind, H, W, y0, dx, dy, digits=DIGITS):
    """The source rows, the source columns, and sure."""
    lengths, rows, columns, sure = grid_size(kind, H, W, y0, dx, dy, digits)
    check(rows * columns <= MOST_PIXELS, 'A7')
    source_rows, sure_r = sources(lengths.down, H, rows)
    source_columns, sure_c = columns_of(lengths, W, columns)
    return source_rows, source_columns, sure and sure_r and sure_c


def moved(m, rows, columns, none):
    return [[none if r < 0 or c < 0 else m[r][c] for c in columns] for r in rows]


# ---------------------------------------------------------------- 4. states and changes

def both(*states):
    return 0 if 0 in states else -1 if -1 in states else 1


def states_that_count(s1, s2, s3, regrown):
    if regrown:
        return s1, s2, s3
    two = [[both(a, b) for a, b in zip(*r)] for r in zip(s1, s2)]
    three = [[both(a, b, c) for a, b, c in zip(*r)] for r in zip(s1, s2, s3)]
    return s1, two, three


def change(a, b):
    if a == -1 or b == -1:
        return 2
    return a - b


def changes(s1, s2, s3):
    """For T1 to T2, T2 to T3, T1 to T3: the change, the loss and the gain."""
    out = []
    for early, late in ((s1, s2), (s2, s3), (s1, s3)):
        c = [[change(a, b) for a, b in zip(*r)] for r in zip(early, late)]
        out.append({'change': c,
                    'loss': [[{1: 1, 2: -1}.get(v, 0) for v in r] for r in c],
                    'gain': [[{-1: 1, 2: -1}.get(v, 0) for v in r] for r in c]})
    return out


# ---------------------------------------------------------------- 5. distance to the edge

def distances(inside, state, border, blank):
    H, W = len(state), len(state[0])
    edge = [[(border == 1 and inside[r][c] == 0) or state[r][c] == 0
             or (blank == 1 and state[r][c] == -1) for c in range(W)] for r in range(H)]
    # the rows to the nearest edge pixel of the same column, None if it has none
    up = [[None] * W for _ in range(H)]
    for c in range(W):
        for order in (range(H), range(H - 1, -1, -1)):
            last = None
            for r in order:
                if edge[r][c]:
                    last = r
                if last is not None and (up[r][c] is None or abs(r - last) < up[r][c]):
                    up[r][c] = abs(r - last)
    out = []
    for r in range(H):
        row, near = [], up[r]
        used = any(v is not None for v in near)
        for c in range(W):
            if edge[r][c]:
                row.append(0)
            elif state[r][c] == -1 or not used:
                row.append(-1)
            else:
                m, off = None, 0
                while (m is None or off * off < m) and off < W:
                    for x in (c - off, c + off):
                        if 0 <= x < W and near[x] is not None:
                            v = off * off + near[x]**2
                            m = v if m is None else min(m, v)
                    off += 1
                row.append(math.isqrt(625 * m))
        out.append(row)
    return out


# ---------------------------------------------------------------- 6. the threshold

def threshold(lost, share):
    """lost: the distances of the lost pixels. A number, 'no loss' or 'no edge'."""
    if not lost:
        return 'no loss'
    least = min(lost)
    if least < 0:
        return 'no edge'
    bins = {}
    for d in lost:
        k = (d - least) // 25
        bins[k] = bins.get(k, 0) + 1
    seen = 0
    for k in sorted(bins):              # the sum only grows at a bin that is not empty
        seen += bins[k]
        if 1000 * seen >= share * len(lost):
            return least + 25 * k + 12


# ---------------------------------------------------------------- program A

def maps(kind, H, W, x0, y0, dx, dy, inside, division, s1, s2, s3,
         regrown, border, blank, share, digits=DIGITS):
    if kind not in ('degrees', 'metres'):
        raise ValueError('kind')
    check(within(H, 1, 10**6), 'A1 H')
    check(within(W, 1, 10**6), 'A1 W')
    most = 10**6 if kind == 'metres' else math.inf
    check(within(dx, 1, most), 'A2 dx')
    check(within(dy, 1, most), 'A2 dy')
    if kind == 'degrees':
        check(type(x0) is int and type(y0) is int and x0 >= -180 * DEGREE and y0 <= 60 * DEGREE
              and x0 + W * dx <= 180 * DEGREE and y0 - H * dy >= -60 * DEGREE, 'A3')
    for name, v, low, high in (('regrown', regrown, 0, 1), ('border', border, 0, 1),
                               ('blank', blank, 0, 1), ('share', share, 1, 1000)):
        check(within(v, low, high), 'A4 ' + name)
    given = dict(zip(NAMES, (inside, division, s1, s2, s3)))
    for name in NAMES:
        check(len(given[name]) == H and all(len(r) == W for r in given[name]), 'A5 ' + name)
    for name in NAMES:
        check(all(within(v, *VALUES[name]) for r in given[name] for v in r), 'A6 ' + name)
    rows, columns, sure = new_grid(kind, H, W, y0, dx, dy, digits)
    new = {n: moved(given[n], rows, columns, 0 if n in ('inside', 'division') else -1)
           for n in NAMES}
    as_given = new['s1'], new['s2'], new['s3']
    states = states_that_count(*as_given, regrown)
    far = [distances(new['inside'], s, border, blank) for s in states]
    lost = [far[0][r][c] for r in range(len(rows)) for c in range(len(columns))
            if new['inside'][r][c] == 1 and states[0][r][c] == 1 and states[2][r][c] == 0]
    return {'rows': rows, 'columns': columns, 'sure': sure, 'maps': new, 'states': list(states),
            'changes given': changes(*as_given), 'changes': changes(*states),
            'distances': far, 'threshold': threshold(lost, share)}


# ---------------------------------------------------------------- 7. program B

def class_of(v, V, n):
    if v == V:
        return n
    right, left = (2 * V - v)**n, V**n
    j = 1
    while left << j < right:
        j += 1
    return n + 1 - j


def classes(risk, use, n, top):
    """The classes, and V."""
    most = 10**9
    check(1 <= len(risk) <= most, 'B1')
    check(len(use) == len(risk), 'B2')
    check(within(n, 1, 60), 'B3 n')
    check(within(top, 0, most), 'B4 top')
    check(all(within(v, -1, most) for v in risk), 'B5 risk')
    check(all(within(u, 0, 1) for u in use), 'B6 use')
    known = [v for v, u in zip(risk, use) if u == 1 and v >= 0]
    if not known:
        return [0 if u == 0 else -1 for u in use], 0
    check(top == 0 or max(known) <= top, 'B7')
    V = top or max(known)
    check(V > 0, 'B8')
    return [0 if u == 0 else -1 if v == -1 else class_of(v, V, n) for v, u in zip(risk, use)], V


# ---------------------------------------------------------------- 8. program C

@lru_cache(200_000)
def tangent2(halves, digits=DIGITS):
    """Bounds for the square of the tangent of so many halves of a thousandth of a degree,
    from 0 to below 90 degrees."""
    x = radians(Fraction(halves, 2000), digits)
    t = series(x, 1) / series(x, 0)
    return t * t


def angle(t, digits=DIGITS):
    """The slope whose tangent has the square t, and whether it is decided. The guess is a
    float and only says where to start: the answer rests on the bounds."""
    top, bottom = t.numerator * 10**digits, t.denominator
    s = min(89_999, round(1000 * math.degrees(math.atan(math.sqrt(t)))))

    def surely_not_below(i):                      # t >= the square at i + 1/2
        return top >= tangent2(2 * i + 1, digits).hi * bottom

    def surely_below(i):                          # t < the square at i + 1/2
        return top < tangent2(2 * i + 1, digits).lo * bottom

    while surely_not_below(s):
        s += 1
    while s > 0 and not surely_not_below(s - 1):
        s -= 1
    return s, surely_below(s)


def part(before, own, after, step):
    """A slope along one line, None if there is no neighbour."""
    if before is not None and after is not None:
        return Fraction(10 * (after - before), 2 * step)
    if after is not None:
        return Fraction(10 * (after - own), step)
    if before is not None:
        return Fraction(10 * (own - before), step)
    return None


def slope(H, W, height, east, south, digits=DIGITS):
    """The slopes, and sure for each pixel. A missing slope is sure."""
    check(within(H, 1, 40_000), 'C1 H')
    check(within(W, 1, 40_000), 'C1 W')
    sizes = ('east', east), ('south', south)
    for name, v in sizes:
        check(len(v) == H, 'C2 ' + name)
    for name, v in sizes:
        check(all(within(x, 1000, 10**6) for x in v), 'C3 ' + name)
    check(len(height) == H and all(len(r) == W for r in height), 'C4')
    check(all(v == MISSING or within(v, -100_000, 10**6) for r in height for v in r), 'C5')

    def at(r, c):
        if 0 <= r < H and 0 <= c < W and height[r][c] != MISSING:
            return height[r][c]
        return None

    slopes, sure = [], []
    for r in range(H):
        line, decided = [], []
        for c in range(W):
            own, gx, gy = at(r, c), None, None
            if own is not None:
                gx = part(at(r, c - 1), own, at(r, c + 1), east[r])
                gy = part(at(r - 1, c), own, at(r + 1, c), south[r])
            s, ok = (MISSING, True) if gx is None or gy is None else angle(gx**2 + gy**2, digits)
            line.append(s)
            decided.append(ok)
        slopes.append(line)
        sure.append(decided)
    return slopes, sure
