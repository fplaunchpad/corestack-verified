"""The rule of ../rule_1.md in Python, with whole numbers, fractions and bounds. A test, not a proof."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from math import isqrt

getcontext().prec = 60
SLACK = D(10) ** -45          # every function below is right to far less than this
CELL = 25_000                 # mm
UNIT = 10 ** 15               # positions: units in a degree
M = -1_000_000                # missing height or slope


class Refused(Exception): pass


# --- real functions, to about 50 digits
def arctan_inv(n):
    s, k, t = D(0), 0, D(1) / n
    while abs(t) > D(10) ** -58:
        s += t / (2 * k + 1) * (-1) ** k; k += 1; t /= n * n
    return s


PI = 4 * (4 * arctan_inv(5) - arctan_inv(239))


def sin(x):
    s, t, k = D(0), x, 1
    while abs(t) > D(10) ** -58: s += t; t = -t * x * x / ((k + 1) * (k + 2)); k += 2
    return s


def artanh(x):
    s, t, k = D(0), x, 1
    while abs(t) > D(10) ** -58: s += t / k; t *= x * x; k += 2
    return s


F = D(1) / D('298.257223563'); E2 = F * (2 - F); E = E2.sqrt(); A = D(6378137) * 1000   # mm
K0 = (D(3) / 4).sqrt() / (1 - E2 / 4).sqrt()


def north(units):
    """Distance on the map from the equator to a latitude, in mm."""
    s = sin(D(units) / UNIT * PI / 180)
    return A / (2 * K0) * (1 - E2) * (s / (1 - E2 * s * s) + artanh(E * s) / E)


def east_per_unit(): return A * K0 * PI / 180 / UNIT


def grid(kind, x0, y0, dx, dy, H, W):
    """Row and column of the source for each row and column of the new grid, -1 for none."""
    if not (1 <= H <= 1_000_000 and 1 <= W <= 1_000_000): raise Refused('size')
    if dx < 1 or dy < 1: raise Refused('step')
    if kind == 'degrees':
        if not (-180 * UNIT <= x0 and x0 + W * dx <= 180 * UNIT and y0 <= 60 * UNIT and y0 - H * dy >= -60 * UNIT): raise Refused('place')
        w = east_per_unit() * dx
        top = north(y0); down = [top - north(y0 - r * dy) for r in range(H + 1)]
    else:
        if dx > 1_000_000 or dy > 1_000_000: raise Refused('step')
        w = D(dx); down = [D(r * dy) for r in range(H + 1)]
    count = lambda v: int((v / CELL).to_integral_value(rounding='ROUND_CEILING'))
    rows, cols = count(down[H]), count(W * w)
    if rows * cols > 16_777_216: raise Refused('new size')
    out = []
    r = 0
    for i in range(rows):
        p = D((2 * i + 1) * (CELL // 2))
        while r < H and down[r + 1] <= p: r += 1
        out.append(r if r < H else -1)
    c = [int(D((2 * j + 1) * (CELL // 2)) / w) for j in range(cols)]
    return out, [v if v < W else -1 for v in c]


def both(a, b):               # forest in an earlier and in a later year
    return 0 if a == 0 or b == 0 else -1 if a == -1 or b == -1 else 1


def states(s1, s2, s3, regrown):
    if regrown: return s1, s2, s3
    t = both(s1, s2)
    return s1, t, both(t, s3)


def change(a, b): return 2 if a == -1 or b == -1 else 1 if (a, b) == (1, 0) else -1 if (a, b) == (0, 1) else 0
def loss(c): return -1 if c == 2 else int(c == 1)
def gain(c): return -1 if c == 2 else int(c == -1)


def is_edge(inside, s, border, blank):
    if border and not inside: return True
    return s == 0 or (s == -1 and blank == 1)


def distances(inside, s, border=1, blank=0):
    """Maps as lists of rows. By trying every pair."""
    H, W = len(s), len(s[0])
    t = [(r, c) for r in range(H) for c in range(W) if is_edge(inside[r][c], s[r][c], border, blank)]
    def one(r, c):
        if is_edge(inside[r][c], s[r][c], border, blank): return 0
        if s[r][c] == -1: return -1
        if not t: return -1
        return isqrt(625 * min((r - a) ** 2 + (c - b) ** 2 for a, b in t))
    return [[one(r, c) for c in range(W)] for r in range(H)]


def threshold(d, share):
    """d: distances of the lost pixels."""
    if not d: return None
    m = min(d); n = {}
    for v in d: n[(v - m) // 25] = n.get((v - m) // 25, 0) + 1
    k = s = 0
    while True:
        s += n.get(k, 0)
        if 1000 * s >= share * len(d): return m + 25 * k + 12
        k += 1


def risk_class(v, top, n):
    if v == top: return n
    j = 1
    while 2 ** j * top ** n < (2 * top - v) ** n: j += 1
    return n + 1 - j


def risk_classes(v, use, top, n):
    known = [a for a, u in zip(v, use) if u and a >= 0]
    if any(a > top > 0 for a in known): raise Refused('above the top')
    t = top or max(known, default=0)
    if known and t == 0: raise Refused('no risk')
    return [0 if not u else -1 if a < 0 else risk_class(a, t, n) for a, u in zip(v, use)]


def tangent2(z, r, c, east, south):
    """The square of the tangent, or None. Heights in cm, the size of the pixels of each row in mm."""
    H, W = len(z), len(z[0]); at = lambda a, b: z[a][b] if 0 <= a < H and 0 <= b < W else M
    here = at(r, c)
    if here == M: return None
    def part(p, q, step):
        if p != M and q != M: return Q(10 * (q - p), 2 * step)
        if q != M: return Q(10 * (q - here), step)
        if p != M: return Q(10 * (here - p), step)
        return None
    x, y = part(at(r, c - 1), at(r, c + 1), east[r]), part(at(r - 1, c), at(r + 1, c), south[r])
    return None if x is None or y is None else x * x + y * y


def degrees(t):
    """Nearest thousandth of a degree to the angle whose squared tangent is t."""
    if t is None: return M
    v = (D(t.numerator) / t.denominator).sqrt()
    def tan2(x): s = sin(x * PI / 180); return s * s / (1 - s * s)
    lo, hi = 0, 90_000        # the angle is at or above lo - 1/2 and below hi + 1/2
    while lo < hi:
        m = (lo + hi + 1) // 2
        if tan2((D(m) - D('0.5')) / 1000) <= v * v: lo = m
        else: hi = m - 1
    return lo


def slopes(z, east, south): return [[degrees(tangent2(z, r, c, east, south)) for c in range(len(z[0]))] for r in range(len(z))]
