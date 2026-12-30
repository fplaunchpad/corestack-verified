"""Section 4 of rule_10.md in Python, with fractions, written from its words and not from the Vox files. It is a second program to test against and no proof.
answer(q) takes the numbers of a line, None for M, and gives the numbers of the answer. The cosine is that of the latitude itself, from its series, with pi from Machin's
formula: cosine_spec.ml takes that of twice the latitude, and pi from a list of digits."""
import datetime, functools
from fractions import Fraction as F
NOTHING, ZONE, SIZE, TIME, VALUE, LABEL, YEAR, HEIGHT, LATITUDE, GRID, LIMIT = 2, 12, 13, 14, 15, 27, 30, 31, 32, 33, 34
G = 10 ** 9; DAY = 86_400_000; T13 = 10 ** 13; EPOCH = datetime.date(1970, 1, 1); U = 10 ** 80
# How far from the square of the cosine a slope is not decided. The program has 1 / (2 x 10^40), and none of the tests comes so close. A test build has wider bounds.
WIDTH = F(0)
class NoQuestion(Exception): pass
def off(low, v, high): return v is not None and not low <= v <= high
def arctan(n):
    """arctan (1 / n) in units of 1 / U."""
    total, power, k = 0, U // n, 1
    while power: total += power // k if k % 4 == 1 else -(power // k); power //= n * n; k += 2
    return total
PI = 4 * (4 * arctan(5) - arctan(239))
@functools.cache
def squared_cosine(latitude):
    """(cos latitude)^2 for a latitude in degrees, a fraction, within 10^-70."""
    x = PI * abs(latitude.numerator) // (180 * latitude.denominator); term = total = U; k = 0
    while term: term = term * x // U * x // U // ((k + 1) * (k + 2)); k += 2; total += term if k % 4 == 0 else -term
    return F(total, U) ** 2
def centre(per, edge, row): return edge - F(2 * row + 1, 2 * per)
def steep(h, per, edge, row, degree, top, under):
    """1, 0 or None, and the reason."""
    own, west, east, south, north = h
    if None in h: return None, 1
    s = F(2 * degree, 1000 * per); x, y, c, t = east - west, north - south, squared_cosine(centre(per, edge, row)), F(top, under); k = t * s * s - y * y
    if k > 0 and x:
        if abs(F(x * x) / k - c) < WIDTH: return None, 5
        # No question of the tests comes so close to the limit that these bounds of the cosine could be on either side.
        if abs(F(x * x) / k - c) < F(1, 10 ** 30): raise ArithmeticError(f'close to the limit: {h} {per} {edge} {row}')
    return int(x * x + y * y * c >= t * s * s * c) if x else int(y * y >= t * s * s), 0
def index(a, b): return None if a is None or b is None or a < 0 or b < 0 else 0 if a + b == 0 else (2 * (a - b) * 10 ** 6 + (a + b)) // (2 * (a + b))
def largest(l): return max((v for v in l if v is not None), default=None)
def slope_fault(q):
    h, (per, edge, row, degree, top, under) = q[:5], q[5:11]
    if any(off(-1000, v, 10_000) for v in h): return HEIGHT
    if off(1, per, 10 ** 6) or off(1, degree, 112_000_000): return GRID
    if off(-59, edge, 60) or row < 0 or centre(per, edge, row) < -60: return LATITUDE
    if off(1, top, G) or off(1, under, G): return LIMIT
def label_fault(start, y, zone, cloud, scenes):
    if off(0, start, 255): return LABEL
    if off(1970, y, 2199): return YEAR
    if off(-720, zone, 840): return ZONE
    if len(scenes) > 10_000: return SIZE
    if any(off(0, s[0], T13) for s in scenes): return TIME
    if off(0, cloud, 10 ** 8) or any(off(0, s[1], 10 ** 8) or off(0, s[2], 65_535) or any(off(-G, v, G) for v in s[3:]) for s in scenes): return VALUE
STEPS = (5, 0, lambda v: v == 1, 1, 6), (5, 1, lambda v: v < 150_000, 150_000, 7), (6, 1, lambda v: v < 300_000, 300_000, 7)
def followed(start, figures):
    """The label, its last step, and the state and the distance of each step."""
    label, last, told = start, 0, []
    for i, (among, place, test, limit, to) in enumerate(STEPS, 1):
        v = figures[place]; state = 5 if label is None else 0 if label != among else 3 if v is None else 2 if test(v) else 1; told += [state, v - limit if state in (1, 2) else None]
        if state == 2: label, last = to, i
    return [label, last, *told]
def answer(q):
    try:
        kind, *q = q or [None]
        if kind not in (1, 2) or len(q) < 11 or None in q[5:11]: raise NoQuestion
        if kind == 1:
            if len(q) != 11: raise NoQuestion
            if why := slope_fault(q): return [why]
            return [0, *steep(q[:5], *q[5:11])]
        if len(q) < 16 or None in q[12:16]: raise NoQuestion
        start, y, zone, cloud, n, *l = q[11:]
        if n < 0 or len(l) != 6 * n or None in l[::6]: raise NoQuestion
    except NoQuestion: return [NOTHING]
    scenes = [l[i:i + 6] for i in range(0, len(l), 6)]
    if why := slope_fault(q) or label_fault(start, y, zone, cloud, scenes): return [why]
    first, end = ((datetime.date(k, m, d) - EPOCH).days for k, m, d in ((y, 7, 1), (y + 1, 6, 30))); seen = []
    for t, share, qa, b3, b4, b8 in scenes:
        if first <= (t + zone * 60_000) // DAY < end and share is not None and share < cloud and qa is not None and not qa >> 10 & 3: seen.append((b3, b4, b8))
    (is_steep, why), green = steep(q[:5], *q[5:11]), largest(index(b8, b4) for _, b4, b8 in seen)
    ways = [followed(start, (v, green)) for v in ((0, 1) if why == 5 else (is_steep,))]; label, *rest = [v if v == w else None for v, w in zip(ways[0], ways[-1])]
    return [0, is_steep, why, largest(index(b3, b8) for b3, _, b8 in seen), green, label, 5 if ways[0][0] != ways[-1][0] else 0, *rest]
