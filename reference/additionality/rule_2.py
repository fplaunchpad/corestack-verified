"""Expected loss of forest against the loss that was seen.

Written from the words of experiments/coverage/additionality/rule_2.md alone. Standard
library only, whole numbers only.

    compare(...)   the whole program, with one function for each of the sections 3 to 6

A refusal is the exception Refused. Its reason is the number of the reason in section 7 and
the name of the input, such as '3 early'.
"""
import math

P = 625_000_000                          # mm2 of a pixel
M = -10**18                              # a figure that does not exist
MOST_PIXELS = 16_777_216
MILLION = 1_000_000
NAMES = ('inside', 'first', 'start', 'early', 'late', 'density')
VALUES = {'inside': (0, 1), 'first': (-1, 1), 'start': (-1, 1), 'early': (-1, 1),
          'late': (-1, 1), 'density': (-2, P)}


class Refused(Exception):
    def __init__(self, reason):
        super().__init__(reason)
        self.reason = reason


def within(v, low, high):
    return type(v) is int and low <= v <= high


def check(ok, reason):
    if not ok:
        raise Refused(reason)


def rounded(a, b):
    """R of section 1."""
    return (2 * a + b) // (2 * b)


# ---------------------------------------------------------------- 3. the cells

def side(hectares):
    return math.isqrt(10_000 * hectares) // 25


def point_of(i, g):
    """a of a row, or b of a column."""
    return (2 * i + 1 + g) // (2 * g)


def cells(inside, g, whole):
    """The number of cells found, the kept cells (number, a, b, size), the map of numbers."""
    b_of = [point_of(c, g) for c in range(len(inside[0]))]
    size = {}
    for r, row in enumerate(inside):
        a = point_of(r, g)
        for c, v in enumerate(row):
            if v == 1:
                size[a, b_of[c]] = size.get((a, b_of[c]), 0) + 1
    top = max(size.values(), default=0)
    kept = [ab for ab in sorted(size)
            if (size[ab] == g * g if whole else 1000 * size[ab] > 999 * top)]
    number = {ab: i + 1 for i, ab in enumerate(kept)}
    numbers = [[number.get((point_of(r, g), b_of[c]), 0) if v == 1 else 0
                for c, v in enumerate(row)] for r, row in enumerate(inside)]
    return len(size), [(number[ab], *ab, size[ab]) for ab in kept], numbers


# ---------------------------------------------------------------- 4. the residual

def residuals(numbers, count, loss, density):
    """(counted, actual, predicted, residual) for each kept cell."""
    counted, lost, expected = [0] * count, [0] * count, [0] * count
    for row in zip(numbers, loss, density):
        for k, l, d in zip(*row):
            if k and l != -1 and d >= 0:
                counted[k - 1] += 1
                lost[k - 1] += l
                expected[k - 1] += d
    return [(n, P * l, e, e - P * l) for n, l, e in zip(counted, lost, expected)]


# ---------------------------------------------------------------- 5. both periods

def code(first, early, late):
    if late == 1:
        return 3
    if late == -1:
        return -1
    if early == 1:
        return 2
    if early == -1:
        return -1
    return first


# ---------------------------------------------------------------- 6. the district

def district(inside, start, loss, density):
    unjudged = eligible = lost = predicted = 0
    for row in zip(inside, start, loss, density):
        for i, s, l, d in zip(*row):
            if i == 1 and s == 1:
                if l == -1 or d < 0:
                    unjudged += 1
                else:
                    eligible += 1
                    lost += l
                    predicted += d
    eligible, observed = P * eligible, P * lost
    difference = predicted - observed
    return {'unjudged': unjudged, 'eligible': eligible, 'observed': observed,
            'predicted': predicted, 'difference': difference,
            'error': rounded(MILLION * difference, observed) if observed else M,
            'observed_share': rounded(MILLION * observed, eligible) if eligible else M,
            'predicted_share': rounded(MILLION * predicted, eligible) if eligible else M}


# ---------------------------------------------------------------- the program

def compare(H, W, inside, first, start, early, late, density, period, hectares, whole):
    check(within(H, 1, math.inf), '1 H')
    check(within(W, 1, math.inf), '1 W')
    check(H * W <= MOST_PIXELS, '1 pixels')
    check(within(period, 1, 2), '2 period')
    check(within(hectares, 1, MILLION), '2 hectares')
    check(within(whole, 0, 1), '2 whole')
    given = dict(zip(NAMES, (inside, first, start, early, late, density)))
    for name in NAMES:
        check(len(given[name]) == H and all(len(r) == W for r in given[name]), '3 ' + name)
    for name in NAMES:
        check(all(within(v, *VALUES[name]) for r in given[name] for v in r), '4 ' + name)
    loss = early if period == 1 else late
    g = side(hectares)
    found, kept, numbers = cells(inside, g, whole)
    return {'g': g, 'found': found, 'kept': kept, 'numbers': numbers,
            'residuals': residuals(numbers, len(kept), loss, density),
            'codes': [[code(*v) for v in zip(*r)] for r in zip(first, early, late)],
            'district': district(inside, start, loss, density)}
