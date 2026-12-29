"""The gaps of a raster: a plain program for section 2 of experiments/coverage/images/rule_8.md.

    answer(question)    the answer, or {'refused': name}

README.md gives the form of a question and of its answer. For each gap all cells of the raster
are looked at. Every number is a whole number or an exact fraction, and no root is worked out.
"""
from fractions import Fraction
from math import lcm

MOST = 10**15
TIES = ('mean', 'column', 'row')


class Refused(Exception):
    """The question is refused. The text is the name."""


def refuse_if(bad, name):
    if bad:
        raise Refused(name)


def outside(v, low, high):
    return not low <= v <= high


def nearest(v):
    return (2 * v.numerator + v.denominator) // (2 * v.denominator)


def sign(v):
    return (v > 0) - (v < 0)


def sign_of_two(p, m, q, n):
    """The sign of p√m + q√n, for whole numbers with m and n from 0 on."""
    return sign(sign(p) * p * p * m + sign(q) * q * q * n)


def sign_of_three(x, y, k, z, l):
    """The sign of x + y√k + z√l. When the first two and the last have different signs, the larger
    square decides: (x + y√k)² - z²l = x² + y²k - z²l + 2xy√k."""
    first, last = sign_of_two(x, 1, y, k), sign(z * l)
    if first * last >= 0:
        return sign(first + last)
    return first * sign_of_two(x * x + y * y * k - z * z * l, 1, 2 * x * y, k)


def sign_of_sum(terms):
    """The sign of Σ e√n over up to four pairs (e, n) of whole numbers."""
    (p, m), (q, n), (r, k), (s, l) = [*terms, *[(0, 1)] * (4 - len(terms))]
    first, last = sign_of_two(p, m, q, n), sign_of_two(r, k, s, l)
    if first * last >= 0:
        return sign(first + last)
    # (p√m + q√n)² - (r√k + s√l)²
    return first * sign_of_three(p * p * m + q * q * n - r * r * k - s * s * l, 2 * p * q, m * n, -2 * r * s, k * l)


def filled(quarters, a, b):
    """The largest whole k with Σ c / √n ≥ 0 for c = 2av - (2k - 1)b, over pairs (v, n)."""
    under = lcm(*(n * v.denominator for v, n in quarters))

    def holds(k):
        return sign_of_sum([(int((2 * a * v - (2 * k - 1) * b) * (under // n)), n) for v, n in quarters]) >= 0

    # The value lies between the smallest and the largest v, and nearest(...) grows.
    low = nearest(Fraction(min(v for v, _ in quarters) * a, b))
    high = nearest(Fraction(max(v for v, _ in quarters) * a, b)) + 1
    while high - low > 1:                                # low holds, high does not
        middle = (low + high) // 2
        low, high = (middle, high) if holds(middle) else (low, middle)
    return low


def value_of_quarter(found, i, j, tie, reach):
    """(v, n) for the valid cells (n, x, y, value) of a quarter, or None when it is empty."""
    if not found:
        return None
    n = min(cell[0] for cell in found)
    if n > reach * reach:
        return None
    nearest_ones = [cell for cell in found if cell[0] == n]
    if tie == 'mean':
        return Fraction(sum(value for *_, value in nearest_ones), len(nearest_ones)), n
    away = (lambda cell: abs(cell[1] - i)) if tie == 'column' else (lambda cell: abs(cell[2] - j))
    return Fraction(min(nearest_ones, key=away)[3]), n


def gaps(cells, low, reach, tie, a, b):
    if tie not in TIES or isinstance(reach, str) and reach != 'size' or len(set(map(len, cells))) > 1:
        raise ValueError('no question')
    H, W = len(cells), len(cells[0]) if cells else 0
    refuse_if(outside(H, 1, 4_000) or outside(W, 1, 4_000), 'Size')
    refuse_if(reach != 'size' and outside(reach, 1, 10_000), 'Reach')
    refuse_if(outside(low, -MOST, MOST), 'Low')
    refuse_if(any(v is not None and outside(v, -MOST, MOST) for row in cells for v in row), 'Value')
    refuse_if(outside(a, 1, 10**9) or outside(b, 1, 10**9), 'Scale')
    if reach == 'size':
        reach = max(W, H)
    valid = [(x, y, v) for y, row in enumerate(cells) for x, v in enumerate(row) if v is not None and v >= low]
    is_valid = {(x, y) for x, y, _ in valid}
    values, marks = [[None] * W for _ in cells], [[2] * W for _ in cells]
    for x, y, v in valid:
        values[y][x], marks[y][x] = nearest(Fraction(v * a, b)), 0
    for j in range(H):
        for i in range(W):
            if (i, j) in is_valid:
                continue
            quarters = {(right, lower): [] for right in (False, True) for lower in (False, True)}
            for x, y, v in valid:
                quarters[x > i, y > j].append(((x - i)**2 + (y - j)**2, x, y, v))
            known = [its for its in (value_of_quarter(found, i, j, tie, reach) for found in quarters.values()) if its]
            if known:
                values[j][i], marks[j][i] = filled(known, a, b), 1
    return {'values': values, 'marks': marks}


def answer(question):
    arguments = dict(question)
    if arguments.pop('question') != 'gaps':
        raise ValueError('no such question')
    try:
        return gaps(**arguments)
    except Refused as why:
        return {'refused': str(why)}
