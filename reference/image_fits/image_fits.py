"""A series filled from another one, a profile over rings, and two columns that should agree:
a plain program for the words of experiments/coverage/images/rule_6.md.

Every number is a whole number or a fraction; there is no floating-point number. `None` is the
mark for missing. `Refused` is raised where the rule refuses a question, with the name of the
refusal. `answer` takes a question as a dictionary, which README.md describes, and gives its
answer as one.
"""
from bisect import bisect_left
from fractions import Fraction
from functools import cache
from math import floor, lcm

BILLION = 10**9
LARGE = 10**15                                           # of a ring, a threshold and a cell
LARGEST_BAND = 10**40
DAY = 86_400_000                                         # milliseconds
LAST_DAY = 84_005
LAST_TIME = 10**13


class Refused(Exception):
    pass


def refuse_if(bad, name):
    if bad:
        raise Refused(name)


def one_of(word, words):
    """A word that is no choice makes no question of the rule, so it is no refusal."""
    if word not in words:
        raise ValueError(f'{word!r} is none of {words}')


def outside(v, low, high):
    return not low <= v <= high


def outside_or_missing(v, low, high):
    """Whether v is a number outside the range. A missing one is not."""
    return v is not None and outside(v, low, high)


def bad_scale(a, b):
    return outside(a, 1, BILLION) or outside(b, 1, BILLION)


def nearest(v):
    return floor(v + Fraction(1, 2))


def median(numbers):
    """Of one number or more."""
    numbers = sorted(numbers)
    k = len(numbers)
    return Fraction(numbers[(k - 1) // 2] + numbers[k // 2]) / 2


# ------------------------------------------------ section 2: the line by least squares

def line(pairs):
    """The slope, the offset and the square. All are None when there is no line, and the square
    alone when all y are equal."""
    n = len(pairs)
    x, y = sum(x for x, _ in pairs), sum(y for _, y in pairs)
    e = n * sum(x * x for x, _ in pairs) - x * x
    if e == 0:
        return None, None, None
    f = n * sum(y * y for _, y in pairs) - y * y
    c = n * sum(x * y for x, y in pairs) - x * y
    slope = Fraction(c) / e
    return slope, (y - slope * x) / n, Fraction(c * c) / (e * f) if f else None


# ------------------------------------------------ section 3: a series filled from another one

def value_of_image(p, q, zero):
    if p is None or q is None or p < 0 or q < 0:
        return None
    if p + q == 0:
        return Fraction(0) if zero == 'zero' else None
    return Fraction(p - q, p + q)


def mark_of(quality):
    if quality == 0:
        return 8
    if quality == 1:
        return 5
    return 2 if quality >= 2 else 10


def filled(first, last, step, length, end, own, modis, before, after, quality, fit_to, least, zero, a, b):
    """An image of its own is (time, p, q), and one of MODIS (time, value, quality)."""
    one_of(end, ('whole', 'cut'))
    one_of(quality, ('median', 'worst'))
    one_of(zero, ('none', 'zero'))
    refuse_if(outside(first, 0, LAST_DAY) or outside(last, 0, LAST_DAY) or outside(step, 1, 366) or outside(length, 1, 366)
              or outside(before, 0, 366) or outside(after, 0, 366) or last < first, 'Dates')
    dates = range(first, last + 1, step)
    refuse_if(len(dates) > 400 or len(own) > 10_000 or len(modis) > 10_000, 'Size')
    refuse_if(any(outside(time, 0, LAST_TIME) for time, _, _ in [*own, *modis]), 'Time')
    refuse_if(any(outside_or_missing(v, -LARGEST_BAND, LARGEST_BAND) for _, *bands in own for v in bands)
              or any(outside_or_missing(v, -BILLION, BILLION) for _, v, _ in modis), 'Value')
    refuse_if(any(outside_or_missing(g, 0, 3) for _, _, g in modis) or outside(fit_to, 0, 3), 'Quality')
    refuse_if(outside(least, 2, 400), 'Least')
    refuse_if(bad_scale(a, b), 'Scale')

    own = sorted(((time, value_of_image(p, q, zero)) for time, p, q in own), key=lambda image: image[0])
    modis = sorted(modis, key=lambda image: image[0])
    own_times, modis_times = [image[0] for image in own], [image[0] for image in modis]

    def between(images, times, d, e):
        """The images in the days from d to e."""
        return images[bisect_left(times, d * DAY):bisect_left(times, e * DAY)]

    found = []                                           # own value, its number, value of MODIS, quality
    for d in dates:
        e = min(d + length, last) if end == 'cut' else d + length
        values = [v for _, v in between(own, own_times, d, e) if v is not None]
        images = between(modis, modis_times, d - before, d + after)
        others = [v for _, v, _ in images if v is not None]
        marks = [g for _, _, g in images if g is not None]
        found.append((median(values) if values else None, len(values), median(others) if others else None,
                      3 if not marks else max(marks) if quality == 'worst' else median(marks)))

    pairs = [(x, y) for y, _, x, g in found if x is not None and y is not None and g <= fit_to]
    slope = offset = square = None
    because = 1
    if len(pairs) >= least:
        slope, offset, square = line(pairs)
        because = 2 if slope is None else 0

    def of_date(y, count, x, g):
        if y is not None:
            return [nearest(y * a / b), 0, 10, count]
        if x is None:
            return [None, 2, None, 0]
        if slope is None:
            return [None, 3, None, 0]
        return [nearest((slope * x + offset) * a / b), 1, mark_of(g), 0]

    return {'dates': [of_date(*each) for each in found], 'pairs': len(pairs), 'because': because,
            'sign': None if slope is None else (slope > 0) - (slope < 0),
            'square': None if square is None else nearest(square * 10**6)}


# ------------------------------------------------ section 4: a profile over rings

@cache
def polynomials(n, g):
    """p(0) to p(g) of the rule at the places 0 to n - 1, and the sum of the squares of each.
    Each is multiplied by a number that makes it whole, which changes no smoothed value."""
    all_of_them, before, now = [], [Fraction(0)] * n, [Fraction(1)] * n
    for k in range(g + 1):
        whole = lcm(*(v.denominator for v in now))
        values = [int(v * whole) for v in now]
        all_of_them.append((values, sum(v * v for v in values)))
        weight = Fraction(k * k * (n * n - k * k), 4 * (4 * k * k - 1))
        before, now = now, [(i - Fraction(n - 1, 2)) * v - weight * u for i, (u, v) in enumerate(zip(before, now))]
    return all_of_them


def smooth(rings, degree):
    n = len(rings)
    s = [Fraction(0)] * n
    for values, squares in polynomials(n, min(degree, n - 1)):
        share = Fraction(sum(v * ring for v, ring in zip(values, rings)), squares)
        s = [old + v * share for old, v in zip(s, values)]
    return s


def slopes_of_pieces(s):
    slopes = []
    for start in range(0, len(s) - 1, 3):                # neighbours share a place
        slope, _, _ = line([*enumerate(s[start:start + 4])])
        slopes.append(slope)
    return slopes


def profile(rings, threshold, degree, start, inner, apart, a, b):
    one_of(start, ('first', 'third', 'best'))
    refuse_if(outside(len(rings), 4, 64), 'Size')
    refuse_if(any(outside_or_missing(ring, -LARGE, LARGE) for ring in rings), 'Value')
    refuse_if(outside(threshold, 1, LARGE), 'Threshold')
    refuse_if(outside(degree, 0, 12), 'Degree')
    refuse_if(outside(inner, 0, 10**6) or outside(apart, 1, 10**6), 'Rings')
    refuse_if(bad_scale(a, b), 'Scale')
    if None in rings:
        return {'distance': None, 'reason': 1, 'flag': None, 'score': None}
    m = slopes_of_pieces(smooth(rings, degree))
    count = len(m)

    def score(k, j):
        return -sum(m[k:j + 1])

    flag = any(score(k, j) >= threshold for k in range(3) for j in range(k + 2, min(k + 6, count)))
    taken = None
    for k in {'first': [0], 'third': [2], 'best': [0, 1, 2]}[start]:
        for j in range(count - 2, k - 1, -1):            # so the first of equal ones is the one to take
            v = score(k, j)
            if v >= threshold and (taken is None or v > taken[0]):
                taken = v, j
    if taken is None:
        return {'distance': None, 'reason': 2, 'flag': int(flag), 'score': None}
    v, j = taken
    return {'distance': inner + 3 * apart * (j + 1), 'reason': 0, 'flag': int(flag), 'score': nearest(v * a / b)}


# ------------------------------------------------ section 5: two columns that should agree

def middle_slope(pairs):
    """The median of the slopes of all two pairs with different x, of which there is one or more.

    They are put in order by the whole part of slope · 2^103. Two slopes that differ have
    denominators of at most 2 · 10^15, so they are at least 1 / (4 · 10^30) apart, which is more
    than 2^-103, and have different whole parts. So equal whole parts mean equal slopes."""
    pairs = sorted(pairs)
    slopes = []
    for i, (x1, y1) in enumerate(pairs):
        for x2, y2 in pairs[i + 1:]:
            if x1 < x2:
                slopes.append((((y2 - y1) << 103) // (x2 - x1), y2 - y1, x2 - x1))
    slopes.sort()
    k = len(slopes)
    return sum(Fraction(rise, run) for _, rise, run in (slopes[(k - 1) // 2], slopes[k // 2])) / 2


def cells(pairs, cell, least, ratio, area):
    """A pair is (x, y), and a scale (a, b)."""
    refuse_if(outside(len(pairs), 1, 1000), 'Size')
    refuse_if(any(outside(v, -LARGE, LARGE) for pair in pairs for v in pair), 'Value')
    refuse_if(outside(cell, 1, 10**18), 'Area')
    refuse_if(outside(least, 2, 1000), 'Least')
    refuse_if(bad_scale(*ratio) or bad_scale(*area), 'Scale')
    ratio, area = Fraction(*ratio), Fraction(*area)
    error = median(abs(x - y) for x, y in pairs)
    figures = {'error': [nearest(error * area), 0], 'percent': [nearest(10_000 * error / cell), 0]}
    names = ('slope', 'offset', 'square', 'middle slope', 'middle offset')
    reason = 1 if len(pairs) < least else 2 if len({x for x, _ in pairs}) == 1 else 0
    if reason:
        return {**{name: [None, reason] for name in names}, **figures}
    slope, offset, square = line(pairs)
    middle = middle_slope(pairs)
    middle_offset = median(y for _, y in pairs) - middle * median(x for x, _ in pairs)
    return {'slope': [nearest(slope * ratio), 0], 'offset': [nearest(offset * area), 0],
            'square': [None, 3] if square is None else [nearest(square * ratio), 0],
            'middle slope': [nearest(middle * ratio), 0], 'middle offset': [nearest(middle_offset * area), 0], **figures}


# ------------------------------------------------ a question and its answer

QUESTIONS = {'filled': filled, 'profile': profile, 'cells': cells}


def answer(question):
    """`question` has the name of the question under 'question', and the arguments of its
    function under their names. The answer is a dictionary, {'refused': name} for a refusal."""
    arguments = dict(question)
    try:
        return QUESTIONS[arguments.pop('question')](**arguments)
    except Refused as why:
        return {'refused': str(why)}
