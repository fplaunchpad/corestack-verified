"""Whole chains from the images to the figure: a plain program for experiments/coverage/images/rule_9.md.

    answer(question)            the answer, or {'refused': name}
    may_be_undecided(question)  for `figures` with `kernel`: for each window whether the rule allows reason 5

README.md gives the form of a question and of its answer. There are four questions: `class maps` (section 3),
`means` (section 4), `figures` (section 5) and `cells` (section 6). Every number is a whole number or an
exact fraction, and only an answer is rounded. The tanh is kept between two bounds, which are made
closer until they decide.
"""
from fractions import Fraction
from functools import lru_cache
from math import ceil, floor

LAST_DAY, LAST_TIME = 84_005, 10**13
DAY, MINUTE = 86_400_000, 60_000
MILLION, BILLION = 10**6, 10**9


class Refused(Exception):
    """The question is refused. The text is the name."""


def refuse_if(bad, name):
    if bad:
        raise Refused(name)


def outside(v, low, high):
    return not low <= v <= high


def nearest(v):
    return floor(v + Fraction(1, 2))


# ------------------------------------------------ days and windows (rule 1, sections 1 and 2)

def is_long(year):
    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)


def first_day(year, month):
    """The first day of a month. Month 13 is January of the next year, and so on."""
    year, month = year + (month - 1) // 12, (month - 1) % 12
    lengths = [31, 29 if is_long(year) else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    return sum(366 if is_long(y) else 365 for y in range(1970, year)) + sum(lengths[:month])


def year_of(day):
    year = 1970
    while first_day(year + 1, 1) <= day:
        year += 1
    return year


def windows_of(way):
    """The windows, or a refusal with Window or Size. Zone stands between the two, so a list with a
    wrong number comes back as None."""
    how = way['way']
    if how == 'one':
        start, end = way['from'], way['to']
        refuse_if(outside(start, 0, LAST_DAY) or outside(end, 0, LAST_DAY) or end < start, 'Window')
        return [(start, end)]
    if how == 'year':
        refuse_if(outside(way['y'], 1970, 2199), 'Window')
        found = [(first_day(way['y'], 7), first_day(way['y'] + 1, 7))]
        refuse_if(found[0][1] > LAST_DAY, 'Window')
        return found
    if how == 'months':
        y, m, n = way['y'], way['m'], way['n']
        refuse_if(outside(y, 1970, 2199) or outside(m, 1, 12), 'Window')
        refuse_if(n > 0 and (n > 12 * 230 or first_day(y, m + n) > LAST_DAY), 'Window')
        return [(first_day(y, m + k), first_day(y, m + k + 1)) for k in range(n)] if 1 <= n <= 1_000 else None
    if how == 'steps':
        A, B, S, L, end = (way[name] for name in ('A', 'B', 'S', 'L', 'end'))
        refuse_if(outside(A, 0, LAST_DAY) or outside(B, 0, LAST_DAY) or B < A or outside(S, 1, 366) or outside(L, 1, 366), 'Window')
        starts = range(A, B + 1, S)
        if end == 'cut':
            found = [(start, min(start + L, B)) for start in starts]
        elif end == 'whole':
            found = [(start, start + L) for start in starts]
        elif end == 'fit':
            found = [(start, start + L) for start in starts if start + L <= B]
        else:
            raise ValueError('no such end')
        refuse_if(any(stop > LAST_DAY for _, stop in found), 'Window')
        return found if len(starts) <= 1_000 else None
    raise ValueError('no such windows')


def is_in(time, window, zone):
    return window[0] * DAY - zone * MINUTE <= time < window[1] * DAY - zone * MINUTE


# ------------------------------------------------ the value of one image (section 2)

def number(v):
    """A whole number as it is, and a decimal [N, e] as the fraction N / 2^e."""
    return Fraction(v[0], 2**v[1]) if type(v) is list else Fraction(v)


def is_wrong_number(v):
    N, e = v if type(v) is list else (v, 0)
    return outside(e, 0, 149) or N is not None and outside(N, -10**16, 10**16)


def is_wrong_line(line):
    _, m, c, d = line
    return outside(m, 1, 10**9) or outside(c, -10**12, 10**12) or outside(d, 1, 10**9)


def is_wrong_limit(limits):
    if limits is None:
        return False
    lo, hi, under = limits
    return outside(lo, -10**12, 10**12) or outside(hi, -10**12, 10**12) or outside(under, 1, 10**9) or lo > hi


def band(x, lines, limits):
    """The value of a band as an exact fraction, or None."""
    if x is None or type(x) is list and x[0] is None:
        return None
    y = number(x)
    for way, m, c, d in lines:
        y = (m * y + c) / d if way == 'forth' else (d * y - c) / m
    if limits is not None:
        lo, hi, under = limits
        if y < Fraction(lo, under) or y > Fraction(hi, under):
            return None
    return y


def bands(image, sensors):
    """p and q of an image. Both are missing in an image that is not clear."""
    _, which, qualities, p, q = image
    sensor = sensors[which - 1]
    if any(quality is None or quality & mask for quality, mask in zip(qualities, sensor['masks'])):
        return None, None
    return band(p, sensor['p'], sensor['limits']), band(q, sensor['q'], sensor['limits'])


def index(p, q, below, zero):
    if p is None or q is None:
        return None
    if below == 'none' and (p < 0 or q < 0):
        return None
    if p + q == 0:
        return Fraction(0) if zero == 'zero' else None
    return (p - q) / (p + q)


def from_images(windows, zone, sensors, images, below, zero, a, b):
    """The refusals of sections 4 and 5. Then the windows, each with p and q of its images."""
    if below not in ('none', 'use') or zero not in ('none', 'zero') or any(line[0] not in ('forth', 'back') for sensor in sensors for line in sensor['p'] + sensor['q']):
        raise ValueError('no question')
    list_of_windows = windows_of(windows)
    refuse_if(outside(zone, -720, 840), 'Zone')
    refuse_if(list_of_windows is None or outside(len(sensors), 1, 8) or len(images) > 10_000 or any(len(sensor['masks']) > 4 or len(sensor['p']) > 3 or len(sensor['q']) > 3 for sensor in sensors), 'Size')
    refuse_if(any(outside(mask, 0, 65_535) for sensor in sensors for mask in sensor['masks']) or any(is_wrong_line(line) for sensor in sensors for line in sensor['p'] + sensor['q'])
              or any(is_wrong_limit(sensor['limits']) for sensor in sensors) or any(outside(image[1], 1, len(sensors)) for image in images), 'Sensor')
    if any(len(image[2]) != len(sensors[image[1] - 1]['masks']) for image in images):
        raise ValueError('no question')
    refuse_if(any(outside(image[0], 0, LAST_TIME) for image in images), 'Time')
    refuse_if(any(quality is not None and outside(quality, 0, 65_535) for image in images for quality in image[2]), 'Quality')
    refuse_if(any(is_wrong_number(image[3]) or is_wrong_number(image[4]) for image in images), 'Value')
    refuse_if(outside(a, 1, 10**9) or outside(b, 1, 10**9), 'Scale')
    values = [(image[0], bands(image, sensors)) for image in images]
    return [[both for time, both in values if is_in(time, window, zone)] for window in list_of_windows]


# ------------------------------------------------ the index of two means (section 4)

def means(below, zero, a, b, **images):
    found = []
    for values in from_images(below=below, zero=zero, a=a, b=b, **images):
        ps, qs = ([both[i] for both in values if both[i] is not None] for i in (0, 1))
        counts = [len(values), len(ps), len(qs)]
        if not values:
            found.append([None, 1, *counts])
        elif not ps or not qs:
            found.append([None, 2, *counts])
        else:
            P, Q = sum(ps) / len(ps), sum(qs) / len(qs)
            if below == 'none' and (P < 0 or Q < 0):
                found.append([None, 3, *counts])
            elif P + Q == 0:
                found.append([0 if zero == 'zero' else None, 4, *counts])
            else:
                found.append([nearest((P - Q) / (P + Q) * a / b), 0, *counts])
    return {'windows': found}


# ------------------------------------------------ median, mean and kernel (section 5)

def middle_two(values):
    """The two in the middle of the list in its order, or twice the one in the middle."""
    values, k = sorted(values), len(values)
    return values[(k - 1) // 2], values[k // 2]


@lru_cache(maxsize=4096)
def bounds_of_tanh(s, p):
    """tanh(s) for a fraction s > 0, between two whole numbers of units of 2^-p. The upper one is never reached.

    tanh(s) = 1 - 2 / (X + 1) with X = e^(2s). For 2s ≥ p + 2 is X > 2^(p + 2), so tanh(s) lies between
    1 - 2^-p and 1. Else X = (e^x)^(2^h) with x = 2s / 2^h ≤ 1/2. The series 1 + x + x²/2 + ... has terms
    above 0, each at most half of the one before, so what is left out is less than the last term."""
    unit = 1 << p
    if 2 * s >= p + 2:
        return unit - 1, unit
    h = max(0, ceil(4 * s).bit_length())
    q = p + h + 2 * ceil(2 * s) * 2 + 20
    one = 1 << q
    low_x, high_x = floor(2 * s * one / 2**h), ceil(2 * s * one / 2**h)
    low = low_term = high = high_term = one
    n = 0
    while high_term > 1:
        n += 1
        low_term, high_term = low_term * low_x // (n * one), -(-high_term * high_x // (n * one))
        low, high = low + low_term, high + high_term
    high += high_term
    for _ in range(h):
        low, high = low * low // one, -(-high * high // one)
    return unit - ceil(Fraction(2 * unit * one, low + one)), unit - floor(Fraction(2 * unit * one, high + one))


def nearest_of_kernel(s, t, a, b):
    """nearest(v · a / b) with v = (tanh(s) + tanh(t)) / 2, for fractions 0 ≤ s ≤ t.

    v · a / b + 1/2 is never a whole number when t > 0. So the answer is the largest whole number that is
    at most the lower bound of it, when it is also the largest one below the upper bound."""
    if t == 0:
        return 0
    p = 64
    while True:
        parts = [(0, 0) if v == 0 else bounds_of_tanh(v, p) for v in (s, t)]
        low, high = (Fraction(sum(part[i] for part in parts) * a, (2 << p) * b) + Fraction(1, 2) for i in (0, 1))
        if floor(low) == ceil(high) - 1:
            return floor(low)
        p *= 2


def is_near_a_half(s, t, a, b):
    """Whether v · a / b is within 10^-30 of a whole number and a half."""
    if t == 0:
        return False
    p = 160
    parts = [(0, 0) if v == 0 else bounds_of_tanh(v, p) for v in (s, t)]
    low, high = (Fraction(sum(part[i] for part in parts) * a, (2 << p) * b) + Fraction(1, 2) for i in (0, 1))
    whole = nearest(low)
    return max(abs(low - whole), abs(high - whole)) <= Fraction(1, 10**30)


def figures(what, below, zero, a, b, decide=None, **images):
    if what not in ('median', 'mean', 'kernel'):
        raise ValueError('no such figure')
    found = []
    for values in from_images(below=below, zero=zero, a=a, b=b, **images):
        indices = [v for v in (index(p, q, below, zero) for p, q in values) if v is not None]
        n, k = len(values), len(indices)
        if n == 0:
            entry = [None, 1, 0, 0]
        elif k == 0:
            entry = [None, 2, n, 0]
        elif what == 'kernel':
            s, t = middle_two([v * v for v in indices])
            entry = [(decide or nearest_of_kernel)(s, t, a, b), 0, n, k]
        else:
            v = sum(middle_two(indices)) / 2 if what == 'median' else sum(indices) / k
            entry = [nearest(v * a / b), 0, n, k]
        found.append(entry)
    return {'windows': found}


# ------------------------------------------------ the class map of a date (section 3)

def year_of_map(day, A, length):
    j = 0
    while day > A + length * (j + 1):
        j += 1
    return year_of(A + length * j)


def class_maps(weights, groups, maps, A, length, images, lo, hi, least, a, b, a2, b2):
    n, T, C = len(weights), len(images), len(maps)
    lists = [group for group in groups if group != 'all']
    if any(type(group) is not list for group in lists) or any(len(classes) != n for _, classes in maps) or any(len(values) != n for _, values in images):
        raise ValueError('no question')
    refuse_if(n > 10**7 or outside(len(groups), 1, 300) or T > 1_000 or n * T > 10**9 or any(outside(len(group), 1, 256) for group in lists) or outside(C, 1, 1_000) or n * C > 10**9, 'Size')
    refuse_if(any(outside(weight, 1, 10**12) for weight in weights), 'Weight')
    refuse_if(any(c is not None and outside(c, 0, 255) for _, classes in maps for c in classes) or any(outside(c, 0, 255) for group in lists for c in group), 'Class')
    refuse_if(outside(lo, -10**13, 10**13) or outside(hi, -10**13, 10**13) or lo > hi, 'Limits')
    refuse_if(any(v is not None and outside(v, -10**13, 10**13) for _, values in images for v in values), 'Value')
    refuse_if(outside(least, 0, MILLION), 'Least')
    refuse_if(outside(a, 1, 10**9) or outside(b, 1, 10**12), 'Scale')
    refuse_if(outside(a2, 1, 10**9) or outside(b2, 1, 10**12), 'Unit')
    years = [year for year, _ in maps]
    refuse_if(outside(A, 0, LAST_DAY) or outside(length, 1, 366) or any(outside(day, 0, LAST_DAY) or day < A for day, _ in images) or any(outside(year, 1970, 2199) for year in years) or len(set(years)) < C, 'Date')
    asked = [year_of_map(day, A, length) for day, _ in images]
    refuse_if(any(year not in years for year in asked), 'Map')

    W = sum(weights)

    def members(classes, group):
        return [i for i in range(n) if group == 'all' or classes[i] is not None and classes[i] in group]

    of_maps = []
    for _, classes in maps:
        figures_of_groups = []
        for group in groups:
            those = members(classes, group)
            S = sum(weights[i] for i in those)
            figures_of_groups.append([len(those), S, nearest(Fraction(MILLION * S, W)) if n else None, nearest(Fraction(S * a2, b2))])
        of_maps.append([sum(weights[i] for i in range(n) if classes[i] is None), figures_of_groups])
    of_images = []
    for year, (_, values) in zip(asked, images):
        classes = maps[years.index(year)][1]
        entries = []
        for group in groups:
            those = members(classes, group)
            S = sum(weights[i] for i in those)
            known = [i for i in those if values[i] is not None and lo <= values[i] <= hi]
            K = sum(weights[i] for i in known)
            reason = 1 if n == 0 else 2 if not those else 3 if not known else 4 if K * MILLION < least * S else 0
            mean = None if reason else nearest(Fraction(sum(weights[i] * values[i] for i in known) * a, K * b))
            entries.append([mean, reason, len(known), K, nearest(Fraction(MILLION * K, S)) if those else None])
        of_images.append([year, entries])
    return {'n': n, 'W': W, 'maps': of_maps, 'images': of_images}


# ------------------------------------------------ a month between four cells (section 6)

def at_the_pixel(cells, right, up, short):
    """The value of an image at the pixel, from the four cells lower left, lower right, upper left, upper right."""
    u, w = Fraction(right, BILLION), Fraction(up, BILLION)
    top = under = Fraction(0)
    for cell, weight in zip(cells, ((1 - u) * (1 - w), u * (1 - w), (1 - u) * w, u * w)):
        if weight == 0:
            continue
        if cell is not None:
            top += weight * cell
            under += weight
        elif short == 'none':
            return None
    return top / under if under else None


def cells(windows, place, images, lo, hi, short, by, what, least, a, b):
    if short not in ('none', 'leave') or by not in ('start', 'days') or what not in ('total', 'mean') or any(len(each) != 4 for _, _, each in images):
        raise ValueError('no question')
    list_of_windows = windows_of(windows)
    refuse_if(list_of_windows is None or len(images) > 1_000, 'Size')
    refuse_if(any(outside(v, 0, BILLION) for v in place), 'Place')
    refuse_if(any(outside(d, 0, LAST_DAY) or outside(s, 1, 8) for d, s, _ in images) or any(d + s > after for (d, s, _), (after, _, _) in zip(images, images[1:])), 'Image')
    refuse_if(any(v is not None and outside(v, -MILLION, MILLION) for _, _, each in images for v in each) or outside(lo, -10**9, 10**9) or outside(hi, -10**9, 10**9) or lo > hi, 'Value')
    refuse_if(outside(least, 1, 366), 'Least')
    refuse_if(outside(a, 1, 10**9) or outside(b, 1, 10**9), 'Scale')
    values = [(d, s, at_the_pixel([v if v is not None and lo <= v <= hi else None for v in each], *place, short)) for d, s, each in images]
    found = []
    for start, end in list_of_windows:
        belong = []
        for d, s, v in values:
            c = max(0, min(d + s, end) - max(d, start)) if by == 'days' else s if start <= d < end else 0
            if c > 0:
                belong.append((v, s, c))
        known = [each for each in belong if each[0] is not None]
        n, C = len(known), sum(c for _, _, c in known)
        if not known:
            found.append([None, 2 if belong else 1, 0, 0])
        elif by == 'days' and C < least:
            found.append([None, 3, n, C])
        else:
            total = sum(v * c / s for v, s, c in known)
            v = total if what == 'total' else total / C if by == 'days' else total / (8 * n)
            found.append([nearest(v * a / b), 0, n, C])
    return {'windows': found}


QUESTIONS = {'class maps': class_maps, 'means': means, 'figures': figures, 'cells': cells}


def answer(question):
    arguments = dict(question)
    asked = QUESTIONS.get(arguments.pop('question'))
    if asked is None:
        raise ValueError('no such question')
    try:
        return asked(**arguments)
    except Refused as why:
        return {'refused': str(why)}


def may_be_undecided(question):
    arguments = {name: v for name, v in question.items() if name != 'question'}
    return [entry[1] == 0 and entry[0] is True for entry in figures(decide=is_near_a_half, **arguments)['windows']]
