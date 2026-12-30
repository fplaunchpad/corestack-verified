"""Made-up questions for rule_9.md, their answers worked out in another way, and what each question can find.

    made_up.py [SEED [COUNT [KIND]]] [--write | --cases]

KIND is `class maps`, `means`, `figures`, `kernel`, `cells`, `refused images` or `refused days`; without it all are made. A case of a question is
a *slip*: a fault that changes the answer of this question. This file works out the answer once by the rule and once
with each slip. It ends with an error when a slip is found by fewer than 20 of 2,000 questions, when a refusal stands
beside the next too seldom, or when image_chains.py gives another answer. README.md gives the form of a question.
"""
import json
import math
import random
import sys
from collections import Counter
from datetime import date
from decimal import Decimal, localcontext
from functools import lru_cache

DAY, MINUTE, LAST_DAY, LAST_TIME = 86_400_000, 60_000, 84_005, 10**13
EPOCH = date(1970, 1, 1).toordinal()
E9 = 10**9
SLIP = [None]


def slip(name):
    """Whether this fault is to be made."""
    return SLIP[0] == name


# ================================================ the second way
# A fraction is a pair of whole numbers (top, bottom) with bottom > 0. It is not brought to its lowest terms.

def pair(top, bottom):
    return (top, bottom) if bottom > 0 else (-top, -bottom)


def less(v, w):
    return v[0] * w[1] < w[0] * v[1]


def same(v, w):
    return v[0] * w[1] == w[0] * v[1]


def rounded(v, a, b):
    """nearest(v · a / b)"""
    top, bottom = v[0] * a, v[1] * b
    if slip('a half goes down'):
        return -((bottom - 2 * top) // (2 * bottom))
    if slip('a half goes away from 0') and top < 0:
        return -((2 * -top + bottom) // (2 * bottom))
    if slip('cut off and not rounded'):
        return top // bottom
    return (2 * top + bottom) // (2 * bottom)


def in_steps(v, a, b=1):
    """v, rounded to a whole number of b / a"""
    return (2 * v[0] * a + v[1] * b) // (2 * v[1] * b) * b, a


def total(values):
    top, bottom = 0, 1
    for t, u in values:
        top, bottom = top * u + t * bottom, bottom * u
    return top, bottom


def mean_of_two(s, t):
    return s[0] * t[1] + t[0] * s[1], 2 * s[1] * t[1]


def day_of(year, month):
    return date(year + (month - 1) // 12, (month - 1) % 12 + 1, 1).toordinal() - EPOCH


def year_of(day):
    return date.fromordinal(day + EPOCH).year


def windows_of(way):
    if way['way'] == 'one':
        return [(way['from'], way['to'])]
    if way['way'] == 'year':
        return [(day_of(way['y'], 7), day_of(way['y'] + 1, 7))]
    if way['way'] == 'months':
        starts = [day_of(way['y'], way['m'] + k) for k in range(way['n'] + 1)]
        return list(zip(starts, starts[1:]))
    found, start, end = [], way['A'], way['end']
    if slip('`whole` for `cut`') and end == 'cut':
        end = 'whole'
    if slip('`cut` for `fit`') and end == 'fit':
        end = 'cut'
    while start <= way['B']:
        stop = start + way['L']
        if end == 'cut' and stop > way['B']:
            stop = way['B']
        if end != 'fit' or stop <= way['B']:
            found.append((start, stop))
        start += way['S']
    return found


def holds(window, time, zone):
    if slip('no zone'):
        zone = 0
    if slip('the zone the other way'):
        zone = -zone
    if slip('a window without its first moment'):
        time -= 1
    if slip('a window with the first moment of its end') and time + zone * MINUTE == window[1] * DAY:
        return True
    return window[0] <= (time + zone * MINUTE) // DAY < window[1]


def bits(v):
    return {k for k in range(16) if v // 2**k % 2}


def value(x, lines, limits):
    if x is None or type(x) is list and x[0] is None:
        return (0, 1) if slip('a missing band is 0') else None
    v = (x[0], 1 if slip('a decimal without its e') else 2**x[1]) if type(x) is list else (x, 1)
    if slip('the lines in the other order'):
        lines = lines[::-1]
    if slip('no line'):
        lines = []
    steps = [v]
    for way, m, c, d in lines:
        if slip('`forth` for `back`'):
            way = 'forth'
        elif slip('`back` for `forth`'):
            way = 'back'
        top, bottom = v
        v = pair(m * top + c * bottom, d * bottom) if way == 'forth' else pair(d * top - c * bottom, m * bottom)
        if slip('millionths after each line'):
            v = in_steps(v, 10**6)
        steps.append(v)
    if limits is not None and not slip('no limits'):
        lo, hi, under = limits
        if slip('a limit without its `under`'):
            under = 1
        looked_at = steps[0] if slip('the limits before the lines') else steps[-2] if slip('the limits before the last line') and len(steps) > 1 else v
        low, high = less(looked_at, (lo, under)), less((hi, under), looked_at)
        if slip('a value at a limit is outside'):
            low, high = low or same(looked_at, (lo, under)), high or same(looked_at, (hi, under))
        if low or high:
            return (lo if low else hi, under) if slip('a value outside is put at the limit') else None
    if slip('a band is rounded to a whole number'):
        v = in_steps(v, 1)
    if slip('a band is rounded to millionths'):
        v = in_steps(v, 10**6)
    return v


def bands(image, sensors):
    """p, q, and whether the image is clear"""
    _, which, qualities, p, q = image
    own, after = sensors[which - 1], sensors[which % len(sensors)]
    masks = after['masks'] if slip('the masks of the next sensor') else own['masks']
    limits = after['limits'] if slip('the limits of the next sensor') else own['limits']
    lines = after if slip('the lines of the next sensor') else sensors[0] if slip('the lines of the first sensor') else own
    of_p, of_q = lines['p'], lines['q']
    if slip('the lines of p for both'):
        of_q = of_p
    if slip('the lines of q for both'):
        of_p = of_q
    if slip('the lines of p and q exchanged'):
        of_p, of_q = of_q, of_p
    tests = list(zip(qualities, masks))
    if slip('only the first mask'):
        tests = tests[:1]
    if slip('only the last mask'):
        tests = tests[-1:]
    clear = True
    for quality, mask in tests:
        if quality is None:
            clear = clear and (slip('a missing quality is clear') or slip('a missing quality is clear when the mask is 0') and mask == 0)
        elif slip('all bits of the mask are needed'):
            clear = clear and not (mask and bits(mask) <= bits(quality))
        else:
            clear = clear and not bits(quality) & bits(mask)
    if slip('one clear mask is enough') and tests:
        clear = any(quality is not None and not bits(quality) & bits(mask) for quality, mask in tests)
    if slip('no look at the quality'):
        clear = True
    p, q = value(p, of_p, limits), value(q, of_q, limits)
    if not clear:
        p, q = p if slip('only q goes when it is not clear') else None, q if slip('only p goes when it is not clear') else None
    if slip('a missing band takes the other with it') and (p is None or q is None):
        p = q = None
    if slip('p and q exchanged'):
        p, q = q, p
    return p, q, clear


def index(p, q, below, zero, a, b):
    if p is None or q is None:
        return (0, 1) if slip('a missing index is 0') else None
    if slip('0 is below 0') and below == 'none' and p[0] * q[0] == 0:
        return None
    if below == 'none' and not slip('no look below 0'):
        if p[0] < 0 and not slip('only q is looked at below 0') or q[0] < 0 and not slip('only p is looked at below 0'):
            return None
    top, bottom = p[0] * q[1] - q[0] * p[1], p[0] * q[1] + q[0] * p[1]
    if bottom == 0:
        return (0, 1) if (zero == 'zero') != slip('`zero` the other way') else None
    v = pair(top, bottom)
    if slip('numbers of 64 bits'):
        x, y = p[0] / p[1], q[0] / q[1]
        v = ((x - y) / (x + y)).as_integer_ratio() if x + y else v
    if slip('an index is rounded to millionths'):
        v = in_steps(v, 10**6)
    if slip('an index is rounded to the unit of the answer'):
        v = in_steps(v, a, b)
    return v


def in_windows(q):
    values = [(image[0], bands(image, q['sensors'])) for image in q['images']]
    for window in windows_of(q['windows']):
        found = [each for time, each in values if holds(window, time, q['zone'])]
        yield [each for each in found if each[2]] if slip('an image that is not clear is not counted') else found


def answer_of_means(question):
    below, zero, a, b = (question[name] for name in ('below', 'zero', 'a', 'b'))
    found = []
    for values in in_windows(question):
        if slip('an image with a band below 0 is left out') and below == 'none':
            values = [v for v in values if not any(x is not None and x[0] < 0 for x in v[:2])]
        ps, qs = [v[0] for v in values if v[0] is not None], [v[1] for v in values if v[1] is not None]
        counts = [len(values), len(ps), len(qs)]
        if slip('the counts exchanged'):
            counts = [len(values), len(qs), len(ps)]
        if not ps or not qs:
            found.append([None, 2 if values else 1, *counts])
            continue
        if slip('the mean of the indices'):
            each = [v for v in (index(p, q, below, zero, a, b) for p, q, _ in values) if v is not None]
            top, bottom = total(each)
            found.append([rounded((top, bottom * len(each)), a, b) if each else None, 0 if each else 2, *counts])
            continue
        (p, over_p), (q, over_q) = total(ps), total(qs)
        if slip('the means over all images'):
            over_p, over_q = over_p * len(values), over_q * len(values)
        elif slip('a mean over the number of the other band'):
            over_p, over_q = over_p * len(qs), over_q * len(ps)
        elif not slip('sums and no means'):
            over_p, over_q = over_p * len(ps), over_q * len(qs)
        P, Q = (p, over_p), (q, over_q)
        if slip('the means are rounded to whole numbers'):
            P, Q = in_steps(P, 1), in_steps(Q, 1)
        if slip('the means are rounded to millionths'):
            P, Q = in_steps(P, 10**6), in_steps(Q, 10**6)
        if slip('numbers of 64 bits'):
            P, Q = ((sum(v[0] / v[1] for v in each) / len(each)).as_integer_ratio() for each in (ps, qs))
        negative = P[0] < 0 and not slip('only Q is looked at below 0') or Q[0] < 0 and not slip('only P is looked at below 0')
        top, bottom = P[0] * Q[1] - Q[0] * P[1], P[0] * Q[1] + Q[0] * P[1]
        if slip('reason 4 before 3') and bottom == 0:
            negative = False
        if below == 'none' and negative and not slip('no look at the means below 0'):
            found.append([None, 3, *counts])
        elif bottom == 0:
            found.append([0 if (zero == 'zero') != slip('`zero` the other way') else None, 4, *counts])
        else:
            found.append([rounded(pair(top, bottom), a, b), 0, *counts])
    return {'windows': found}


def in_the_middle(values):
    """The two in the middle, found by counting for each how many are smaller and how many are equal."""
    if slip('equal numbers count once'):
        once = []
        for v in values:
            if not any(same(v, w) for w in once):
                once.append(v)
        values = once
    k = len(values)
    if slip('put in order by numbers of 64 bits'):
        values = sorted(values, key=lambda v: v[0] / v[1])
        return values[(k - 1) // 2], values[k // 2]
    if slip('the middle of the list as it came'):
        return values[(k - 1) // 2], values[k // 2]

    def with_the_number(i):
        for v in values:
            smaller = sum(less(w, v) for w in values)
            if smaller <= i < smaller + sum(same(w, v) for w in values):
                return v

    s, t = with_the_number((k - 1) // 2), with_the_number(k // 2)
    if slip('the lower of the two in the middle'):
        t = s
    if slip('the upper of the two in the middle'):
        s = t
    return s, t


@lru_cache(maxsize=100_000)
def tanh(v, digits):
    """tanh of a pair ≥ 0 with an error below 10^-(digits - 10), from the exponential of decimal."""
    with localcontext() as c:
        c.prec = digits
        if v[0] > 3 * digits * v[1]:
            return 1 - Decimal(10)**-(digits - 2)
        X = (-2 * Decimal(v[0]) / Decimal(v[1])).exp()
        return (1 - X) / (1 + X)


def of_kernel(s, t, a, b):
    """The answer, and the distance of v · a / b from the nearest whole number and a half."""
    if t[0] == 0:
        return 0, None
    if slip('numbers of 64 bits'):
        v = (math.tanh(s[0] / s[1]) + math.tanh(t[0] / t[1])) / 2
        return math.floor(v * a / b + 0.5), None
    if slip('tanh of the mean of the two'):
        s = t = mean_of_two(s, t)
    if slip('each tanh is rounded to the unit of the answer'):
        parts = [math.floor(tanh(v, 60) * a / b + Decimal('0.5')) for v in (s, t)]
        return (sum(parts) + 1) // 2, None
    if all(v[0] == 0 or v[0] > 1000 * v[1] for v in (s, t)):    # each tanh is 0, or less than 1 by less than 10^-800
        ones = (s[0] > 0) + 1
        if (ones * a + b) % (2 * b) == 0:                       # a half with 1 for the tanh, so just below it
            return (ones * a + b) // (2 * b) - 1, Decimal(0)
    digits = 60
    while True:
        with localcontext() as c:
            c.prec = digits
            x = (tanh(s, digits) + tanh(t, digits)) * a / (2 * b) + Decimal('0.5')
            distance = abs(x - x.to_integral_value())
            if distance > Decimal(10)**-(digits - 25):
                return math.floor(x - Decimal('0.5') if slip('cut off and not rounded') else x), distance
        digits *= 2


def answer_of_figures(question, distances=None):
    what, below, zero, a, b = (question[name] for name in ('what', 'below', 'zero', 'a', 'b'))
    if slip('mean and median exchanged'):
        what = {'mean': 'median', 'median': 'mean'}.get(what, what)
    found = []
    for values in in_windows(question):
        there = [v for v in (index(p, q, below, zero, a, b) for p, q, _ in values) if v is not None]
        n, k = len(values), len(there)
        if not there:
            found.append([None, 2 if n else 1, n, 0])
            continue
        if what == 'mean':
            top, bottom = total(there)
            figure = rounded((top, bottom * (n if slip('the mean over all images') else k)), a, b)
        elif what == 'median':
            figure = rounded(mean_of_two(*in_the_middle(there)), a, b)
        else:
            squares = [(abs(v), w) if slip('tanh of the index and not of its square') else (v * v, w * w) for v, w in there]
            s, t = in_the_middle(squares)
            if slip('the middle of the indices, then the square'):
                s, t = ((v * v, w * w) for v, w in in_the_middle(there))
            if slip('the median of the indices, then the kernel'):
                v, w = mean_of_two(*in_the_middle(there))
                s = t = v * v, w * w
            if slip('the mean of the squares'):
                top, bottom = total(squares)
                s = t = top, bottom * k
            if slip('a square is rounded to millionths'):
                s, t = in_steps(s, 10**6), in_steps(t, 10**6)
            figure, distance = of_kernel(s, t, a, b)
            if distances is not None and distance is not None:
                distances.append(distance)
        found.append([figure, 0, n, k])
    return {'windows': found}


def by_class(amounts, classes):
    """For each class the number of its pixels and the sum of their amounts. None is a class too."""
    table = {}
    for amount, c in zip(amounts, classes):
        m, S = table.get(c, (0, 0))
        table[c] = m + 1, S + amount
    return table


def of_group(table, group):
    those = set(table) if group == 'all' else set(group) | ({None} if slip('a pixel without a class is in each group') else set())
    found = [table[c] for c in those if c in table]
    return sum(m for m, _ in found), sum(S for _, S in found)


def answer_of_class_maps(question):
    q = question
    n, groups, maps, A, length = len(q['weights']), q['groups'], dict(q['maps']), q['A'], q['length']
    W = sum(q['weights'])
    of_maps = []
    for _, classes in q['maps']:
        table = by_class(q['weights'], classes)
        entries = []
        for group in groups:
            m, S = of_group(table, group)
            entries.append([m, S, rounded((10**6 * S, W), 1, 1) if n else None, rounded((S, 1), q['a2'], q['b2'])])
        of_maps.append([table.get(None, (0, 0))[1], entries])
    of_images = []
    for day, values in q['images']:
        j = max(0, -((A - day) // length) - 1)
        if slip('the last day of a window belongs to the next'):
            j = (day - A) // length
        if slip('the first day before the first window'):
            j = -((A - day) // length) - 1
        year = year_of(max(0, A + length * j))
        if slip('the year of the date itself'):
            year = year_of(day)
        if slip('the year of the end of the window'):
            year = year_of(min(LAST_DAY, A + length * (j + 1)))
        if slip('the year of A for all'):
            year = year_of(A)
        if slip('one year for each window'):
            year = year_of(A) + j
        given = year
        if slip('the map of the year before'):
            given = year - 1
        if slip('the map of the year after'):
            given = year + 1
        if slip('the map by its place in the list'):
            given = q['maps'][j][0] if j < len(q['maps']) else None
        if given not in maps:
            return {'refused': 'Map'}
        classes = maps[given]
        table = by_class(q['weights'], classes)
        known = []
        for weight, c, v in zip(q['weights'], classes, values):
            if v is None:
                inside, v = slip('a missing value is 0'), 0
            elif slip('a value at `lo` or `hi` is missing'):
                inside = q['lo'] < v < q['hi']
            else:
                inside = q['lo'] <= v <= q['hi'] or slip('no look at `lo` and `hi`')
            if inside:
                known.append((weight, c, v))
        there = [c for _, c, _ in known]
        entries = []
        for group in groups:
            m, S = of_group(table, group)
            k, K = of_group(by_class([w for w, _, _ in known], there), group)
            _, Q = of_group(by_class([w * v for w, _, v in known], there), group)
            under = K
            if slip('every pixel weighs the same'):
                _, Q = of_group(by_class([v for _, _, v in known], there), group)
                under = k
            if slip('the mean over the whole group'):
                under = S
            enough = 10**6 * k >= q['least'] * m if slip('`least` for the number of pixels') else 10**6 * K >= q['least'] * S
            if slip('exactly `least` is too little') and 10**6 * K == q['least'] * S:
                enough = False
            if slip('no look at `least`'):
                enough = True
            reason = 1 if not n else 2 if not m else 3 if not k else 0 if enough else 4
            entries.append([None if reason else rounded((Q, under), q['a'], q['b']), reason, k, K, rounded((10**6 * K, S), 1, 1) if m else None])
        of_images.append([year, entries])
    return {'n': n, 'W': W, 'maps': of_maps, 'images': of_images}


def between(cells, right, up, short):
    """The value of one image at the pixel."""
    if slip('`right` and `up` exchanged'):
        right, up = up, right
    if slip('right and left exchanged'):
        right = E9 - right
    if slip('up and down exchanged'):
        up = E9 - up
    if slip('a missing cell is 0'):
        cells = [v or 0 for v in cells]
    if slip('the nearest cell'):
        v = cells[(2 * right > E9) + 2 * (2 * up > E9)]
        return None if v is None else (v, 1)
    if slip('the mean of the cells'):
        right = up = E9 // 2
    if slip('`short` the other way'):
        short = {'none': 'leave', 'leave': 'none'}[short]
    if None not in cells:
        low = cells[0] * E9 + (cells[1] - cells[0]) * right
        high = cells[2] * E9 + (cells[3] - cells[2]) * right
        return low * E9 + (high - low) * up, E9 * E9
    top = under = 0
    for i, v in enumerate(cells):
        weight = abs((i % 2 == 0) * E9 - right) * abs((i // 2 == 0) * E9 - up)
        if v is not None:
            top, under = top + weight * v, under + weight
        elif short == 'none' and (weight or slip('a missing cell with the weight 0 counts')):
            return None
    if not under:
        return None
    return top, E9 * E9 if slip('the weight of a missing cell stays in the sum') else under


def month(question, window, images, a, b):
    """Section 5 of rule 1 for one window, and images with one value."""
    by, least, what = question['by'], question['least'], question['what']
    start, end = window
    if slip('a window with the day of its end'):
        end += 1
    counted_by = {'start': 'days', 'days': 'start'}[by] if slip('`start` and `days` exchanged') else by
    belong = []
    for d, s, v in images:
        c = sum(start <= day < end for day in range(d, d + s)) if counted_by == 'days' else s if start <= d < end else 0
        if c:
            belong.append((v, s, c))
    known = [each for each in belong if each[0] is not None]
    if not known:
        return [None, 2 if belong else 1, 0, 0]
    C = sum(c for _, _, c in known)
    n = len(belong) if slip('images without a value are counted') else len(known)
    if C < least + slip('exactly `least` is too little') and (by == 'days' or slip('`least` with `start` too')) and not slip('no look at `least`'):
        return [None, 3, n, C]
    top, bottom = total([v if slip('all days of an image count') else (v[0] * c, v[1] * s) for v, s, c in known])
    if (what == 'mean') != slip('`mean` and `total` exchanged'):
        over_days = by == 'days' and not slip('the mean over 8 days for each image') or slip('the mean over the days with `start`')
        bottom *= C if over_days else 8 * n
    return [rounded((top, bottom), a, b), 0, n, C]


def answer_of_cells(question):
    q = question
    lo, hi, a, b = (q[name] for name in ('lo', 'hi', 'a', 'b'))
    late = slip('`valid` after the line')

    def valid(v):
        if v is None or late or slip('no `valid`'):
            return v
        return v if (lo < v < hi if slip('a number at `lo` or `hi` is missing') else lo <= v <= hi) else None

    images = [(d, s, [valid(v) for v in cells]) for d, s, cells in q['images']]
    windows = windows_of(q['windows'])
    if slip('the mean first and then the line'):
        found = []
        for window in windows:
            each = [month(q, window, [(d, s, None if cells[i] is None else (cells[i], 1)) for d, s, cells in images], 10**12, 1) for i in range(4)]
            v = between([entry[0] for entry in each], *q['place'], q['short'])
            best = max(each, key=lambda entry: entry[2])
            found.append([None, *best[1:]] if v is None else [rounded((v[0], v[1] * 10**12), a, b), 0, *best[2:]])
        return {'windows': found}
    values = []
    for d, s, cells in images:
        v = between(cells, *q['place'], q['short'])
        if v is not None and late and not lo * v[1] <= v[0] <= hi * v[1]:
            v = None
        if v is not None and slip('the value at the pixel is rounded'):
            v = in_steps(v, 1)
        if v is not None and slip('the value at the pixel is rounded to thousandths'):
            v = in_steps(v, 1000)
        values.append((d, s, v))
    return {'windows': [month(q, window, values, a, b) for window in windows]}


# ================================================ the slips that each kind of question has to find

ROUNDING = ['a half goes down', 'a half goes away from 0', 'cut off and not rounded']
WINDOWS = ['`whole` for `cut`', '`cut` for `fit`']
TIMES = ['no zone', 'the zone the other way', 'a window without its first moment', 'a window with the first moment of its end']
IMAGE = ['a missing band is 0', 'a decimal without its e', 'the lines in the other order', 'no line', '`forth` for `back`', '`back` for `forth`', 'millionths after each line', 'no limits', 'a limit without its `under`',
         'the limits before the lines', 'the limits before the last line', 'a value at a limit is outside', 'a value outside is put at the limit', 'a band is rounded to a whole number', 'a band is rounded to millionths',
         'the masks of the next sensor', 'the limits of the next sensor', 'the lines of the next sensor', 'the lines of the first sensor', 'the lines of p for both', 'the lines of q for both', 'the lines of p and q exchanged',
         'only the first mask', 'only the last mask', 'a missing quality is clear', 'a missing quality is clear when the mask is 0', 'all bits of the mask are needed', 'one clear mask is enough', 'no look at the quality',
         '`zero` the other way', 'an image that is not clear is not counted', 'numbers of 64 bits']
INDEX = ['a missing index is 0', '0 is below 0', 'no look below 0', 'only q is looked at below 0', 'only p is looked at below 0', 'an index is rounded to millionths', 'an index is rounded to the unit of the answer', 'the middle of the list as it came',
         'the lower of the two in the middle', 'the upper of the two in the middle', 'equal numbers count once']
SLIPS = {
    'class maps': ROUNDING + ['a pixel without a class is in each group', 'the last day of a window belongs to the next', 'the first day before the first window', 'the year of the date itself', 'the year of the end of the window', 'the year of A for all',
                              'one year for each window', 'the map of the year before', 'the map of the year after', 'the map by its place in the list', 'a value at `lo` or `hi` is missing', 'no look at `lo` and `hi`', 'a missing value is 0',
                              'every pixel weighs the same', '`least` for the number of pixels', 'exactly `least` is too little', 'no look at `least`', 'the mean over the whole group'],
    'means': ROUNDING + WINDOWS + TIMES + IMAGE + ['p and q exchanged', 'only q goes when it is not clear', 'only p goes when it is not clear', 'a missing band takes the other with it', 'an image with a band below 0 is left out', 'the counts exchanged',
                                                   'the mean of the indices', 'sums and no means', 'the means over all images', 'a mean over the number of the other band', 'the means are rounded to whole numbers', 'the means are rounded to millionths',
                                                   'only Q is looked at below 0', 'only P is looked at below 0', 'reason 4 before 3', 'no look at the means below 0'],
    'figures': ROUNDING + WINDOWS + TIMES + IMAGE + INDEX + ['p and q exchanged', 'the mean over all images', 'mean and median exchanged', 'put in order by numbers of 64 bits'],
    'kernel': ['cut off and not rounded'] + WINDOWS + TIMES + IMAGE + INDEX + ['tanh of the index and not of its square', 'the middle of the indices, then the square', 'the median of the indices, then the kernel', 'the mean of the squares',
                                                                               'a square is rounded to millionths', 'tanh of the mean of the two', 'each tanh is rounded to the unit of the answer'],
    'cells': ROUNDING + WINDOWS + ['`right` and `up` exchanged', 'right and left exchanged', 'up and down exchanged', 'a missing cell is 0', 'the nearest cell', 'the mean of the cells', '`short` the other way', 'a missing cell with the weight 0 counts',
                                   'the weight of a missing cell stays in the sum', 'a window with the day of its end', '`start` and `days` exchanged', 'images without a value are counted', 'exactly `least` is too little', '`least` with `start` too',
                                   'no look at `least`', 'all days of an image count', '`mean` and `total` exchanged', 'the mean over the days with `start`', 'the mean over 8 days for each image', 'a number at `lo` or `hi` is missing',
                                   '`valid` after the line', 'no `valid`', 'the mean first and then the line', 'the value at the pixel is rounded', 'the value at the pixel is rounded to thousandths'],
}
KINDS = list(SLIPS)
SECOND_WAY = {'means': answer_of_means, 'figures': answer_of_figures, 'kernel': answer_of_figures, 'class maps': answer_of_class_maps, 'cells': answer_of_cells}


# ================================================ questions with an answer

REFLECT = ['forth', 275, -2_000_000, 10_000_000]
UNIT4 = ['forth', 1, 0, 10_000]
OLI = [114_061, -1_630, 100_000], [101_991, -210, 100_000]
MSI = [100_450, -760, 100_000], [105_681, -240, 100_000]


def some_windows(r):
    way = r.choice(['one', 'one', 'months', 'year', 'steps', 'steps', 'steps', 'steps'])
    if way == 'one':
        start = r.randrange(0, 80_000)
        return {'way': way, 'from': start, 'to': start + r.choice([0, 1, 1, 2, 31, 31])}
    if way == 'months':
        return {'way': way, 'y': r.choice([1970, 1999, 2016, 2019, 2100, r.randrange(1970, 2190)]), 'm': r.choice([1, 2, 6, 12, 11]), 'n': r.randint(1, 4)}
    if way == 'year':
        return {'way': way, 'y': r.randrange(1970, 2199)}
    S = r.choice([1, 5, 14, 16, 16])
    A = r.randrange(0, 80_000)
    return {'way': way, 'A': A, 'B': A + S * r.randint(0, 3) + r.choice([0, 0, r.randrange(S)]), 'S': S, 'L': r.choice([S, S, 16, 1]), 'end': r.choice(['cut', 'whole', 'fit'])}


def some_time(r, windows, zone):
    start, end = r.choice(windows)
    if r.random() < 0.62 and end > start:
        time = r.randrange(start * DAY, end * DAY)
    else:
        time = r.choice([start * DAY, end * DAY, end * DAY, end * DAY - 1, start * DAY - 1])
    return min(max(0, time - r.choice([zone, zone, zone, 0]) * MINUTE), LAST_TIME)


def some_line(r):
    if r.random() < 0.15:
        return [r.choice(['forth', 'back']), *r.choice(OLI + MSI)]
    return [r.choice(['forth', 'back']), r.choice([1, 1, 2, 3, 7]), r.choice([0, 0, 1, -1, 2, -3]), r.choice([1, 1, 2, 3])]


def some_sensor(r, full=False):
    lines = [[some_line(r) for _ in range(r.choice([0, 1, 1, 2, 3]))] for _ in range(2)]
    if r.random() < 0.3:
        lines[1] = list(lines[0])
    masks = [r.choice([1, 2, 3, 6, 16, 24, 0, 3072, 65_535]) for _ in range(r.choice([0, 1, 2, 2, 3, 4]))]
    lo = r.randint(-2, 2)
    limits = r.choice([None, None, [lo, lo + r.randint(1, 12), r.choice([1, 2, 3])]])
    if full:
        masks, lines, limits = masks or [16], [each or [some_line(r)] for each in lines], limits or [0, 5, 1]
    return {'masks': masks, 'p': lines[0], 'q': lines[1], 'limits': limits}


def some_quality(r, mask):
    how = r.random()
    if how < 0.12:
        return None
    if how < 0.75:
        return 65_535 - mask if r.random() < 0.3 else 0
    return r.choice([1, 2, 3, 4, 8, 16, 24, 64, 1024, 2048, 65_535])


def some_number(r):
    how = r.random()
    if how < 0.08:
        return r.choice([None, None, [None, r.choice([0, 24, 149])]])
    if how < 0.72:
        return r.choice([-1, 0, 0, 1, 2, 3, 4, 5, 6, 7, 9, 12])
    if how < 0.95:
        return [r.randint(-1, 40), r.randint(1, 3)]
    return [r.randint(1, 2**24), r.choice([22, 24, 149])]


def from_the_code(r, q):
    """The arguments of one of the entries, with numbers as the images have them."""
    entry = r.choice(['227', '35', '80', '175'])
    forth_oli, back_oli, back_msi = ([[[way, *line]] for line in lines] for way, lines in (('forth', OLI), ('back', OLI), ('back', MSI)))
    if entry == '227':
        first = r.choice([[], [UNIT4]])
        q['sensors'] = [{'masks': [16], 'p': [], 'q': [], 'limits': None}, {'masks': [16], 'p': back_oli[0], 'q': back_oli[1], 'limits': None}, {'masks': [3072], 'p': first + back_msi[0], 'q': first + back_msi[1], 'limits': None}]
    elif entry == '35':
        q['sensors'] = [{'masks': [63, 2072], 'p': [REFLECT], 'q': [REFLECT], 'limits': [0, 1, 1]}]
    elif entry == '80':
        q['sensors'] = [{'masks': [31, 65_535], 'p': [], 'q': [], 'limits': None}]
    else:
        q['sensors'] = [{'masks': [24], 'p': [REFLECT], 'q': [REFLECT], 'limits': None}, {'masks': [24], 'p': [REFLECT] + forth_oli[0], 'q': [REFLECT] + forth_oli[1], 'limits': None}]
    q['below'], q['zero'] = 'none', 'none' if entry == '35' else 'zero'
    q['a'], q['b'] = r.choice([10**6, 10**4, 10**9]), 1
    for image in q['images']:
        image[1] = r.randint(1, len(q['sensors']))
        image[2] = [r.choice([0, 64, 64, 64, 16, 8, 1024, None]) for _ in q['sensors'][image[1] - 1]['masks']]
        for i, (low, high) in ((3, (9_000, 30_000)), (4, (7_000, 12_000))):
            if entry == '227' and image[1] != 3 or entry == '80':
                image[i] = r.choice([None] + [[r.randrange(2**23, 2**24), r.choice([25, 26, 27])]] * 9)
            else:
                image[i] = r.choice([None, 0] + [r.randint(low, high)] * 12)


def some_images(r, kind, full=False):
    q = {'question': 'means' if kind == 'means' else 'figures', 'windows': some_windows(r), 'zone': r.choice([0, 0, 0, 330, 330, -720, 840]), 'sensors': [some_sensor(r, full) for _ in range(r.choice([1, 2, 2, 3]))], 'images': [],
         'below': r.choice(['none', 'none', 'use']), 'zero': r.choice(['none', 'zero']), 'a': r.choice([1, 10, 1000, 10**6, 10**9]), 'b': r.choice([1, 1, 3, 7])}
    if kind != 'means':
        q['what'] = 'kernel' if kind == 'kernel' else r.choice(['median', 'median', 'mean'])
    windows = windows_of(q['windows']) or [(5, 6)]
    for _ in range(max(r.choice([0, 1, 2, 3, 4, 5, 6, 8, 10]), full)):
        which = r.randint(1, len(q['sensors']))
        q['images'].append([some_time(r, windows, q['zone']), which, [some_quality(r, mask) for mask in q['sensors'][which - 1]['masks']], some_number(r), some_number(r)])
    return q


def plain(q, r, numbers):
    """One sensor with nothing to do, and one image for each (p, q), all in one window."""
    start = r.randrange(0, 80_000)
    q['windows'], q['zone'] = {'way': 'one', 'from': start, 'to': start + 31}, 0
    q['sensors'] = [{'masks': [], 'p': [], 'q': [], 'limits': None}]
    q['images'] = [[r.randrange(start * DAY, (start + 31) * DAY), 1, [], x, y] for x, y in numbers]


def with_index(top, bottom):
    """p and q with (p - q) / (p + q) = top / bottom."""
    return [top + bottom, 1], [bottom - top, 1]


def at_the_edge(r, q):
    """Numbers so close to a half of the answer, and to each other, that only the exact ones decide."""
    a = r.choice([1, 1, 2, 5, 10, 1000])
    M = 10**15 // (2 * a) - r.randrange(10**6)
    h = r.randrange(0, a)
    if q['question'] == 'means':        # the sums of p and of q are cut into parts by chance
        k = r.randint(3, 6)
        M = k * 7 * 10**15 // (2 * a) - r.randrange(10**6)
        S, D = 2 * a * M, (2 * h + 1) * M - 1
        D -= D % 2
        parts = []
        for whole in ((S + D) // 2, (S - D) // 2):
            moves = [r.randrange(10**14) for _ in range(k)]
            parts.append([whole // k + moves[i] - moves[i - 1] + (whole % k if i == 0 else 0) for i in range(k)])
        numbers = list(zip(*parts))
    elif r.random() < 0.4:              # one above a half and one below, by nearly the same
        numbers = [with_index((2 * h + 1) * m + step, 2 * a * m) for m, step in ((M, 1), (M + r.choice([-1, 1]) * r.randrange(1, 10**6), -1))]
    else:
        numbers = [with_index((2 * h + 1) * M + r.randint(-3, 2), 2 * a * M) for _ in range(r.choice([1, 2, 3, 3, 4, 4, 5]))]
    plain(q, r, numbers)
    q['a'], q['b'] = a, 1


def closer(r, q):
    """An odd number of indices, each a half of the answer and about 10^-24 more or less, by the lines of their sensors."""
    a = r.choice([1, 2, 5, 10, 1000])
    h = r.randrange(0, a)
    k = r.choice([3, 5, 5])
    numbers = []
    for _ in range(k):
        M = 10**15 // (2 * a) - r.randrange(10**6)
        numbers.append(((2 * a + 2 * h + 1) * M, (2 * a - 2 * h - 1) * M))
    plain(q, r, numbers)
    q['sensors'] = [{'masks': [], 'p': [['forth', E9, c, E9]], 'q': [], 'limits': None} for c in (1, -1, 2, -2)]
    for image in q['images']:
        image[1] = r.randint(1, 4)
    q.update(a=a, b=1, what='median')


def atanh(y):
    return ((1 + y) / (1 - y)).ln() / 2


def edge_of_kernel(r, q):
    """A kernel, or the mean of two, whose answer lies very close to a half."""
    size = 2 * 10**15
    with localcontext() as c:
        c.prec = 80
        a = r.choice([10, 1000, 10**6, 10**9])
        y = Decimal(2 * r.randrange(a // 20 + 1, a * 6 // 10) - 1) / (2 * a)
        numbers = []
        bottom = r.randrange(size, 2 * size)
        if r.random() < 0.5:
            top = int(bottom * atanh(y).sqrt()) + r.choice([0, 1])
        else:
            under = r.randrange(1000, 2000)
            over = int(under * atanh(y).sqrt() * r.randrange(80, 99) / 100)
            X = (-2 * (Decimal(over) / under)**2).exp()
            numbers.append(with_index(over * r.choice([1, -1]), under))
            top = int(bottom * atanh(2 * y - (1 - X) / (1 + X)).sqrt()) + r.choice([0, 1])
        numbers.append(with_index(top * r.choice([1, -1]), bottom))
        for _ in range(r.choice([0, 0, 1, 2])):
            numbers += [with_index(0, 1), with_index(r.choice([-1, 1]) * 999, 1000)]
    r.shuffle(numbers)
    plain(q, r, numbers)
    q['a'], q['b'], q['below'] = a, 1, 'use'


def exact_half(r, q):
    """Small numbers whose figure is often a whole number and a half."""
    plain(q, r, [r.choice([(3, 1), (1, 1), (1, 3), (1, 0), (0, 1), (5, 3), (3, 5)]) for _ in range(r.choice([1, 1, 2, 2, 3, 4]))])
    if r.random() < 0.75:               # below 0
        for image in q['images']:
            image[3:] = sorted(image[3:])
    q['a'], q['b'] = r.choice([(1, 1), (1, 1), (2, 1), (1, 2), (10, 4), (3, 1), (10, 1)])


def limits_and_lines(r, q):
    """Two lines, and limits that hold after some of them only."""
    for sensor in q['sensors']:
        sensor['masks'] = []
        sensor['p'], sensor['q'] = ([[r.choice(['forth', 'back']), r.choice([1, 2, 3]), r.choice([0, 1, 2]), r.choice([1, 2, 3])] for _ in range(2)] for _ in range(2))
        sensor['limits'] = [0, r.choice([2, 4, 6]), 1]
    for image in q['images']:
        image[2:] = [], r.randint(1, 12), r.randint(1, 12)


def one_change(r, q, kind):
    """Each time another thing that is rare by chance."""
    turn = r.randrange(7)
    if turn == 0:                       # a mask of 0 with a missing quality
        q['sensors'][0].update(masks=[0], limits=None)
        for image in q['images']:
            if image[1] == 1:
                image[2:] = [r.choice([None, 5])], r.randint(1, 9), r.randint(1, 9)
    elif turn in (1, 2):                # values at the limits
        for sensor in q['sensors']:
            sensor.update(p=[], q=[], limits=[1, r.choice([5, 9]), r.choice([1, 2])])
        for image in q['images']:
            lo, hi, under = q['sensors'][image[1] - 1]['limits']
            image[3], image[4] = ([r.choice([lo, hi, 3]), under - 1] for _ in range(2))
    elif turn in (3, 4) and not (kind == 'means' and turn == 4):    # sums that are 0
        for image in q['images']:
            image[3], image[4] = r.choice([(0, 0), (0, 0), (2, -2), (3, 1), (-1, 1)] if turn == 3 else [(3, -1), (-1, 3), (2, 1), (5, 1)])
        if turn == 4:                   # and one band below 0
            q['below'] = 'none'
        for sensor in q['sensors']:
            sensor.update(p=[], q=[], limits=None)
    elif turn in (4, 5) and kind == 'means':                        # means that are 0 or below
        plain(q, r, r.choice([[(2, 1), (-4, 1)], [(-1, 1)], [(1, -1)], [(1, -2), (1, 0)], [(0, 0)], [(4, -1), (4, -2)], [(-1, 5), (2, 5)]]))
    else:                               # thirds, at a fine scale
        for sensor in q['sensors']:
            sensor.update(p=[['back', r.choice([3, 7]), r.choice([0, 1]), 1], ['forth', 2, 1, r.choice([1, 3])]], q=[['forth', 1, 1, r.choice([3, 7])], ['back', 3, -1, 2]], limits=None)
        q['a'], q['b'] = 10**9, 1


def some_class_maps(r, full=False):
    n = r.randint(1, 6) if full or r.random() > 0.04 else 0
    start = r.randrange(1971, 2190)
    A = r.choice([day_of(start, 7), day_of(start, 7), day_of(start, 1), day_of(start, 12) + 30, day_of(start, 1) + r.randrange(365)])
    length = r.choice([364, 364, 365, 366, 1, 30, 184, r.randint(1, 366)])
    days = []
    for _ in range(max(full, r.randint(0, 5))):
        day = A + length * r.randint(0, 3) + r.choice([0, 0, 1, length, length // 2, r.randint(0, length)])
        days.append(max(A, day_of(year_of(day) + 1, 1) + r.choice([-1, 0])) if r.random() < 0.3 else day)
    needed = {year_of(A + length * max(0, -((A - day) // length) - 1)) for day in days}
    years = sorted(needed | {year + i for year in needed for i in (-1, 1) if r.random() < 0.6}) or [start]
    r.shuffle(years)
    lo = r.choice([0, 0, -5, 3])
    hi = lo + r.randint(3, 20)
    return {'question': 'class maps', 'weights': [r.choice([1, 1, 2, 3, 5, 900]) for _ in range(n)], 'groups': r.choice([[[8, 9, 10, 11]], ['all', [8]], [[8], [6, 6, 0], 'all'], [[10, 11], [8, 10]], [[7]]]),
            'maps': [[year, [r.choice([0, 6, 8, 8, 10, 11, 255, None]) for _ in range(n)]] for year in years], 'A': A, 'length': length,
            'images': [[day, [r.choice([None, lo, hi, hi + 1, lo - 1] + [r.randint(lo, hi) for _ in range(3)]) for _ in range(n)]] for day in days],
            'lo': lo, 'hi': hi, 'least': r.choice([0, 0, 500_000, 500_000, 750_000, 1_000_000, 333_333]), 'a': r.choice([1, 1, 2, 5, 1000]), 'b': r.choice([1, 2, 4, 10]), 'a2': r.choice([1, 1, 7]), 'b2': r.choice([1, 2, 1000])}


def some_cells(r, full=False):
    windows = some_windows(r)
    found = windows_of(windows) or [(5, 40)]
    if r.random() < 0.6:
        start = r.randrange(16, 80_000)
        found = [(start, start + r.choice([8, 16, 31]))]
        windows = {'way': 'one', 'from': start, 'to': found[0][1]}
    images = []
    day = max(0, found[0][0] - r.choice([0, 0, 4, 8, 3]))
    lo, hi = r.choice([(0, 32_700), (0, 30), (5, 30), (-10, 10)])
    for _ in range(max(full, r.randint(0, 5))):
        s = r.choice([8, 8, 8, 5, 6, 1])
        cells = [r.choice([None, lo, hi, hi + 1, lo - 1] + [r.randint(lo, min(hi, 40)) for _ in range(9)]) for _ in range(4)]
        if r.random() < 0.3:
            cells[r.randrange(4)] = r.choice([None, hi + 5])
        images.append([day, s, cells])
        day += s + r.choice([0, 0, 0, 2, 8])
        if r.random() < 0.15:
            day = max(day, found[-1][1] - r.choice([0, 1, 3]))

    def share():
        return r.choice([0, E9, E9 // 2, E9 // 4, 3 * E9 // 4, E9 // 5, r.randint(0, E9)])

    q = {'question': 'cells', 'windows': windows, 'place': [share(), share()], 'images': images, 'lo': lo, 'hi': hi, 'short': r.choice(['none', 'leave', 'leave']), 'by': r.choice(['start', 'days', 'days']),
         'what': r.choice(['mean', 'total']), 'least': r.choice([1, 1, 4, 5, 8, 8, 13, 16, 31]), 'a': r.choice([1, 1, 2, 8, 100, 10**6]), 'b': r.choice([1, 1, 2, 3])}
    if r.random() < 0.2 and not full:      # numbers whose figure is often a half
        q.update(place=[r.choice([0, E9 // 2, E9]), r.choice([0, E9 // 2])], images=[[found[0][0], 8, [r.randint(-3, 3) for _ in range(4)]]], lo=-10, hi=10, by='start', what='total', a=1, b=r.choice([1, 2]))
    return q


def ends_of_images(r, q):
    """Numbers at the ends of their ranges, which are taken."""
    E12, E16 = 10**12, 10**16
    q['windows'] = r.choice([{'way': 'one', 'from': 0, 'to': LAST_DAY}, {'way': 'one', 'from': LAST_DAY, 'to': LAST_DAY}, {'way': 'months', 'y': 2199, 'm': 11, 'n': 1}, {'way': 'months', 'y': 1970, 'm': 1, 'n': 1000}, {'way': 'year', 'y': r.choice([1970, 2198])},
                             {'way': 'steps', 'A': 0, 'B': 999, 'S': 1, 'L': 366, 'end': 'whole'}, {'way': 'steps', 'A': LAST_DAY - 366, 'B': LAST_DAY, 'S': 366, 'L': 366, 'end': 'cut'}, {'way': 'steps', 'A': LAST_DAY - 1, 'B': LAST_DAY - 1, 'S': 1, 'L': 1, 'end': 'whole'}])
    q['zone'] = r.choice([-720, 840])
    q['sensors'] = [{'masks': [0, 65_535, 1, 2], 'p': [[r.choice(['forth', 'back']), r.choice([1, E9]), r.choice([-E12, E12]), r.choice([1, E9])] for _ in range(3)], 'q': [['forth', 1, 0, 1]] * r.choice([0, 3]), 'limits': r.choice([None, [-E12, E12, r.choice([1, E9])], [3, 3, 1]])} for _ in range(8)]
    q['images'] = [[r.choice([0, LAST_TIME, (LAST_DAY - 1) * DAY, 5 * DAY]), r.choice([1, 8]), [r.choice([65_535, 0]), 0, 0, 0], r.choice([E16, -E16, [E16, 149], [-E16, 0], [None, 149], 3]), r.choice([E16, -E16, [E16, 149], 3])] for _ in range(4)]
    q['a'], q['b'], q['below'] = r.choice([1, E9]), r.choice([1, E9]), r.choice(['use', 'none'])


def ends_of_cells(r, q):
    q['windows'] = r.choice([{'way': 'one', 'from': 0, 'to': 366}, {'way': 'one', 'from': LAST_DAY - 5, 'to': LAST_DAY}])
    q['images'] = [[0, 8, [10**6] * 4], [8, 1, [-10**6] * 4], [LAST_DAY - 8, 8, [r.choice([10**6, 7, None]) for _ in range(4)]], [LAST_DAY, 8, [7] * 4]]
    q['lo'], q['hi'] = r.choice([(-E9, E9), (7, 7), (-E9, -E9)])
    q.update(place=[r.choice([0, E9]), r.choice([0, E9])], least=r.choice([1, 366]), a=r.choice([1, E9]), b=r.choice([1, E9]))


def ends_of_class_maps(r, q):
    E12, E13 = 10**12, 10**13
    q.update(weights=[1, E12, E12], groups=r.choice([['all'] * 300, [list(range(256)), [0], [255]]]), least=r.choice([0, 10**6]), a=r.choice([1, E9]), b=r.choice([1, E12]), a2=r.choice([1, E9]), b2=r.choice([1, E12]), length=r.choice([1, 366]))
    q['A'] = r.choice([0, LAST_DAY])
    q['lo'], q['hi'] = r.choice([(-E13, E13), (E13, E13), (-E13, -E13)])
    q['maps'] = [[2199, [0, 255, None]], [1970, [255, 255, 0]]]
    q['images'] = [[q['A'], [r.choice([E13, -E13, None]) for _ in range(3)]] for _ in range(2)]


# ================================================ questions that are refused
# A fault is (name, what it is, how it is put into a question). One of the windows has `way`: two of them can only
# stand in one question when the way is the same.

ONE = {'way': 'one', 'from': 100, 'to': 131}
MONTHS = {'way': 'months', 'y': 2016, 'm': 6, 'n': 2}
YEAR = {'way': 'year', 'y': 2016}
STEPS = {'way': 'steps', 'A': 100, 'B': 131, 'S': 16, 'L': 16, 'end': 'cut'}


def put(name, v):
    def act(q, r):
        q[name] = v
    return act


def in_windows_of(way, **change):
    def act(q, r):
        if not q.get('windows are faulty'):
            q['windows'], q['windows are faulty'] = dict(way), True
        steps = q['windows'].get('B', 0) - q['windows'].get('A', 0)
        q['windows'].update({name: v(steps) if callable(v) else v for name, v in change.items()})
    act.way = way['way']
    return act


def in_sensor(change):
    def act(q, r):
        change(r.choice(q['sensors']))
    return act


def in_line(band, place, v):
    return in_sensor(lambda sensor: sensor[band][-1].__setitem__(place, v))


def in_limits(place, v):
    return in_sensor(lambda sensor: sensor['limits'].__setitem__(place, v))


def in_one_of(name, place, v):
    """In one image or map: the member `place`, or with None any member of its last list."""
    def act(q, r):
        one = r.choice(q[name])
        if place is None:
            one[-1][r.randrange(len(one[-1]))] = v
        else:
            one[place] = v
    return act


def in_quality(v):
    def act(q, r):
        qualities = r.choice(q['images'])[2]
        qualities[r.randrange(len(qualities))] = v
    return act


def five_masks(q, r):
    which = r.randrange(len(q['sensors']))
    more = 5 - len(q['sensors'][which]['masks'])
    q['sensors'][which]['masks'] += [1] * more
    for image in q['images']:
        if image[1] == which + 1:
            image[2] += [0] * more


def four_lines(band):
    return in_sensor(lambda sensor: sensor[band].extend(['forth', 1, 0, 1] for _ in range(4 - len(sensor[band]))))


def repeated(name, count):
    def act(q, r):
        q[name] = [q[name][i % len(q[name])] for i in range(count)]
    return act


OF_WINDOW = [('Window', what, in_windows_of(way, **change)) for what, way, change in (
    ('`from` -1', ONE, {'from': -1}), ('`to` after the last day', ONE, {'to': LAST_DAY + 1}), ('`from` after the last day', ONE, {'from': LAST_DAY + 1, 'to': LAST_DAY + 2}), ('`to` before `from`', ONE, {'to': 99}),
    ('year 1969', MONTHS, {'y': 1969}), ('year 2200', MONTHS, {'y': 2200}), ('month 0', MONTHS, {'m': 0}), ('month 13', MONTHS, {'m': 13}), ('December 2199', MONTHS, {'y': 2199, 'm': 12}),
    ('July 1969', YEAR, {'y': 1969}), ('July 2199', YEAR, {'y': 2199}), ('July 2200', YEAR, {'y': 2200}),
    ('A -1', STEPS, {'A': -1}), ('A after the last day', STEPS, {'A': LAST_DAY + 1, 'B': lambda steps: LAST_DAY + 1 + steps}), ('B after the last day', STEPS, {'B': LAST_DAY + 1}), ('B before A', STEPS, {'B': 99}), ('S 0', STEPS, {'S': 0}), ('S 367', STEPS, {'S': 367}),
    ('B after the last day and no window ends there', STEPS, {'A': LAST_DAY - 5, 'B': LAST_DAY + 1, 'L': 1}), ('L 0', STEPS, {'L': 0}), ('L 367', STEPS, {'L': 367}), ('the last window ends after the last day', STEPS, {'A': lambda steps: LAST_DAY - 3 - steps, 'B': LAST_DAY - 3, 'L': 30, 'end': 'whole'}))]
OF_NUMBER = [('Size', what, in_windows_of(way, **change)) for what, way, change in (
    ('no month', MONTHS, {'n': 0}), ('-1 months', MONTHS, {'n': -1}), ('1,001 months', MONTHS, {'n': 1001}), ('1,001 steps', STEPS, {'A': 100, 'B': 1100, 'S': 1}), ('1,001 steps, some left out', STEPS, {'A': 100, 'B': 1100, 'S': 1, 'end': 'fit'}))]
SCALE = [('Scale', f'{name} {v}', put(name, v)) for name in ('a', 'b') for v in (0, E9 + 1)]
HUGE, E12, E13 = 10**16 + 1, 10**12, 10**13

FAULTS_OF_IMAGES = OF_WINDOW + [('Zone', 'zone -721', put('zone', -721)), ('Zone', 'zone 841', put('zone', 841))] + OF_NUMBER + [
    ('Size', 'no sensor', put('sensors', [])), ('Size', '9 sensors', lambda q, r: q.update(sensors=json.loads(json.dumps((q['sensors'] * 9)[:9])))), ('Size', '5 masks', five_masks), ('Size', '4 lines for p', four_lines('p')),
    ('Size', '4 lines for q', four_lines('q')), ('Size', '10,001 images', repeated('images', 10_001)),
    ('Sensor', 'mask -1', in_sensor(lambda sensor: sensor['masks'].__setitem__(0, -1))), ('Sensor', 'mask 65,536', in_sensor(lambda sensor: sensor['masks'].__setitem__(-1, 65_536))),
    ('Sensor', 'm 0', in_line('p', 1, 0)), ('Sensor', 'm too large', in_line('q', 1, E9 + 1)), ('Sensor', 'c too small', in_line('p', 2, -E12 - 1)), ('Sensor', 'c too large', in_line('q', 2, E12 + 1)),
    ('Sensor', 'd 0', in_line('q', 3, 0)), ('Sensor', 'd too large', in_line('p', 3, E9 + 1)), ('Sensor', '`lo` too small', in_limits(0, -E12 - 1)), ('Sensor', '`hi` too large', in_limits(1, E12 + 1)),
    ('Sensor', '`under` 0', in_limits(2, 0)), ('Sensor', '`under` too large', in_limits(2, E9 + 1)), ('Sensor', '`lo` above `hi`', in_limits(0, 10**6)), ('Sensor', 'sensor 0', in_one_of('images', 1, 0)), ('Sensor', 'a sensor after the last', in_one_of('images', 1, 10)),
    ('Sensor', 'sensor 0 and five quality numbers', lambda q, r: q['images'].append([5, 0, [0, None, 1, 2, 3], 1, 1])), ('Sensor', 'a sensor after the last and no quality number', lambda q, r: q['images'].append([5, 10, [], 1, 1])),
    ('Time', 'time -1', in_one_of('images', 0, -1)), ('Time', 'time too late', in_one_of('images', 0, LAST_TIME + 1)), ('Quality', 'quality -1', in_quality(-1)), ('Quality', 'quality 65,536', in_quality(65_536)),
    ('Value', 'p too large', in_one_of('images', 3, HUGE)), ('Value', 'q too small', in_one_of('images', 4, -HUGE)), ('Value', 'N too large', in_one_of('images', 4, [HUGE, 3])), ('Value', 'N too small', in_one_of('images', 3, [-HUGE, 149])),
    ('Value', 'e -1', in_one_of('images', 3, [1, -1])), ('Value', 'e 150', in_one_of('images', 4, [1, 150])),
    ('Value', 'e -1 and N missing', in_one_of('images', 4, [None, -1])), ('Value', 'e 150 and N missing', in_one_of('images', 3, [None, 150]))] + SCALE


def in_days(change):
    """Five images side by side, with this change."""
    def act(q, r):
        q['images'] = [[90 + 8 * i, 8, each[2]] for i, each in enumerate((q['images'] * 5)[:5])]
        change(q['images'])
    return act


FAULTS_OF_CELLS = OF_WINDOW + OF_NUMBER + [
    ('Size', '1,001 images', in_days(lambda images: images.extend([130 + 8 * i, 8, [1, 2, 3, 4]] for i in range(996)))),
    ('Place', '`right` -1', put('place', [-1, 5])), ('Place', '`right` too large', put('place', [E9 + 1, 5])), ('Place', '`up` -1', put('place', [5, -1])), ('Place', '`up` too large', put('place', [5, E9 + 1])),
    ('Image', 'span 0', in_days(lambda images: images[1].__setitem__(1, 0))), ('Image', 'span 9', in_days(lambda images: images[3].__setitem__(1, 9))), ('Image', 'day -1', in_days(lambda images: images[0].__setitem__(0, -1))),
    ('Image', 'day after the last', in_days(lambda images: images[3].__setitem__(0, LAST_DAY + 1))), ('Image', 'one day in two images', in_days(lambda images: images[2].__setitem__(0, 105))),
    ('Image', 'not in order', in_days(lambda images: images.reverse())), ('Image', 'an image twice', in_days(lambda images: images.insert(1, images[1]))),
    ('Value', 'a number too large', in_one_of('images', None, 10**6 + 1)), ('Value', 'a number too small', in_one_of('images', None, -10**6 - 1)), ('Value', '`lo` too small', put('lo', -E9 - 1)), ('Value', '`hi` too large', put('hi', E9 + 1)),
    ('Value', '`lo` above `hi`', put('lo', E9)), ('Least', '`least` 0', put('least', 0)), ('Least', '`least` 367', put('least', 367))] + SCALE


def in_list(v):
    def act(q, r):
        q['groups'] = [[8], [v, 6]]
    return act


def in_weights(v):
    def act(q, r):
        q['weights'][r.randrange(len(q['weights']))] = v
    return act


def no_map(q, r):
    """The map of the first image goes. When it is the only one it gets another year."""
    year = answer_of_class_maps(q)['images'][0][0]
    q['maps'] = [each for each in q['maps'] if each[0] != year] or [[1970, q['maps'][0][1]]]


FAULTS_OF_CLASS_MAPS = [
    ('Size', 'no group', put('groups', [])), ('Size', '301 groups', repeated('groups', 301)), ('Size', 'a list without an entry', lambda q, r: q['groups'].append([])), ('Size', 'a list of 257', lambda q, r: q['groups'].append([8] * 257)),
    ('Size', '1,001 images', repeated('images', 1001)), ('Size', 'no class map', put('maps', [])), ('Size', '1,001 class maps', repeated('maps', 1001)),
    ('Weight', 'weight 0', in_weights(0)), ('Weight', 'weight too large', in_weights(E12 + 1)), ('Class', 'class -1 of a pixel', in_one_of('maps', None, -1)), ('Class', 'class 256 of a pixel', in_one_of('maps', None, 256)),
    ('Class', 'class -1 in a list', in_list(-1)), ('Class', 'class 256 in a list', in_list(256)), ('Limits', '`lo` too small', put('lo', -E13 - 1)), ('Limits', '`hi` too large', put('hi', E13 + 1)), ('Limits', '`lo` above `hi`', put('lo', 1000)),
    ('Value', 'a value too large', in_one_of('images', None, E13 + 1)), ('Value', 'a value too small', in_one_of('images', None, -E13 - 1)), ('Least', '`least` -1', put('least', -1)), ('Least', '`least` too large', put('least', 1_000_001))] + SCALE[:3] + [
    ('Scale', 'b too large', put('b', E12 + 1)), ('Unit', "a' 0", put('a2', 0)), ('Unit', "a' too large", put('a2', E9 + 1)), ('Unit', "b' 0", put('b2', 0)), ('Unit', "b' too large", put('b2', E12 + 1)),
    ('Date', 'A -1', put('A', -1)), ('Date', 'A after the last day', put('A', LAST_DAY + 1)), ('Date', 'a day after the last', in_one_of('images', 0, LAST_DAY + 1)), ('Date', 'a day before A', lambda q, r: r.choice(q['images']).__setitem__(0, q['A'] - 1)),
    ('Date', '`length` 0', put('length', 0)), ('Date', '`length` 367', put('length', 367)), ('Date', 'year 1969', lambda q, r: q['maps'].append([1969, q['maps'][0][1]])), ('Date', 'year 2200', lambda q, r: q['maps'].append([2200, q['maps'][0][1]])),
    ('Date', 'a year twice', lambda q, r: q['maps'].append(q['maps'][0])), ('Map', 'a year without a map', no_map)]


def slots(faults):
    """The names in their order. Then each fault alone, and each beside each of the next name; each name, and each two names, at least 21 times."""
    order = list(dict.fromkeys(name for name, _, _ in faults))
    of = {name: [i for i, fault in enumerate(faults) if fault[0] == name] for name in order}

    def fit(i, k):
        ways = {getattr(faults[each][2], 'way', None) for each in (i, k)} - {None}
        first, second = faults[i][1], faults[k][1]
        no_window = first == 'December 2199' and second in ('no month', '-1 months')    # no window, so none ends too late
        few = first in ('B before A', 'S 0', 'S 367', 'B after the last day and no window ends there') and second.startswith('1,001 steps')
        return len(ways) < 2 and not no_window and not few

    found = []
    for those in [[(i,) for i in of[name]] for name in order] + [[(i, k) for i in of[name] for k in of[after] if fit(i, k)] for name, after in zip(order, order[1:])]:
        found += those * -(-21 // len(those))
    return order, found


REFUSALS = {'figures': FAULTS_OF_IMAGES, 'means': FAULTS_OF_IMAGES, 'cells': FAULTS_OF_CELLS, 'class maps': FAULTS_OF_CLASS_MAPS}
SLOTS = {kind: slots(faults) for kind, faults in REFUSALS.items()}


# Each fault alone. A question of `refused images` is `figures` or `means`.
ALONE = {'refused images': [('figures', i) for i in range(len(FAULTS_OF_IMAGES))] + [('means', i) for i in range(len(FAULTS_OF_IMAGES))],
         'refused days': [('cells', i) for i in range(len(FAULTS_OF_CELLS))] + [('class maps', i) for i in range(len(FAULTS_OF_CLASS_MAPS))]}
KINDS += ALONE
SLIPS.update({name: [] for name in ALONE})


def name_alone(kind, i):
    return f"{'maps' if kind == 'class maps' else 'cells' if kind == 'cells' else 'images'}: {REFUSALS[kind][i][0]}, {REFUSALS[kind][i][1]}"


def refused(r, kind, slot):
    faults = REFUSALS[kind]
    q = some_class_maps(r, True) if kind == 'class maps' else some_cells(r, True) if kind == 'cells' else some_images(r, kind, True)
    q = json.loads(json.dumps(q))       # no list stands in two places
    for i in reversed(slot):
        faults[i][2](q, r)
    q.pop('windows are faulty', None)
    names = [faults[i][0] for i in slot]
    return json.loads(json.dumps(q)), [' and '.join(names) if len(names) > 1 else names[0] + ' alone'], {'refused': names[0]}, [faults[i][1] for i in slot]


# ================================================ all together

def accepted(r, kind, turn):
    if kind in ('class maps', 'cells'):
        q = some_class_maps(r) if kind == 'class maps' else some_cells(r)
        if turn % 40 == 39:
            (ends_of_class_maps if kind == 'class maps' else ends_of_cells)(r, q)
        return q
    q = some_images(r, kind)
    way = turn % 12
    if turn % 40 == 39:
        ends_of_images(r, q)
    elif way in (0, 9) and kind == 'figures':
        closer(r, q)
    elif way == 0 or way == 1 and kind != 'kernel':
        at_the_edge(r, q)
    elif way == 1 or way in (2, 8) and kind == 'kernel':
        edge_of_kernel(r, q)
    elif way in (2, 8) or way == 11 and kind != 'kernel':
        exact_half(r, q)
    elif way == 3:
        from_the_code(r, q)
    elif way == 10:
        limits_and_lines(r, q)
    elif way < 8:
        one_change(r, q, kind)
    return q


def made(seed=1, count=2000, kind='figures'):
    """(question, cases, answer), all from this file."""
    asked = 0
    for turn in range(count):
        r = random.Random(f'{seed} {kind} {turn}')
        number = turn // 5 * 2 + turn % 5
        if kind in ALONE:
            of, i = ALONE[kind][turn % len(ALONE[kind])]
            question, _, answer, _ = refused(r, of, (i,))
            yield question, [name_alone(of, i)], answer
            continue
        if kind in REFUSALS and turn % 5 < 2 and number < len(SLOTS[kind][1]):
            yield refused(r, kind, SLOTS[kind][1][number])[:3]
            continue
        SLIP[0] = None
        while True:
            question, distances = accepted(r, kind, asked), []
            answer = answer_of_figures(question, distances) if kind in ('figures', 'kernel') else SECOND_WAY[kind](question)
            if not distances or min(distances) > Decimal(10)**-29:
                break
        asked += 1
        cases = []
        for name in SLIPS[kind]:
            SLIP[0] = name
            if SECOND_WAY[kind](question) != answer:
                cases.append(name)
        SLIP[0] = None
        if asked % 40 == 0:
            cases.append('ends of the ranges')
        yield question, cases, answer


def undecided(seed=1, count=40):
    """(question, answer): kernels within 10^-30 of a half. For these the rule allows `M` with reason 5 as well."""
    for turn in range(count):
        r = random.Random(f'{seed} undecided {turn}')
        if turn % 4 == 0:       # an index 0 beside one far from 0: the mean is just below 1/2
            question = some_images(r, 'kernel')
            plain(question, r, [(3, 3), with_index(r.choice([-1, 1]) * r.randrange(10, 10**6), 1)])
            question.update(a=r.choice([1, 5, 25]), b=1, below='use')
            yield question, answer_of_figures(question)
            continue
        while True:
            question = some_images(r, 'kernel')
            with localcontext() as c:
                c.prec = 120
                a = r.choice([10, 1000])
                target = atanh(Decimal(2 * r.randrange(1, a * 6 // 10) - 1) / (2 * a)).sqrt()
                h0, h1, k0, k1, x = 0, 1, 1, 0, target    # the continued fraction of the target
                while k1 < 10**15:
                    whole = int(x)
                    h0, h1, k0, k1 = h1, whole * h1 + h0, k1, whole * k1 + k0
                    x = 1 / (x - whole)
            if k1 > 4 * 10**15:
                continue
            plain(question, r, [with_index(h1, k1)])
            question.update(a=a, b=1, below='use')
            distances = []
            answer = answer_of_figures(question, distances)
            if min(distances) < Decimal(10)**-30:
                break
        yield question, answer


def questions(seed, count, answer, kind='figures'):
    """(question, answer(question), cases) for any function. Nothing is compared."""
    for question, cases, _ in made(seed, count, kind):
        yield question, answer(question), cases


def main():
    words = [word for word in sys.argv[1:] if not word.startswith('--')]
    seed, count = int(words[0]) if words else 1, int(words[1]) if len(words) > 1 else 2000
    kinds = [words[2]] if len(words) > 2 else KINDS
    if '--write' in sys.argv:
        for kind in kinds:
            for question, _, answer in made(seed, count, kind):
                print(json.dumps([question, answer]))
        return 0
    import image_chains
    bad = 0
    for kind in kinds:
        seen, reached, different = Counter(), Counter(), 0
        for question, cases, answer in made(seed, count, kind):
            seen.update(cases)
            reached['refused' if 'refused' in answer else 'answered'] += 1
            if image_chains.answer(question) != answer:
                different += 1
                if different < 3:
                    print('DIFFERENT', json.dumps(question)[:1500], image_chains.answer(question), answer)
        order = SLOTS[kind][0] if kind in REFUSALS else []
        wanted = SLIPS[kind] + ['ends of the ranges'] * (kind in SECOND_WAY) + list(dict.fromkeys(name_alone(*each) for each in ALONE.get(kind, []))) + [name + ' alone' for name in order] + [' and '.join(two) for two in zip(order, order[1:])]
        seldom = [name for name in wanted if seen[name] * 2000 < 20 * count]
        print(f'{kind}, seed {seed}: {dict(reached)}, {different} different, {len(wanted)} cases, the rarest {min((seen[name], name) for name in wanted)}')
        for name in wanted:
            if name in seldom or '--cases' in sys.argv:
                print(f'  {seen[name]:5} {name}' + ('   TOO SELDOM' if name in seldom else ''))
        bad += different + len(seldom)
    if len(words) < 3:
        different = sum(image_chains.answer(q) != answer or image_chains.may_be_undecided(q) != [True] for q, answer in undecided(seed))
        print(f'undecided, seed {seed}: 40 questions, {different} different')
        bad += different
    return bad > 0


if __name__ == '__main__':
    sys.exit(main())
