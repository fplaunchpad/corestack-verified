"""Made-up questions for the series, the profile and the two columns, and what they reach.

    python made_up.py [SEED [COUNT [KIND]]]
    python made_up.py SEED COUNT KIND --write

Makes COUNT (default 2,000) questions of each kind (filled, profile, cells) and prints how
often each case occurs. It ends with an error when a case of the list occurs less than 20
times in 2,000 questions, or when an answer of image_fits.py is not the one that is worked out
here. With --write it prints instead one line of JSON for each question, with the answer of
image_fits.py. A question depends only on the seed, its kind and its number.

For another program:

    made(kind, seed, count)                 gives (question, cases, answer)
    questions(kind, seed, count, answer)    gives (question, answer(question), cases)
    large(kind)                             gives (question, answer) for a few long lists

`made` and `large` use no other module: the questions, the names of their cases and the answers
come from this file alone, in another way than in image_fits.py. `answer` is any function from
a question to its answer. Without it that of image_fits.py is taken. Nothing is compared in
`questions`.

A part of the questions is built to be refused, for one fault or for two at once. The others
are drawn so that ends and ties are common.
"""
import json
import random
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, count as count_from
from math import lcm

M = None
B = 10**9
V = 10**15                                               # the limit of a ring, a threshold and a cell
W = 10**40                                               # the limit of a band
DAY = 86_400_000
LAST = 84_005
END = 10**13
HALF = Fraction(1, 2)


# ------------------------------------------------ the answers, worked out in another way

def nearest(v):
    v = Fraction(v)
    return (2 * v.numerator + v.denominator) // (2 * v.denominator)


def two_in_the_middle(numbers):
    """The smallest number with at least half of the numbers at or below it, and the largest
    with at least half at or above it."""
    seen, k = Counter(numbers), len(numbers)
    found = []
    for turned in (False, True):
        passed = 0
        for v in sorted(seen, reverse=turned):
            passed += seen[v]
            if 2 * passed >= k:
                found.append(v)
                break
    return found


def middle(numbers):
    return Fraction(sum(two_in_the_middle(numbers))) / 2


def fit(pairs):
    """From the distances to the two means: the means, the slope, and the square. The slope is
    None without a line."""
    n = len(pairs)
    if n == 0:
        return M, M, M, M
    mx, my = Fraction(sum(x for x, _ in pairs)) / n, Fraction(sum(y for _, y in pairs)) / n
    xx, xy, yy = (sum(us) for us in zip(*(((x - mx)**2, (x - mx) * (y - my), (y - my)**2) for x, y in pairs)))
    if not xx:
        return mx, my, M, M
    return mx, my, xy / xx, xy**2 / (xx * yy) if yy else M


def by_day(images):
    days = {}
    for time, *rest in images:
        days.setdefault(time // DAY, []).append(rest)
    return days


def within(days, d, e):
    return [image for day in range(d, e) for image in days.get(day, ())]


def own_value(p, q, zero):
    if p is M or q is M or min(p, q) < 0:
        return M
    if p == q == 0:
        return Fraction(0) if zero == 'zero' else M
    return 1 - Fraction(2 * q, p + q)


def expected_filled(q):
    """The answer, and what `look_at_filled` needs of the way to it. A quality is held as twice
    its number."""
    own, modis = by_day(q['own']), by_day(q['modis'])
    found = []
    for k in count_from():
        d = q['first'] + k * q['step']
        if d > q['last']:
            break
        e = d + q['length']
        if q['end'] == 'cut' and e > q['last']:
            e = q['last']
        images = [own_value(*image, q['zero']) for image in within(own, d, e)]
        values = [v for v in images if v is not M]
        near = within(modis, d - q['before'], d + q['after'])
        others, marks = [v for v, _ in near if v is not M], [g for _, g in near if g is not M]
        g = 6 if not marks else 2 * max(marks) if q['quality'] == 'worst' else sum(two_in_the_middle(marks))
        found.append({'d': d, 'e': e, 'images': images, 'values': values, 'near': near, 'others': others, 'marks': marks, 'g': g,
                      'y': middle(values) if values else M, 'x': middle(others) if others else M})
    both = [each for each in found if each['x'] is not M and each['y'] is not M]
    pairs = [(each['x'], each['y']) for each in both if each['g'] <= 2 * q['fit_to']]
    mx, my, slope, square = fit(pairs)
    because = 1 if len(pairs) < q['least'] else 2 if slope is M else 0
    all_equal = slope is M
    if because:
        slope = square = M
    dates = []
    for each in found:
        x, y, g = each['x'], each['y'], each['g']
        v, way, mark = (y, 0, 10) if y is not M else (M, 2, M) if x is M else (M, 3, M) if because else \
            (my + slope * (x - mx), 1, {0: 8, 1: 10, 2: 5, 3: 10}.get(g, 2))
        each.update(v=v, way=way, mark=mark)
        dates.append([M if v is M else nearest(v * q['a'] / q['b']), way, mark, len(each['values'])])
    sign = M if slope is M else 0 if slope == 0 else 1 if slope > 0 else -1
    answer = {'dates': dates, 'pairs': len(pairs), 'because': because, 'sign': sign, 'square': M if square is M else nearest(square * 10**6)}
    return answer, {'found': found, 'pairs': pairs, 'both': len(both), 'square': square, 'all x equal': all_equal and len(pairs) > 1}


@cache
def inverse(n, g):
    """The inverse of the matrix of the normal equations, with i^(j + k) summed over the places
    in row j and column k, as whole numbers over one common denominator."""
    size = g + 1
    powers = [sum(i**k for i in range(n)) for k in range(2 * g + 1)]
    rows = [[Fraction(powers[j + k]) for k in range(size)] + [Fraction(j == k) for k in range(size)] for j in range(size)]
    for j in range(size):
        rows[j] = [v / rows[j][j] for v in rows[j]]      # never 0: every leading part is of full rank
        for other in range(size):
            if other != j and rows[other][j]:
                part = rows[other][j]
                rows[other] = [v - part * u for v, u in zip(rows[other], rows[j])]
    common = lcm(*(v.denominator for row in rows for v in row[size:]))
    return [[int(v * common) for v in row[size:]] for row in rows], common


def smoothed(rings, degree):
    """From the coefficients of the powers of i, which the normal equations give."""
    n = len(rings)
    g = min(degree, n - 1)
    rows, common = inverse(n, g)
    right = [sum(i**k * ring for i, ring in enumerate(rings)) for k in range(g + 1)]
    factors = [sum(u * v for u, v in zip(row, right)) for row in rows]
    return [Fraction(sum(f * i**k for k, f in enumerate(factors)), common) for i in range(n)]


def falls(s):
    """The sums of the slopes of the pieces before each piece, and of all: a score is the
    difference of two of them."""
    sums = [Fraction(0)]
    for j in range(0, len(s) - 1, 3):
        piece = s[j:j + 4]
        _, _, slope, _ = fit([*enumerate(piece)])
        sums.append(sums[-1] + slope)
    return sums


STARTS = {'first': (0,), 'third': (2,), 'best': (0, 1, 2)}


def expected_profile(q):
    if M in q['rings']:
        return {'distance': M, 'reason': 1, 'flag': M, 'score': M}, {}
    sums = falls(smoothed(q['rings'], q['degree']))
    pieces = len(sums) - 1
    scores = {(k, j): sums[k] - sums[j + 1] for k in range(3) for j in range(k, pieces)}
    reached = {place for place, v in scores.items() if v >= q['threshold']}
    flags = {(k, j) for k, j in reached if 2 <= j - k <= 5}
    looked = {(k, j) for k, j in scores if j < pieces - 1 and k in STARTS[q['start']]}
    way = {'scores': scores, 'pieces': pieces, 'flags': flags, 'looked': looked, 'reached': reached}
    if not looked & reached:
        return {'distance': M, 'reason': 2, 'flag': 1 if flags else 0, 'score': M}, way
    k, j = max(looked & reached, key=lambda place: (scores[place], -place[0], place[1]))
    way['taken'] = k, j
    v = scores[k, j] * q['a'] / q['b']
    way['v'] = v
    return {'distance': q['inner'] + q['apart'] * 3 * (j + 1), 'reason': 0, 'flag': 1 if flags else 0, 'score': nearest(v)}, way


def expected_cells(q):
    pairs = q['pairs']
    ratio, area = Fraction(*q['ratio']), Fraction(*q['area'])
    error = middle([max(x, y) - min(x, y) for x, y in pairs])
    way = {'error': error * area, 'percent': error * 10_000 / q['cell'], 'error itself': error}
    names = ('slope', 'offset', 'square', 'middle slope', 'middle offset')
    mx, my, slope, square = fit(pairs)
    reason = 1 if len(pairs) < q['least'] else 2 if slope is M else 0
    reasons = dict.fromkeys(names, reason)
    if not reason:
        # Each two pairs are met from both sides, so each slope comes twice, which leaves the
        # median as it is. The order is by whole numbers: different slopes are 1 / (4 · 10^30)
        # apart or more, so they stay different when multiplied by 10^31 and rounded down.
        slopes = {}
        order = []
        for x, y in pairs:
            for u, v in pairs:
                if x != u:
                    order.append((y - v) * 10**31 // (x - u))
                    slopes[order[-1]] = y - v, x - u
        middle_slope = sum(Fraction(*slopes[key]) for key in two_in_the_middle(order)) / 2
        middle_x, middle_y = middle([x for x, _ in pairs]), middle([y for _, y in pairs])
        way.update({'slope': slope * ratio, 'offset': (my - slope * mx) * area, 'middle slope': middle_slope * ratio,
                    'middle offset': (middle_y - middle_slope * middle_x) * area, 'slopes': order,
                    'middle offset by the middle of y - slope x': (middle_slope, middle_y - middle_slope * middle_x)})
        if square is M:
            reasons['square'] = 3
        else:
            way['square'] = square * ratio
            way['square itself'] = square
    reasons.update(error=0, percent=0)
    return {name: [M if why else nearest(way[name]), why] for name, why in reasons.items()}, way


# ------------------------------------------------ help for making and naming

def chance(r, percent):
    return r.randrange(100) < percent


def draw(r, low, high, often=()):
    """A number of a range: an end, a number that is often of interest, or any."""
    kind = r.randrange(100)
    if kind < 12:
        return low
    if kind < 24:
        return high
    return r.choice(often) if often and kind < 85 else r.randint(low, high)


def both_ends(name, low, high):
    return [f'{name} is {low:,}', f'{name} is {high:,}']


def ends(tags, name, v, low, high):
    if v == low:
        tags.add(f'{name} is {low:,}')
    if v == high:
        tags.add(f'{name} is {high:,}')


def halves(tags, name, v):
    if v is not M and v % 1 == HALF:
        tags.add(f'{name}: a half ' + ('above' if v > 0 else 'below') + ' 0 goes up')


def both_halves(*names):
    return [f'{name}: a half {side} 0 goes up' for name in names for side in ('above', 'below')]


def signs(tags, name, v):
    tags.add(f'{name} is ' + ('below 0' if v < 0 else 'above 0' if v else '0'))


def all_signs(*names):
    return [f'{name} is {side}' for name in names for side in ('below 0', '0', 'above 0')]


def scale(r, small=((1, 1), (1, 1), (1, 2))):
    """Halves are common with a small one."""
    if chance(r, 40):
        return r.choice(small)
    return draw(r, 1, B, (10**6, 10**6, 1000, 1)), draw(r, 1, B, (1, 1, 1, 10))


# ------------------------------------------------ a series filled from another one

RANGES = {'first': (0, LAST), 'last': (0, LAST), 'step': (1, 366), 'length': (1, 366), 'before': (0, 366), 'after': (0, 366), 'fit_to': (0, 3), 'least': (2, 400), 'a': (1, B), 'b': (1, B)}
SPELLED = {'first': '`A`', 'last': '`B`', 'step': '`S`', 'length': '`L`', 'before': '`before`', 'after': '`after`', 'fit_to': '`fit to`', 'least': '`least`', 'a': 'a', 'b': 'b'}
# x, and y in tenths, whose square is a whole number of millionths and a half
SQUARES = [((0, 2, 4, 4, 1), (6, 6, 6, 2, 2)), ((3, 3, 1, 2, 3), (1, 4, 6, 2, 6)), ((2, 2, 1, 4, 2), (3, 7, 7, 8, 5)), ((2, 1, 0, 2, 2), (4, 8, 2, 0, 1)),
           ((1, 2, 1, 1, 0), (4, 4, 4, 6, 1)), ((3, 0, 4, 2, 0), (1, 6, 4, 5, 4))]


def moment(r, d, e):
    """A time in the days from d to e, often the first or the last one, or just outside."""
    kind = r.randrange(100)
    time = d * DAY if kind < 20 else e * DAY - 1 if kind < 35 else e * DAY if kind < 45 else d * DAY - 1 if kind < 52 else r.randint(d * DAY, max(e * DAY - 1, d * DAY))
    return min(max(time, 0), END)


def some_bands(r):
    kind = r.randrange(100)
    p, q = r.randint(0, 9), r.randint(0, 9)
    if kind < 8:
        return r.choice([(M, q), (p, M), (M, M)])
    if kind < 18:
        return r.choice([(-p - 1, q), (p, -q - 1), (-p - 1, p + 1), (p + 1, -p - 1)])
    if kind < 26:
        return 0, 0
    if kind < 34:
        return r.choice([(p + 1, 0), (0, q + 1)])
    return p, q


def large_bands(r, p, q):
    """Bands up to the limit: at it, of one size between 10^15 and 10^40, or just beyond 10^15."""
    if p is M or q is M:
        return p, q
    kind = r.randrange(100)
    if kind < 45:
        pair = r.choice([-W, W, W, W]), r.choice([-W, W, W, W - 1, r.randint(0, W)])
        return pair if chance(r, 50) else pair[::-1]
    if kind < 85:
        size = 10**r.randint(16, 39)
        return r.randint(size // 10, size), r.randint(size // 10, size)
    return r.choice([V + 1, V + 1, -V - 1, V]), r.choice([V + 1, 3 * V, -V - 1])


def for_value(t, under=10):
    """Two bands with the own value t / under."""
    return under + t, under - t


def a_quality(r):
    return r.choice([0, 0, 0, 0, 1, 1, 1, 2, 3, 3, M])


def make_filled(r, turn):
    style = turn % 13
    if style == 4 and turn // 13 % 2:
        style = 5
    if style == 1:
        style = 8 + turn // 13 % 2
    q = {'step': 16, 'length': 16, 'end': r.choice(['whole', 'cut']), 'before': 8, 'after': 8, 'quality': r.choice(['median', 'worst']), 'fit_to': r.choice([0, 1, 1, 2, 3, 3, 3]),
         'least': r.choice([2, 2, 2, 3, 3, 4]), 'zero': r.choice(['none', 'zero'])}
    q['a'], q['b'] = scale(r, ((5, 1), (5, 1), (5, 2), (1, 1)))
    number = r.randint(1, 8)
    first = r.choice([0, 3, 19_000, r.randint(400, 80_000)])
    if style in (2, 10, 12):                          # other steps, lengths and windows
        for name in ('step', 'length', 'before', 'after'):
            q[name] = r.choice(RANGES[name]) if chance(r, 30) else draw(r, *RANGES[name], (1, 2, 5, 14, 16, 30))
        number = r.randint(1, 4)
    if style == 4:
        number = 400
        q['step'] = r.choice([1, 1, 2])
    q['first'] = first
    q['last'] = first + (number - 1) * q['step'] + r.choice([0, 0, r.randrange(q['step'])])
    if style == 5:                                       # at an end of the days
        q['first'], q['last'] = r.choice([*[(0, 0), (LAST, LAST)] * 3, (0, 33), (LAST - r.randint(1, 60), LAST)])
    if number == 400 and q['step'] == 1:
        q['last'] = first + 399
    dates = [*range(q['first'], q['last'] + 1, q['step'])]
    own, modis = [], []
    if style in (3, 6, 7, 8, 9):                            # one image at each date, on a line or near it
        q.update(end='whole', least=r.choice([2, 2, 3]), fit_to=r.choice([1, 1, 1, 2, 2, 2, 3, 3]), quality=r.choice(['median', 'median', 'worst']))
        k = r.randint(4, 8)
        x = [r.randint(-4, 6) for _ in range(k)]
        slope, offset = r.choice([-1, 1, 1, 2, -2, -2, 0]), r.choice([-5, -4, -3, -1, 0, 1, 2, 3])
        y = [min(max(slope * u + offset, -9), 9) for u in x]
        if style == 7:
            y = [r.randint(-9, 9) for _ in x]
        if style == 8:
            x, y = r.choice([*SQUARES * 3, *[((0, 1, 2), (3, 5, 3)), ((0, 0, 1, 1), (2, 4, 4, 2)), ((0, 0, 1, 1), (-2, 4, 4, -2))] * 4])
            q.update(fit_to=3)
        if style == 9:                                   # all x equal, or all y
            x, y = ([x[0]] * k, y) if chance(r, 65) else (x, [y[0]] * k)
            q['least'] = r.choice([2, 2, 3, 6, 8]) if x[0] == x[-1] else 2
        if style in (3, 6, 7) and chance(r, 80):
            q.update(quality='median', a=5, b=1)
        gaps = [chance(r, 50) for _ in x] if style != 8 else [False] * len(x)
        days = [q['first'] + 16 * i for i in range(len(x) + (style == 8))]
        q['last'] = min(days[-1], LAST)
        q['first'] = max(q['last'] - days[-1] + days[0], 0)
        days = [q['first'] + 16 * i for i in range(len(days))]
        for d, u, v, gap in zip(days, x, y, gaps):
            if not gap:
                own.append((d * DAY + r.randrange(DAY), *for_value(v)))
            two = r.choice([(0, M), (1, M), (2, M), (3, M), (M, M), (0, 1), (0, 1), (0, 1), (1, 2), (1, 2), (0, 3), (1, 2), (1, 2), (2, 3), (2, 3), (2, 3)]) if chance(r, 80 if gap else 35) else (r.choice([0, 0, 0, 1, 1, 2, 3]), M)
            if not gap and chance(r, 12):                # a median of 1.5 where a pair can be
                two = r.choice([(1, 2), (1, 2), (0, 3)])
            modis.append((d * DAY + r.randrange(DAY), u, two[0]))
            if two[1] is not M:                          # a second quality, for one between two
                modis.append((d * DAY, u, two[1]))
        if style == 8:                                   # a date to be filled, often far outside
            modis.append((days[-1] * DAY, r.choice([30, -30, -29, 31]), 0))
    elif style == 4:
        for _ in range(r.randint(3, 12)):
            d = r.choice(dates)
            own.append((moment(r, d, d + q['length']), *some_bands(r)))
            modis.append((moment(r, max(d - 8, 0), d + 8), r.randint(-3, 3), a_quality(r)))
    else:
        for d in dates:
            e = d + q['length']
            if q['end'] == 'cut' and e > q['last'] and chance(r, 50):
                e = max(q['last'], d)
            for _ in range(r.choice([0, 0, 1, 1, 2, 3, 4])):
                own.append((moment(r, d, e), *some_bands(r)))
            for _ in range(r.choice([0, 1, 1, 2, 2, 3, 4])):
                value = M if chance(r, 20) else r.randint(-3, 3)
                modis.append((moment(r, max(d - q['before'], 0), d + q['after']), value, a_quality(r)))
    if style == 10 or style == 2 and chance(r, 60):      # large numbers
        own = [(time, *large_bands(r, *bands)) for time, *bands in own]
        modis = [(time, v if v is M else r.choice([-B, B, r.randint(-B, B)]), g) for time, v, g in modis]
    if style in (5, 11):
        for images in (own, modis):
            if images:
                images.append((r.choice([0, END]), *images[0][1:]))
        if style == 11 and chance(r, 80):
            r.choice([own, modis]).clear()
        if style == 11 and chance(r, 50):
            own.clear()
            modis.clear()
    if style == 12:
        q['least'] = r.choice([400, 400, 5, 2])
        own += own[:2]
        modis += modis[:2]
    if chance(r, 80):
        r.shuffle(own)
        r.shuffle(modis)
    return {**q, 'own': own, 'modis': modis}


def look_at_filled(tags, q, answer, way):
    for name, (low, high) in RANGES.items():
        ends(tags, SPELLED[name], q[name], low, high)
    for name in ('end', 'quality', 'zero'):
        tags.add(f'`{name}` is `{q[name]}`')
    tags.add(f'`fit to` is {q["fit_to"]}')
    found, pairs = way['found'], way['pairs']
    ends(tags, 'the number of dates', len(found), 1, 400)
    tags.add('`B` is ' + ('a date' if found[-1]['d'] == q['last'] else 'no date'))
    for name, images in (('own', q['own']), ('MODIS', q['modis'])):
        times = [image[0] for image in images]
        if not images:
            tags.add(f'{name}: no image')
        if len({*times}) < len(times):
            tags.add(f'{name}: two images with one time')
        if times != sorted(times):
            tags.add(f'{name}: not in the order of time')
        for time in times:
            ends(tags, f'{name}: a time', time, 0, END)
    if not q['own'] and not q['modis']:
        tags.add('both lists are empty')
    for _, p, r in q['own']:
        for name, v, other in (('p', p, r), ('q', r, p)):
            if v is M:
                tags.add(f'{name} is missing')
            else:
                ends(tags, name, v, -W, W)
                if V < abs(v) < W:
                    tags.add(f'{name} is between 10^15 and 10^40 in size')
                if abs(v) == V + 1:
                    tags.add('a band is one beyond 10^15')
                if v < 0:
                    tags.add(f'{name} is below 0')
                if v == 0 and other:
                    tags.add(f'{name} alone is 0')
        if p is not M and r is not M and V < min(p, r) and max(p, r) < W:
            tags.add('a value from two bands between 10^15 and 10^40')
        if p is not M and r is not M and p + r == 0:
            tags.add(f'p + q = 0, with {"two zeros" if p == 0 else "one below 0"}, `{q["zero"]}`')
    for _, v, g in q['modis']:
        if v is not M:
            ends(tags, 'a value of MODIS', v, -B, B)
        tags.add('a quality is ' + ('missing' if g is M else str(g)))
        if (v is M) != (g is M):
            tags.add('MODIS: a ' + ('quality without a value' if v is M else 'value without a quality'))
    own_times, modis_times = {image[0] for image in q['own']}, {image[0] for image in q['modis']}
    seen_in = Counter()
    for each in found:
        d, e = each['d'], each['e']
        for name, times, low, high in (('own', own_times, d, e), ('MODIS', modis_times, d - q['before'], d + q['after'])):
            for where, time in (('at the first moment', low * DAY), ('at the last moment', high * DAY - 1), ('at the end', high * DAY), ('just before the start', low * DAY - 1)):
                if time in times and (low < high or 'last' not in where):
                    tags.add(f'{name}: an image {where} of a window')
        if q['end'] == 'cut' and d + q['length'] > q['last']:
            tags.add('the window is cut')
            if any(e * DAY <= time < (d + q['length']) * DAY for time in own_times):
                tags.add('an own image is lost by `cut`')
            if d == q['last']:
                tags.add('the window is cut to nothing')
        for i, image in enumerate(q['own']):
            if q['own'] and len(found) < 10 and d * DAY <= image[0] < e * DAY:
                seen_in[i] += 1
        values, others, marks, g = each['values'], each['others'], each['marks'], each['g']
        if each['images'] and not values:
            tags.add('all own images of a window are without a value')
        if 0 < len(values) < len(each['images']):
            tags.add('some own images of a window are without a value')
        for name, numbers in (('own', values), ('MODIS', others)):
            if numbers:
                tags.add(f'{name}: a median of ' + (f'{len(numbers)}' if len(numbers) < 4 else '4 or more'))
                low, high = two_in_the_middle(numbers)
                if len(numbers) % 2 == 0:
                    tags.add(f'{name}: the two in the middle ' + ('are equal' if low == high else 'differ'))
                if len({*numbers}) < len(numbers):
                    tags.add(f'{name}: equal numbers in a median')
        if others and not marks:
            tags.add('MODIS: values and no quality in a window')
        if marks and not others:
            tags.add('MODIS: qualities and no value in a window')
        if marks and q['quality'] == 'median' and g % 2:
            tags.add(f'the median of the qualities is {g // 2} and a half')
        if len(marks) > 1 and 2 * max(marks) != sum(two_in_the_middle(marks)):
            tags.add(f'the worst quality is not the median, `{q["quality"]}`')
        if each['x'] is not M and each['y'] is not M:
            limit = 2 * q['fit_to']
            if g == 3 and q['quality'] == 'median' and q['fit_to'] in (1, 2):
                tags.add(f'a pair with the median quality 1 and a half, `fit to` is {q["fit_to"]}')
            tags.add('a pair ' + ('at the limit `fit to`' if g == limit else 'half a quality above `fit to`' if g == limit + 1 else 'beyond `fit to`' if g > limit else 'below `fit to`'))
        tags.add(f'way {each["way"]}')
        v = each['v']
        if each['way'] == 0:
            halves(tags, 'an own value', v * q['a'] / q['b'])
            tags.add('own, ' + ('without a value of MODIS' if each['x'] is M else 'with a value of MODIS'))
            if v == 0:
                tags.add('an own value is 0')
        if each['way'] == 1:
            halves(tags, 'a filled value', v * q['a'] / q['b'])
            tags.add(f'filled, with the mark {each["mark"]} by ' + (f'{g // 2} and a half' if g % 2 else str(g // 2)))
            if abs(v) > 1:
                tags.add('a filled value is ' + ('above 1' if v > 0 else 'below -1'))
            if not marks:
                tags.add('filled, and no quality is there')
        if each['way'] == 2:
            tags.add('way 2, ' + ('and no line' if answer['because'] else 'and a line'))
    if seen_in and max(seen_in.values()) > 1:
        tags.add('an own image is in two windows')
    if len(found) < 10 and len(seen_in) < len(q['own']):
        tags.add('an own image is in no window')
    because, n = answer['because'], len(pairs)
    tags.add(f'*because* is {because}')
    if n < 3:
        tags.add(f'{n} pairs')
    if n == q['least']:
        tags.add('as many pairs as `least`')
    if n == q['least'] - 1:
        tags.add('one pair less than `least`')
    if because == 1 and way['all x equal']:
        tags.add('*because* 1, and all x equal')
    if n < q['least'] <= way['both']:
        tags.add('`fit to` takes the line away')
    if because == 0:
        tags.add(f'the sign is {answer["sign"]}')
        square = way['square']
        tags.add('the square is ' + ('missing with a line' if square is M else '0' if square == 0 else 'a million' if square == 1 else 'in between'))
        if square is not M:
            halves(tags, 'the square', square * 10**6)
        if len({*pairs}) < n:
            tags.add('a pair comes twice')


FILLED_CASES = [
    *[case for name, limits in RANGES.items() for case in both_ends(SPELLED[name], *limits)], *[f'`{name}` is `{word}`' for name, words in
      (('end', ('whole', 'cut')), ('quality', ('median', 'worst')), ('zero', ('none', 'zero'))) for word in words], '`fit to` is 1', '`fit to` is 2',
    *both_ends('the number of dates', 1, 400), '`B` is a date', '`B` is no date',
    *[f'{name}: {what}' for name in ('own', 'MODIS') for what in ('no image', 'two images with one time', 'not in the order of time', *both_ends('a time', 0, END), 'an image at the first moment of a window',
      'an image at the last moment of a window', 'an image at the end of a window', 'an image just before the start of a window', 'a median of 1', 'a median of 2', 'a median of 3', 'a median of 4 or more',
      'the two in the middle are equal', 'the two in the middle differ', 'equal numbers in a median')], 'both lists are empty',
    *[f'{name} {what}' for name in 'pq' for what in ('is missing', 'is below 0', 'alone is 0', f'is {-W:,}', f'is {W:,}', 'is between 10^15 and 10^40 in size')], 'a band is one beyond 10^15', 'a value from two bands between 10^15 and 10^40',
    *[f'p + q = 0, with {what}, `{zero}`' for what in ('two zeros', 'one below 0') for zero in ('none', 'zero')], *both_ends('a value of MODIS', -B, B),
    *[f'a quality is {g}' for g in ('missing', 0, 1, 2, 3)], 'MODIS: a quality without a value', 'MODIS: a value without a quality', 'the window is cut', 'an own image is lost by `cut`',
    'the window is cut to nothing', 'all own images of a window are without a value', 'some own images of a window are without a value', 'MODIS: values and no quality in a window',
    'MODIS: qualities and no value in a window', *[f'the median of the qualities is {g} and a half' for g in range(3)], *[f'the worst quality is not the median, `{word}`' for word in ('median', 'worst')],
    *[f'a pair with the median quality 1 and a half, `fit to` is {n}' for n in (1, 2)], *[f'a pair {what}' for what in ('at the limit `fit to`', 'half a quality above `fit to`', 'beyond `fit to`', 'below `fit to`')], *[f'way {n}' for n in range(4)],
    *both_halves('an own value', 'a filled value'), 'own, without a value of MODIS', 'own, with a value of MODIS', 'an own value is 0',
    *[f'filled, with the mark {mark} by {g}' for mark, g in ((8, 0), (10, '0 and a half'), (5, 1), (10, '1 and a half'), (2, 2), (2, '2 and a half'), (2, 3))], 'a filled value is above 1',
    'a filled value is below -1', 'filled, and no quality is there', 'way 2, and no line', 'way 2, and a line', 'an own image is in two windows', 'an own image is in no window',
    *[f'*because* is {n}' for n in range(3)], *[f'{n} pairs' for n in range(3)], 'as many pairs as `least`', 'one pair less than `least`', '*because* 1, and all x equal', '`fit to` takes the line away',
    *[f'the sign is {n}' for n in (-1, 0, 1)], *[f'the square is {what}' for what in ('missing with a line', '0', 'a million', 'in between')], 'the square: a half above 0 goes up', 'a pair comes twice']


# ------------------------------------------------ a profile over rings

def make_profile(r, turn):
    style = turn % 11
    n = r.choice([4, 5, 6, 7, 8, 9, 10, 11, 12, 13])
    degree = r.choice([12, 12, 11, 8, 8])
    q = {'start': ('first', 'third', 'best')[turn % 3], 'inner': draw(r, 0, 10**6, (100, 100, 25)), 'apart': draw(r, 1, 10**6, (50, 50, 30))}
    q['a'], q['b'] = scale(r, ((1, 1), (1, 2), (1, 2), (1, 20)))
    if style in (0, 1, 2):                               # falls and flat parts, met by the polynomial
        q['start'] = r.choice(['best', q['start']])
        n = r.choice([7, 8, 9, 10, 11, 12, 13, 13])
        degree = 12
        steps = [r.choice([0, 0, 0, -10, -10, -20, 10]) for _ in range(5)]
        if chance(r, 25):                            # a fall, a larger rise, and the same fall
            q['start'], n = 'best', r.choice([11, 12, 13])
            steps[:3] = r.choice([(-10, 20, -10), (-10, 30, -10), (-20, 30, -20)])
        rings = [40]
        for i in range(n - 1):
            rings.append(rings[-1] + steps[i // 3])
    elif style in (3, 4):                                # a polynomial of low degree, so nothing is smoothed away
        n = r.choice([14, 17, 20, 23, 29, 64, r.randint(14, 64)])
        degree = r.choice([2, 3, 8])
        turning, bend, fall = r.randint(-5, n), r.choice([0, 0, 1, -1, 1, -1]), r.choice([0, 1, 2, 10])
        if style == 4:                                   # a rise and then a fall
            turning, bend, fall = r.randint(1, 8), -1, 0
            q['start'] = r.choice(['best', 'best', q['start']])
        rings = [bend * (i - turning)**2 - fall * i for i in range(n)]
    elif style == 5:                                     # anything, with much to be smoothed
        n = r.choice([64, 29, 15, 16, r.randint(4, 64)])
        degree = draw(r, 0, 12, (1, 2, 8, 8))
        rings = [r.randint(-60, 60) - r.choice([0, 2]) * i for i in range(n)]
    elif style == 6:                                     # large numbers
        n = r.choice([n, 64])
        degree = draw(r, 0, 12, (8,))
        rings = [draw(r, -V, V) for _ in range(n)]
        if chance(r, 50):
            rings = [V] * (n // 2) + [-V] * (n - n // 2)
    elif style == 7:                                     # missing rings
        rings = [r.randint(-5, 5) for _ in range(n)]
        for i in ([0], [n - 1], [r.randrange(1, n - 1)], [0, r.randrange(1, n)], [*range(n)])[turn // 11 % 5]:
            rings[i] = M
        degree = draw(r, 0, 12)
    elif style == 8:                                     # a small number of rings
        n = r.choice([4, 5, 6, 7, 8])
        degree = r.choice([n - 1, n, n - 2, 0, 1, 12])
        rings = [r.choice([0, 10, 20]) - 10 * i for i in range(n)]
    elif style == 10:                                    # an even fall, over just so many pieces
        gap, fall, degree = turn // 11 % 4 + 2, r.choice([1, 2, 10]), r.choice([1, 8, 12])
        n = 3 * gap + r.choice([2, 3, 4]) + (r.choice([0, 6, 9]) if gap == 5 else 0)
        rings = [-fall * i for i in range(n)]
        if chance(r, 50):
            q['a'], q['b'] = 1, 2 * fall
    else:                                                # each slope by itself, up to 13 rings
        degree = 12
        rings = [10 * r.randint(-3, 3) for _ in range(n)]
    q['rings'], q['degree'] = rings, degree
    q['threshold'] = draw(r, 1, V, (1, 10, 30))
    if M not in rings:                                   # at one of the scores, or one beside it
        _, way = expected_profile({**q, 'threshold': 1})
        wanted = [v for v in way['scores'].values() if v >= 1] + [v for place, v in way['scores'].items() if place in way['looked'] and v >= 1] * 2
        if wanted and chance(r, 80):
            v = r.choice(wanted)
            q['threshold'] = min(max(-(-v.numerator // v.denominator) + r.choice([0, 0, 0, 0, -1, 1]), 1), V)
        if style in (0, 1, 2) and chance(r, 50):
            q['threshold'] = r.choice([1, 10])
        highest = max((v for (k, j), v in way['scores'].items() if 2 <= j - k <= 5), default=0)
        if style == 4 and highest >= 1:                  # which only one k reaches
            q['threshold'] = nearest(highest - HALF)
        if style == 10:
            q['threshold'] = (gap + 1) * fall - r.choice([0, 0, 0, fall - 1])
    return {name: q[name] for name in ('rings', 'threshold', 'degree', 'start', 'inner', 'apart', 'a', 'b')}


def look_at_profile(tags, q, answer, way):
    rings, n, degree = q['rings'], len(q['rings']), q['degree']
    tags.add(f'`start` is `{q["start"]}`')
    for name, low, high in (('threshold', 1, V), ('degree', 0, 12), ('inner', 0, 10**6), ('apart', 1, 10**6), ('a', 1, B), ('b', 1, B)):
        ends(tags, name, q[name], low, high)
    ends(tags, 'the number of rings', n, 4, 64)
    tags.add(f'the last piece has {(n - 2) % 3 + 2} places')
    tags.add('degree ' + ('below' if degree < n - 1 else 'at' if degree == n - 1 else 'above') + ' n - 1')
    for ring in rings:
        if ring is not M:
            ends(tags, 'a ring', ring, -V, V)
    tags.add(f'reason {answer["reason"]}')
    if answer['reason'] == 1:
        missing = [i for i, ring in enumerate(rings) if ring is M]
        tags.add('missing: ' + ('every ring' if len(missing) == n else 'several rings' if len(missing) > 1 else 'the first ring' if missing[0] == 0 else 'the last ring' if missing[0] == n - 1 else 'a ring in the middle'))
        return
    scores, pieces, flags, looked, reached = (way[name] for name in ('scores', 'pieces', 'flags', 'looked', 'reached'))
    threshold = q['threshold']
    tags.add(f'pieces: {pieces}' if pieces < 6 else 'pieces: 6 or more')
    tags.add(f'a flag of {answer["flag"]} ' + ('without' if answer['reason'] else 'with') + ' a distance')
    if any(scores[place] == threshold for place in looked):
        tags.add('a score that is looked at is the threshold')
    if any(0 < threshold - scores[place] <= 1 for place in looked):
        tags.add('a score that is looked at is just below the threshold')
    if any(scores[place] == threshold for place in flags) and all(scores[place] == threshold for place in flags):
        tags.add('the flag comes from a score at the threshold')
    if len({k for k, _ in flags}) == 1:
        tags.add(f'the flag comes from k = {next(iter(flags))[0]} alone')
    if len({j - k for k, j in flags}) == 1:
        k, j = next(iter(flags))
        tags.add(f'the flag comes from j = k + {j - k} alone')
    if flags and all(j == pieces - 1 for _, j in flags):
        tags.add('the flag comes from the last piece alone')
    if reached and not flags:
        for gap in {j - k for k, j in reached}:
            if gap < 2 or gap > 5:
                tags.add('no flag, with a score that is reached by j ' + ('below k + 2' if gap < 2 else 'above k + 5'))
    if not looked:
        tags.add('no score is looked at')
    last = [scores[k, pieces - 1] for k in STARTS[q['start']] if (k, pieces - 1) in scores]
    if last and max(last) >= threshold and max(last) > max((scores[place] for place in looked), default=0):
        tags.add('the last piece has the highest score')
    others = {start: expected_profile({**q, 'start': start})[0]['distance'] for start in STARTS}
    for one, two in combinations(STARTS, 2):
        if others[one] != others[two]:
            tags.add(f'`{one}` and `{two}` give two distances')
    if answer['reason']:
        return
    halves(tags, 'the score', way['v'])
    k, j = way['taken']
    if q['start'] == 'best':
        tags.add(f'`best` takes k = {k}')
    best = [place for place in looked if scores[place] == scores[k, j]]
    if any(one == k and two < j for one, two in best):
        tags.add('of equal scores, the larger j is taken')
    if any(one > k and two == j for one, two in best):
        tags.add('of equal scores, the smaller k is taken')
    if any(one > k and two > j for one, two in best):
        tags.add('of equal scores, the smaller k is taken, and another has a larger j')
    if any(place in looked and scores[place] >= threshold and scores[place] != scores[k, j] for place in reached):
        tags.add('a lower score is reached too')
    if expected_profile({**q, 'degree': 12 if n < 14 else 0})[0] != answer:
        tags.add('another degree gives another answer')


PROFILE_CASES = [
    *[f'`start` is `{start}`' for start in STARTS], *both_ends('threshold', 1, V), *both_ends('degree', 0, 12), *both_ends('inner', 0, 10**6), *both_ends('apart', 1, 10**6), *both_ends('a', 1, B),
    *both_ends('b', 1, B), *both_ends('the number of rings', 4, 64), *[f'the last piece has {k} places' for k in (2, 3, 4)], 'degree below n - 1', 'degree at n - 1', 'degree above n - 1',
    *both_ends('a ring', -V, V), *[f'reason {k}' for k in range(3)], *[f'missing: {what}' for what in ('every ring', 'several rings', 'the first ring', 'the last ring', 'a ring in the middle')],
    *[f'pieces: {k}' for k in (1, 2, 3, 4, 5, '6 or more')], *[f'a flag of {flag} {word} a distance' for flag in (0, 1) for word in ('with', 'without')], 'a score that is looked at is the threshold',
    'a score that is looked at is just below the threshold', 'the flag comes from a score at the threshold', *[f'the flag comes from k = {k} alone' for k in range(3)],
    *[f'the flag comes from j = k + {k} alone' for k in range(2, 6)], 'the flag comes from the last piece alone', *[f'no flag, with a score that is reached by j {what}' for what in ('below k + 2', 'above k + 5')],
    'no score is looked at', 'the last piece has the highest score', *[f'`{one}` and `{two}` give two distances' for one, two in combinations(STARTS, 2)], 'the score: a half above 0 goes up',
    *[f'`best` takes k = {k}' for k in range(3)], 'of equal scores, the larger j is taken', 'of equal scores, the smaller k is taken', 'of equal scores, the smaller k is taken, and another has a larger j',
    'a lower score is reached too', 'another degree gives another answer']


# ------------------------------------------------ two columns that should agree

FIGURES = ('slope', 'offset', 'square', 'middle slope', 'middle offset', 'error', 'percent')


def make_cells(r, turn):
    style = turn % 9
    n = r.choice([1, 2, 2, 3, 3, 4, 5, 6, 7, 8, 12, 30])
    q = {'cell': draw(r, 1, 10**18, (100, 10_000, 20_000, 40_000)), 'least': r.choice([2, 2, 3, 3, 3, max(n, 2), max(n, 2), n + 1]), 'ratio': scale(r), 'area': scale(r)}
    pairs = [(r.randint(0, 12), r.randint(-6, 12)) for _ in range(n)]
    if style == 1:                                       # on a line
        slope, offset = r.choice([1, 2, -1, -3, 0]), r.choice([-5, -3, -2, -1, 0, 1, 3, 4])
        pairs = [(x, slope * x + offset) for x, _ in pairs]
        if chance(r, 80):
            q.update(ratio=(1, 2), area=(1, 2))
    elif style == 2:                                     # few values, so many ties
        pairs = [(r.randint(0, 2), r.randint(0, 3)) for _ in range(max(n, 3))]
    elif style == 3:                                     # all x equal, or all y, or both
        x, y = r.randint(0, 9), r.randint(0, 9)
        pairs = r.choice([[(x, v) for _, v in pairs], [(x, v) for _, v in pairs], [(u, y) for u, _ in pairs], [(u, y) for u, _ in pairs], [(x, y)] * max(n, 3), [(x, y)] * max(n, 3)])
        if len(pairs) > 1 and chance(r, 25):
            q['least'] = len(pairs) + 1
    elif style == 4:                                     # large numbers
        pairs = [(r.choice([-V, V, r.randint(-V, V)]), r.choice([-V, V, r.randint(-V, V)])) for _ in range(n)]
        if turn // 9 % 3 == 1:                           # slopes that are as close as can be
            pairs = [(-V, 0), (V, V), (V - 1, V - 1), (0, V // 2), (V, V - 1)][:r.randint(3, 5)]
        if turn // 9 % 3 == 2:                           # close slopes, whose order shows in the middle offset
            run = r.randint(10**6, 10**8)
            rise = r.randint(1, run - 1)
            far = 2 * V * rise // run + r.choice([0, 1])
            pairs = [(-V, -(far // 2)), (run - V, rise - far // 2), (V, far - far // 2)]
            q.update(least=3, area=(B, 1))
    elif style == 5:                                     # the square is a half, or 0
        pairs = [*zip(*r.choice([((0, 1, 1, 2), (0, 0, 2, 2)), ((0, 1, 2), (3, 5, 3)), ((0, 0, 1, 1), (2, 4, 4, 2)), ((0, 0, 1, 1), (0, 1, 1, 2)), *SQUARES]))]
        q.update(ratio=r.choice([(1, 1), (10**6, 1)]), least=r.choice([2, 3]))
    elif style == 6:
        q['least'] = r.choice([1000, 2, 3])
        pairs = [(x, x + r.choice([-2, -1, 0, 0, 1, 2, 3])) for x, _ in pairs]
    elif style == 7:                                     # error and percent on halves
        q.update(cell=r.choice([20_000, 40_000, 80_000]), area=(1, 1))
    elif style == 8 and n > 2:                           # half of the cells without a loss
        pairs = [pair if i % 2 else (0, 0) for i, pair in enumerate(pairs)] + [(0, 0)]
    r.shuffle(pairs)
    if n > 3 and chance(r, 20):
        pairs[0] = pairs[1]
    return {'pairs': pairs, **q}


def look_at_cells(tags, q, answer, way):
    pairs, n = q['pairs'], len(q['pairs'])
    tags.add(f'{n} pairs' if n < 4 else '4 pairs or more')
    for name, v, low, high in (('`cell`', q['cell'], 1, 10**18), ('`least`', q['least'], 2, 1000), ('a of `ratio`', q['ratio'][0], 1, B), ('b of `ratio`', q['ratio'][1], 1, B),
                               ('a of `area`', q['area'][0], 1, B), ('b of `area`', q['area'][1], 1, B)):
        ends(tags, name, v, low, high)
    for x, y in pairs:
        ends(tags, 'x', x, -V, V)
        ends(tags, 'y', y, -V, V)
        signs(tags, 'x - y', x - y)
    if n in (q['least'], q['least'] - 1):
        tags.add('as many pairs as `least`' if n == q['least'] else 'one pair less than `least`')
    all_x, all_y = len({x for x, _ in pairs}) == 1, len({y for _, y in pairs}) == 1
    reason = answer['slope'][1]
    tags.add(f'reason {reason}')
    if answer['square'][1] == 3:
        tags.add('reason 3')
    if reason == 1 and n > 1:
        for equal, name in ((all_x, 'x'), (all_y, 'y')):
            if equal:
                tags.add(f'reason 1, and all {name} equal')
    if reason == 2 and all_y:
        tags.add('reason 2, and all y equal')
    if len({*pairs}) < n:
        tags.add('a pair comes twice')
    tags.add('the median of an ' + ('even' if n % 2 == 0 else 'odd') + ' number of errors')
    for name in FIGURES:
        if not answer[name][1]:
            halves(tags, f'the {name}', way[name])
            if name in FIGURES[:2] + FIGURES[3:5]:
                signs(tags, f'the {name}', way[name])
    if way['error itself'] == 0:
        tags.add('the error is 0')
    if nearest(Fraction(10_000 * answer['error'][0] * q['area'][1], q['cell'] * q['area'][0])) != answer['percent'][0]:
        tags.add('the rounded error gives another percent')
    if reason:
        return
    if len({x for x, _ in pairs}) < n:
        tags.add('two pairs with one x, and a line')
    slopes = way['slopes']
    count = len(slopes) // 2
    tags.add('one slope' if count == 1 else 'an ' + ('even' if count % 2 == 0 else 'odd') + ' number of slopes')
    low, high = two_in_the_middle(slopes)
    if low != high:
        tags.add('the two slopes in the middle differ')
    in_order = sorted({*slopes})
    if any(two - one < 10**31 >> 60 for one, two in zip(in_order, in_order[1:])):
        tags.add('two slopes that differ by less than 2^-60')
    if 2 * len({*slopes}) < len(slopes):
        tags.add('equal slopes')
    if len({y for _, y in pairs}) < n:
        tags.add('two pairs with one y, and a line')
    if 'square itself' in way:
        square = way['square itself']
        tags.add('the square is ' + (str(square) if square in (0, 1) else 'in between'))
    m, middle_offset = way['middle offset by the middle of y - slope x']
    if middle([y - m * x for x, y in pairs]) != middle_offset:
        tags.add('the median of y - slope · x is another middle offset')
    rounded = Fraction(answer['middle slope'][0] * q['ratio'][1], q['ratio'][0])
    other = middle([y for _, y in pairs]) - rounded * middle([x for x, _ in pairs])
    if nearest(other * Fraction(*q['area'])) != answer['middle offset'][0]:
        tags.add('the rounded middle slope gives another middle offset')


CELLS_CASES = [
    *[f'{n} pairs' for n in range(1, 4)], '4 pairs or more', *both_ends('`cell`', 1, 10**18), *both_ends('`least`', 2, 1000), *[case for name in ('ratio', 'area') for part in 'ab' for case in both_ends(f'{part} of `{name}`', 1, B)],
    *both_ends('x', -V, V), *both_ends('y', -V, V), *all_signs('x - y'), 'as many pairs as `least`', 'one pair less than `least`', *[f'reason {k}' for k in range(4)], 'reason 1, and all x equal',
    'reason 1, and all y equal', 'reason 2, and all y equal', 'a pair comes twice', 'the median of an even number of errors', 'the median of an odd number of errors', *both_halves('the slope', 'the offset', 'the middle slope', 'the middle offset'),
    *[f'the {name}: a half above 0 goes up' for name in ('square', 'error', 'percent')], *all_signs('the slope', 'the offset', 'the middle slope', 'the middle offset'), 'the error is 0',
    'the rounded error gives another percent', 'two pairs with one x, and a line', 'two pairs with one y, and a line', 'one slope', 'an even number of slopes', 'an odd number of slopes', 'the two slopes in the middle differ', 'equal slopes', 'two slopes that differ by less than 2^-60',
    'the square is 0', 'the square is 1', 'the square is in between', 'the median of y - slope · x is another middle offset', 'the rounded middle slope gives another middle offset']


# ------------------------------------------------ faults

# A fault is (refusal, its name in the list of cases, change). `change` takes the generator, the
# question and a counter t, and may give the name of one more case.

def put(**arguments):
    return lambda r, q, t: q.update(arguments)


def beyond_ends(refusal, names, low, high):
    return [(refusal, f'{name} {v:,}', put(**{name: v})) for name in names for v in (low - 1, high + 1)]


def change_day(name, v):
    def change(r, q, t):
        q[name] = v
        if name == 'step' and t % 2 == 0:
            q['last'] = q['first'] = min(max(q['first'], 0), LAST)
            return '`S` is out of its range, and there is one date'
    return change


def first_too_large(r, q, t):
    q['first'] = LAST + 1
    q['last'] = LAST + 1 if t % 2 else LAST


def last_too_large(r, q, t):
    q['first'], q['last'] = LAST - 10, LAST + 1


def last_before_first(r, q, t):
    q['first'] = max(q['first'], 1)
    q['last'] = q['first'] - 1


def dates_401(r, q, t):
    q['step'] = 1 + t % 2
    q['first'] = min(q['first'], LAST - 802)
    q['last'] = q['first'] + 400 * q['step'] + t % 2


OUTSIDE = (LAST + 800) * DAY                             # a time in no window


def out_of_range(name, time, v, w):
    limits = ((-W, W), (-W, W)) if name == 'own' else ((-B, B), (0, 3))
    return not 0 <= time <= END or any(part is not M and not low <= part <= high for part, (low, high) in zip((v, w), limits))


def change_image(name, place, v, no_effect):
    """In one image of the list. By turns its partner is made missing, or it is put outside all
    windows. With a time out of range, by turns the image has nothing else."""
    def change(r, q, t):
        images = q[name] = list(q[name]) or [(0, 1, 1)]
        k = r.randrange(len(images))
        image = list(images[k])
        extra = None
        if out_of_range(name, *image):                   # an earlier fault stays as it is
            image[place] = v
            images[k] = tuple(image)
            return extra
        image[place] = v
        if place and t % 2 == 1:
            image[3 - place] = M
            extra = f'{no_effect} beside a missing part'
        if place and t % 2 == 0:
            image[0] = OUTSIDE
            extra = f'{no_effect} outside all windows'
        if not place and t % 2 == 0:
            image[1:] = [M, M]
            extra = f'{name}: a time out of range, and nothing else is there'
        images[k] = tuple(image)
        return extra
    return change


def lengthen(name, number, filler, other=None):
    """The list `name` gets this length. What is in it stays. `other` is emptied, but for what
    is out of a range."""
    def change(r, q, t):
        q[name] = list(q[name]) + [filler] * (number - len(q[name]))
        if other:
            q[other] = [image for image in q[other] if out_of_range(other, *image)]
    return change


FILLED_FAULTS = [
    ('Dates', '`A` -1', put(first=-1)), ('Dates', '`A` 84,006', first_too_large), ('Dates', '`B` 84,006', last_too_large), ('Dates', '`B` is `A` - 1', last_before_first),
    *[('Dates', f'`{name}` {v}', change_day(name, v)) for name, low in (('step', 0), ('length', 0), ('before', -1), ('after', -1)) for v in (low, 367)],
    ('Size', '401 dates', dates_401), ('Size', '10,001 own images and none of MODIS', lengthen('own', 10_001, (0, 1, 1), 'modis')),
    ('Size', '10,001 images of MODIS and no own', lengthen('modis', 10_001, (0, 1, 0), 'own')),
    *[('Time', f'{name}: {v:,}', change_image(name, 0, v, '')) for name in ('own', 'modis') for v in (-1, END + 1)],
    *[('Value', f'{part} {v:,}', change_image('own', place, v, 'a band out of range')) for place, part in ((1, 'p'), (2, 'q')) for v in (-W - 1, W + 1)],
    *[('Value', f'MODIS {v:,}', change_image('modis', 1, v, 'a value of MODIS out of range')) for v in (-B - 1, B + 1)],
    *[('Quality', f'a quality {v}', change_image('modis', 2, v, 'a quality out of range')) for v in (-1, 4)], *beyond_ends('Quality', ['fit_to'], 0, 3), *beyond_ends('Least', ['least'], 2, 400),
    *beyond_ends('Scale', 'ab', 1, B)]
FILLED_NO_EFFECT = ['`S` is out of its range, and there is one date', *[f'{name}: a time out of range, and nothing else is there' for name in ('own', 'modis')],
                    *[f'{what} {where}' for what in ('a band out of range', 'a value of MODIS out of range', 'a quality out of range') for where in ('beside a missing part', 'outside all windows')]]


def rings_of(number):
    """What is out of range stays."""
    def change(r, q, t):
        rings = q['rings']
        if len(rings) > number:
            rings = sorted(rings, key=lambda ring: ring is M or abs(ring) <= V)
        q['rings'] = (rings + [r.choice([M, 5])] * number)[:number]
    return change


def change_ring(v):
    def change(r, q, t):
        rings = q['rings'] = list(q['rings'])
        k = r.randrange(len(rings))
        if t % 3 == 1:
            rings[k - 1] = M
        if t % 3 == 2:
            rings[:] = [M] * len(rings)
        rings[k] = v
        if t % 3:
            return 'a ring out of range beside a missing one'
    return change


PROFILE_FAULTS = [
    ('Size', 'no ring', put(rings=[])), ('Size', '3 rings', rings_of(3)), ('Size', '65 rings', rings_of(65)), ('Value', f'a ring {-V - 1:,}', change_ring(-V - 1)), ('Value', f'a ring {V + 1:,}', change_ring(V + 1)),
    *beyond_ends('Threshold', ['threshold'], 1, V), *beyond_ends('Degree', ['degree'], 0, 12), *beyond_ends('Rings', ['inner'], 0, 10**6), *beyond_ends('Rings', ['apart'], 1, 10**6), *beyond_ends('Scale', 'ab', 1, B)]


def cells_1001(r, q, t):
    q['pairs'] = list(q['pairs']) + [(0, 0)] * (1001 - len(q['pairs']))


def change_cell(place, v):
    def change(r, q, t):
        pairs = q['pairs'] = list(q['pairs']) or [(1, 2)]
        k = r.randrange(len(pairs))
        pairs[k] = (v, pairs[k][1]) if place == 0 else (pairs[k][0], v)
    return change


def change_scale(name, place, v):
    def change(r, q, t):
        q[name] = (v, q[name][1]) if place == 0 else (q[name][0], v)
    return change


CELLS_FAULTS = [
    ('Size', 'no pair', put(pairs=[])), ('Size', '1,001 pairs', cells_1001), *[('Value', f'{name} {v:,}', change_cell(place, v)) for place, name in enumerate('xy') for v in (-V - 1, V + 1)],
    *beyond_ends('Area', ['cell'], 1, 10**18), *beyond_ends('Least', ['least'], 2, 1000),
    *[('Scale', f'{"ab"[place]} of `{name}` {v:,}', change_scale(name, place, v)) for name in ('ratio', 'area') for place in (0, 1) for v in (0, B + 1)]]
NOT_BEFORE = {'Value': ('no ring', 'no pair')}           # nothing of the list is left for the second fault


def vary_filled(r, q, t, p):
    """The words by turns, and lists that are empty."""
    q['end'], q['quality'], q['zero'] = ('whole', 'cut')[t % 2], ('median', 'worst')[t // 2 % 2], ('none', 'zero')[(t + p) % 2]
    q['fit_to'] = (t + p) % 4
    if (t + p) // 2 % 2:
        q['own'] = []
    if (t + p) // 2 % 4 > 1:
        q['modis'] = []


def name_filled(q):
    return [f'`{name}` is `{q[name]}`' for name in ('end', 'quality', 'zero')] + ['no own image'] * (not q['own']) + ['no image of MODIS'] * (not q['modis'])


def vary_profile(r, q, t, p):
    q['start'] = ('first', 'third', 'best')[(t + p) % 3]
    if t % 3 == 1:
        q['rings'] = [M] * len(q['rings'])
    if t % 3 == 2:
        q['rings'] = [*q['rings'][1:], M]


def name_profile(q):
    missing = q['rings'].count(M)
    return [f'`start` is `{q["start"]}`', *['a ring is missing'] * (missing > 0)]


def vary_cells(r, q, t, p):
    if t % 3 == 1:
        q['pairs'] = q['pairs'][:1]
    if t % 3 == 2:
        q['pairs'] = [(4, y) for _, y in q['pairs'] * 2]


def name_cells(q):
    n = len(q['pairs'])
    return ['fewer pairs than `least`'] * (0 < n < q['least']) + ['all x equal'] * (n > 1 and len({x for x, _ in q['pairs']}) == 1)


WORDS = ['`end` is `whole`', '`end` is `cut`', '`quality` is `median`', '`quality` is `worst`', '`zero` is `none`', '`zero` is `zero`', 'no own image', 'no image of MODIS']
KINDS = {                         # how to make one, its answer, how to look at it, its cases, its faults, the order of its refusals, how to vary a refused one, how to name that, the names
    'filled': (make_filled, expected_filled, look_at_filled, FILLED_CASES, FILLED_FAULTS, ('Dates', 'Size', 'Time', 'Value', 'Quality', 'Least', 'Scale'), vary_filled, name_filled,
               [*FILLED_NO_EFFECT, *[f'{name}, and {what}' for name in ('Dates', 'Size', 'Time', 'Value', 'Quality', 'Least', 'Scale') for what in WORDS]]),
    'profile': (make_profile, expected_profile, look_at_profile, PROFILE_CASES, PROFILE_FAULTS, ('Size', 'Value', 'Threshold', 'Degree', 'Rings', 'Scale'), vary_profile, name_profile,
                ['a ring out of range beside a missing one', *[f'{name}, and {what}' for name in ('Size', 'Value', 'Threshold', 'Degree', 'Rings', 'Scale')
                                                               for what in (*[f'`start` is `{start}`' for start in STARTS], 'a ring is missing')]]),
    'cells': (make_cells, expected_cells, look_at_cells, CELLS_CASES, CELLS_FAULTS, ('Size', 'Value', 'Area', 'Least', 'Scale'), vary_cells, name_cells,
              [f'{name}, and {what}' for name in ('Value', 'Area', 'Least', 'Scale') for what in ('fewer pairs than `least`', 'all x equal')])}


def spoilers(kind):
    """What is built in to be refused: each fault, and each two refusals at once. An entry is
    the refusal that is expected, its name in the list of cases, and the faults to choose from."""
    faults, order = KINDS[kind][4:6]
    plans = [(name, f'refused, {name}: {what}', [[f]]) for name, what, f in faults]
    for one, two in combinations(order, 2):
        chosen = [[(what, f) for other, what, f in faults if other == name] for name in (one, two)]
        chosen[0] = [each for each in chosen[0] if each[0] not in NOT_BEFORE.get(two, ())]
        plans.append((one, f'refused, {one} before {two}', [[f for _, f in some] for some in chosen]))
    return plans


def made(kind, seed, count):
    """Each question with the names of its cases and its answer, all from this file alone."""
    make, expected, look, _, _, _, vary, name_it, _ = KINDS[kind]
    plans = spoilers(kind)
    share = 21 * len(plans) / 2000
    turn = 0                                             # counts the questions without a fault
    for i in range(count):
        r = random.Random(f'{seed} {kind} {i}')
        k = int(i * share)
        spoiled = int((i + 1) * share) > k
        q = {'question': kind, **make(r, i if spoiled else turn)}
        if spoiled:
            t, p = divmod(k, len(plans))
            name, case, faults = plans[p]
            vary(r, q, t, p)
            tags = {case}
            for some in reversed(faults):                # the later refusal first, so that the earlier one stays
                tags.add(some[(t + p) % len(some)](r, q, t))
            tags.discard(None)
            if len(faults) == 2:                         # a name of a case is for the refusal that is given
                tags = {case}
            tags.update(f'{name}, and {what}' for what in name_it(q))
            yield q, tags, {'refused': name}
            continue
        turn += 1
        tags = set()
        found, way = expected(q)
        look(tags, q, found, way)
        yield q, tags, found


def questions(kind, seed, count, answer=None):
    """Each question with the answer of the function `answer` and the names of its cases."""
    if answer is None:
        from image_fits import answer
    for q, tags, _ in made(kind, seed, count):
        yield q, answer(q), tags


def large(kind):
    """A few questions with lists as long as they may be, each with its answer."""
    r = random.Random(f'large {kind}')
    if kind == 'filled':
        base = {'question': 'filled', 'step': 16, 'length': 16, 'before': 8, 'after': 8, 'least': 6, 'zero': 'zero', 'a': 10**6, 'b': 1}
        for end, quality, fit_to, first in (('cut', 'median', 1, 0), ('whole', 'worst', 3, LAST - 399 * 16)):
            span = [first * DAY, (first + 400 * 16) * DAY]
            own = [(min(r.randint(*span), END), r.randint(-W // 9, W), r.randint(-W // 9, W)) for _ in range(10_000)]
            modis = [(min(r.randint(*span), END), r.randint(-B, B), a_quality(r)) for _ in range(10_000)]
            own = [image for image in own if image[0] // DAY % 5] + [(0, M, M)] * sum(image[0] // DAY % 5 == 0 for image in own)
            q = {**base, 'end': end, 'quality': quality, 'fit_to': fit_to, 'first': first, 'last': first + 399 * 16, 'own': own, 'modis': modis}
            yield q, expected_filled(q)[0]
        q = {**base, 'end': 'whole', 'quality': 'median', 'first': 0, 'last': 399, 'step': 1, 'length': 1, 'before': 0, 'after': 1, 'least': 400, 'fit_to': 3,
             'own': [(d * DAY, r.randint(1, 9), r.randint(1, 9)) for d in range(400)] + [(400 * DAY, 1, 1)] * 9_600, 'modis': [(d * DAY, r.randint(-9, 9), 3) for d in range(400)]}
        yield q, expected_filled(q)[0]                   # 400 pairs, and `least` is 400
    elif kind == 'profile':
        for degree in (8, 12):
            for rings in ([V - r.randint(0, V // 10**6) - V // 64 * i for i in range(64)], [r.randint(-V, V) for _ in range(64)], [V if i < 32 else -V for i in range(64)]):
                q = {'question': 'profile', 'rings': rings, 'threshold': 1, 'degree': degree, 'start': 'best', 'inner': 10**6, 'apart': 10**6, 'a': B, 'b': 1}
                yield q, expected_profile(q)[0]
    elif kind == 'cells':
        for low, high in ((0, 9), (-V, V)):
            q = {'question': 'cells', 'pairs': [(r.randint(low, high), r.randint(low, high)) for _ in range(1000)], 'cell': 10**5, 'least': 1000, 'ratio': (B, 1), 'area': (1, 1)}
            yield q, expected_cells(q)[0]
    else:
        raise ValueError(kind)


def cases(kind):
    return [*KINDS[kind][3], *[plan[1] for plan in spoilers(kind)], *KINDS[kind][8]]


def main():
    from image_fits import answer
    arguments = [a for a in sys.argv[1:] if a != '--write']
    seed = arguments[0] if arguments else '1'
    count = int(arguments[1]) if len(arguments) > 1 else 2000
    few = []
    for kind in arguments[2:] or KINDS:
        seen = Counter()
        for i, (q, tags, expected) in enumerate(made(kind, seed, count)):
            got = answer(q)
            if '--write' in sys.argv:
                print(json.dumps([q, got]))
            elif got != expected:
                sys.exit(f'{kind} {i}: {q}\nhas the answer {got}, and here {expected}, {sorted(tags)}')
            seen.update(tags)
        if '--write' in sys.argv:
            continue
        print(f'\n{kind}, {count:,} questions')
        names = cases(kind)
        for name in names + sorted(set(seen) - set(names)):
            low = seen[name] * 2000 < 20 * count and name in names
            print(f'{seen[name]:6}  {name}' + ('  TOO FEW' if low else ''))
            if low:
                few.append(name)
    if few:
        sys.exit(f'{len(few)} cases occur too seldom')


if __name__ == '__main__':
    main()
