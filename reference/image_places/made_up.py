"""Made-up questions for rule_11.md, their answers worked out in another way, and what each question can find.

    made_up.py [SEED [COUNT [KIND]]] [--write | --cases]

KIND is one of KINDS below; without it all are made. A *slip* is a fault that changes the answer of a question, and a
*place* is where the pixel lies or what the block has. This file works out the answer once by the rule and once with
each slip. It ends with an error when a slip or a place is reached by fewer than 20 of 2,000 questions, or when
image_places.py gives another answer. README.md gives the form of a question.
"""
import json
import math
import random
import sys
from collections import Counter
from datetime import date
from decimal import Decimal, localcontext
from fractions import Fraction

DAY, LAST_DAY = 86_400_000, 84_005
EPOCH = date(1970, 1, 1).toordinal()
E6, E9, E18 = 10**6, 10**9, 10**18
HALF = Fraction(1, 2)
SLIP = [None]


def slip(name):
    """Whether this fault is to be made."""
    return SLIP[0] == name


# ================================================ the second way: windows and rounding

def rounded(v):
    """nearest(v)"""
    top, bottom = v.numerator, v.denominator
    if slip('a half goes down'):
        return -((bottom - 2 * top) // (2 * bottom))
    if slip('a half goes away from 0') and top < 0:
        return -((2 * -top + bottom) // (2 * bottom))
    if slip('cut off and not rounded'):
        return top // bottom
    return (2 * top + bottom) // (2 * bottom)


def day_of(year, month):
    return date(year + (month - 1) // 12, (month - 1) % 12 + 1, 1).toordinal() - EPOCH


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


# ================================================ the second way: the position and the four cells

DIGITS = 120
PI = []


def pi():
    """By the means of Gauss."""
    if not PI:
        with localcontext() as c:
            c.prec = DIGITS + 20
            a, b, t, p = Decimal(1), 1 / Decimal(2).sqrt(), Decimal('0.25'), 1
            for _ in range(9):
                a, b, t, p = (a + b) / 2, (a * b).sqrt(), t - p * ((a - b) / 2)**2, 2 * p
            PI.append((a + b)**2 / (4 * t))
    return PI[0]


def cosine(latitude):
    """With about 120 digits, as a fraction: 1 - cos of a small part of the angle, doubled again."""
    if latitude == 0:
        return Fraction(1)
    if abs(latitude) == 60:
        return HALF
    if slip('a cosine of 64 bits'):
        return Fraction(math.cos(math.radians(latitude)))
    with localcontext() as c:
        c.prec = DIGITS + 20
        halves = 20
        x = Decimal(latitude.numerator) * pi() / (180 * latitude.denominator) / 2**halves
        term, less_than_1, k = Decimal(1), Decimal(0), 0
        while abs(term) > Decimal(10)**-(DIGITS + 20):
            k += 2
            term = -term * x * x / (k * (k - 1))
            less_than_1 -= term
        for _ in range(halves):
            less_than_1 = 2 * less_than_1 * (2 - less_than_1)
        return Fraction(1 - less_than_1)


def degrees_of(position):
    """The centre of the pixel: the corner, and from there half a pixel."""
    if position['way'] == 'point':
        found = Fraction(position['x'], position['under']), Fraction(position['y'], position['under'])
    else:
        size = Fraction(position['size'], position['under'])
        column, row = position['column'], position['row']
        if slip('column and row exchanged'):
            column, row = row, column
        half = 0 if slip('the corner of the pixel') else size / 2
        x, y = Fraction(position['west'], position['under']) + column * size, Fraction(position['north'], position['under']) - row * size
        if slip('the rows go to the north'):
            y = Fraction(position['north'], position['under']) + row * size + size
        found = x + half, y - half
    if slip('longitude and latitude exchanged'):
        found = found[::-1]
    if slip('the west is the east'):
        found = abs(found[0]), found[1]
    if slip('the south is the north'):
        found = found[0], abs(found[1])
    return found


SIZES = {'degree': (360, 180, 1), 'quarter': (1_440, 600, 4), 'modis': (86_400, 43_200, 240)}


def place_in(grid, position):
    """Column and row counted between centres, as fractions. The column of `modis` has about 115 digits."""
    columns, rows, cells = SIZES[grid]
    longitude, latitude = degrees_of(position)
    x = longitude
    if grid == 'modis' and not slip('no cosine'):
        if slip('the cosine of the row of cells'):
            latitude_of_cosine = 90 - (math.floor((90 - latitude) * cells) + HALF) / cells
        else:
            latitude_of_cosine = latitude
        x *= cosine(latitude_of_cosine)
    C, L = (180 + x) * cells - HALF, (90 - latitude) * cells - HALF
    if slip('no half of a cell'):
        C, L = C + HALF, L + HALF
    if slip('the place in billionths'):
        C, L = (Fraction(math.floor(v)) + Fraction(rounded((v - math.floor(v)) * E9), E9) for v in (C, L))
    if slip('the place in millionths'):
        C, L = (Fraction(math.floor(v)) + Fraction(rounded((v - math.floor(v)) * E6), E6) for v in (C, L))
    if slip('a column of 64 bits'):
        C = Fraction(float(C))
    return C, L


def corners_of(C, L):
    """The four cells as (column, row, the part of the area opposite to it)."""
    down_to = (lambda v: int(v)) if slip('cut towards 0') else math.floor
    k, r = down_to(C), down_to(L)
    right, down = abs(C - k), L - r
    if slip('left and right exchanged'):
        right = 1 - right
    if slip('up and down exchanged'):
        down = 1 - down
    if slip('`right` and `down` exchanged'):
        right, down = down, right
    if slip('the mean of the four'):
        right = down = HALF
    return [(k + i, r + j, abs(1 - i - right) * abs(1 - j - down)) for j, i in ((1, 0), (1, 1), (0, 0), (0, 1))]


def places_in(block, corners, grid):
    """Where the numbers of the block have each corner, or None for *Cells*."""
    first, top, width, height = block
    where = {(first + i, top + j): j * width + i for j in range(height) for i in range(width)} if width * height < 100 else None
    if slip('the numbers column by column'):
        where = {(first + i, top + j): i * height + j for j in range(height) for i in range(width)}
    if slip('the numbers from the south'):
        where = {(first + i, top + j): (height - 1 - j) * width + i for j in range(height) for i in range(width)}
    found = []
    for column, row, weight in corners:
        if where is None:
            at = (row - top) * width + column - first if first <= column < first + width and top <= row < top + height else None
        else:
            at = where.get((column, row))
        if at is None and (weight > 0 or slip('a cell with the weight 0 is needed')) and not slip('a cell outside the block is missing'):
            return None
        found.append(at)
    return found


def between(numbers, corners, short):
    """The value at the pixel, from the four numbers and the cells of `corners_of`."""
    if slip('`short` the other way'):
        short = {'none': 'leave', 'leave': 'none'}[short]
    if slip('a missing cell is 0'):
        numbers = [v or 0 for v in numbers]
    if slip('the nearest cell'):
        return numbers[max(range(4), key=lambda i: corners[i][2])]
    if None not in numbers:
        right, down = corners[1][2] + corners[3][2], corners[0][2] + corners[1][2]
        low, high = numbers[0] + (numbers[1] - numbers[0]) * right, numbers[2] + (numbers[3] - numbers[2]) * right
        return high + (low - high) * down
    used = [(v, weight) for v, (_, _, weight) in zip(numbers, corners) if v is not None]
    if short == 'none' and any(v is None and (weight > 0 or slip('a missing cell with the weight 0 counts')) for v, (_, _, weight) in zip(numbers, corners)):
        return None
    area = sum(weight for _, weight in used)
    if not area:
        return None
    return sum(v * weight for v, weight in used) / (1 if slip('the weight of a missing cell stays in the sum') else area)


# ================================================ the second way: `pet of a month`

def month(q, window, images):
    """Section 5 of rule 1 for one window. The exact figure, the reason, n and the days."""
    by, least, what = q['by'], q['least'], q['what']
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
        return None, 2 if belong else 1, 0, 0
    days = sum(c for _, _, c in known)
    n = len(belong) if slip('images without a value are counted') else len(known)
    if days < least + slip('exactly `least` is too little') and (by == 'days' or slip('`least` with `start` too')) and not slip('no look at `least`'):
        return None, 3, n, days
    v = sum(v if slip('all days of an image count') else v * Fraction(c, s) for v, s, c in known)
    if (what == 'mean') != slip('`mean` and `total` exchanged'):
        if slip('the mean over 8 days for all images'):
            n = len(belong)
        over_days = by == 'days' and not slip('the mean over 8 days for each image') or slip('the mean over the days with `start`')
        v = Fraction(v) / (days if over_days else 8 * n)
    return Fraction(v) * q['a'] / q['b'], 0, n, days


def is_exact(position):
    longitude, latitude = degrees_of(position)
    return longitude == 0 or latitude == 0 or abs(latitude) == 60


def figure_of(v, exact):
    """nearest(v), or None when v has about 115 digits and is a half with all of them."""
    if v is not None and not exact and abs((v - HALF) - rounded(v - HALF)) < Fraction(1, 10**80):
        return None
    return None if v is None else rounded(v)


def pet_values(q, C, L):
    lo, hi = q['lo'], q['hi']
    late = slip('`valid` after the line')
    corners = corners_of(C, L)
    at = places_in(q['block'], corners, 'modis')
    if at is None:
        return None

    def valid(v):
        if v is None or late or slip('no `valid`'):
            return v
        return v if (lo < v < hi if slip('a number at `lo` or `hi` is missing') else lo <= v <= hi) else None

    cells = [(d, s, [None if i is None else valid(numbers[i]) for i in at]) for d, s, numbers in q['images']]
    if slip('the mean first and then the line'):
        return cells, corners
    values = []
    for d, s, numbers in cells:
        v = between(numbers, corners, q['short'])
        if v is not None and late and not lo <= v <= hi:
            v = None
        if v is not None and slip('the value at the pixel is rounded'):
            v = rounded(Fraction(v))
        if v is not None and slip('the value at the pixel is rounded to thousandths'):
            v = Fraction(rounded(Fraction(v) * 1000), 1000)
        values.append((d, s, v))
    return values, corners


def flat_figure(q, window, L):
    """The figure where the column has no say: the images with all their needed cells give the same sum at two other
    columns, and each image with a missing cell the same value. Else None."""
    if slip('each image has a column of its own'):
        return None
    k = math.floor(place_in('modis', q['position'])[0])
    found = [pet_values(q, k + right, L) for right in (Fraction(1, 3), Fraction(2, 5))]
    if None in found:
        return None                                     # by a slip only
    (one, corners), (other, _) = found
    at = places_in(q['block'], corners, 'modis')
    full = [all(weight == 0 or i is not None and numbers[i] is not None and q['lo'] <= numbers[i] <= q['hi'] for i, (_, _, weight) in zip(at, corners)) for _, _, numbers in q['images']]
    start, end = window
    if any(v != w and d < end and (d >= start or q['by'] == 'days' and d + s > start) for (d, s, v), (_, _, w), whole in zip(one, other, full) if not whole):
        return None
    sums = [month(q, window, [(d, s, v if whole or v is None else 0) for (d, s, v), whole in zip(values, full)])[0] for values in (one, other)]
    v = month(q, window, one)[0]
    return rounded(v) if v is not None and sums[0] == sums[1] else None


def answer_of_pet(q):
    C, L = place_in('modis', q['position'])
    got = pet_values(q, C, L)
    if got is None:
        return {'refused': 'Cells'}
    values, corners = got
    found = []
    exact = is_exact(q['position'])
    for window in windows_of(q['windows']):
        if slip('the mean first and then the line'):
            each = [month(q, window, [(d, s, numbers[i]) for d, s, numbers in values]) for i in range(4)]
            v = between([entry[0] for entry in each], corners, q['short'])
            best = max(each, key=lambda entry: entry[2])
            found.append([None, *best[1:]] if v is None else [rounded(Fraction(v)), 0, *best[2:]])
            continue
        v, reason, n, days = month(q, window, values)
        figure = figure_of(v, exact)
        if v is not None and figure is None:
            figure = flat_figure(q, window, L)
        found.append([figure, 5 if v is not None and figure is None else reason, n, days])
    return {'k': corners[0][0], 'r': corners[2][1], 'windows': found}


def may_be_undecided(q):
    """For each window whether another figure, or a whole number, lies within 10^-30 of the column."""
    windows = windows_of(q['windows'])
    if is_exact(q['position']):
        return [False] * len(windows)
    C, L = place_in('modis', q['position'])
    near = Fraction(1, 10**30)
    if abs(C - rounded(C)) <= near:
        return [True] * len(windows)
    (one, corners), (other, _) = (pet_values(q, C + side, L) for side in (-near, near))
    at = places_in(q['block'], corners, 'modis')
    full = [all(weight == 0 or i is not None and numbers[i] is not None and q['lo'] <= numbers[i] <= q['hi'] for i, (_, _, weight) in zip(at, corners)) for _, _, numbers in q['images']]
    found = []
    for window in windows:
        # a figure before rounding is a sum, so it is that of the full images and that of the others, each with 0 for the rest
        shared = [month(q, window, [(d, s, v if whole or v is None else 0) for (d, s, v), whole in zip(values, full)])[0] for values in (one, other)]
        if shared[0] is None:
            found.append(False)
            continue
        own = [month(q, window, [(d, s, None if v is None else 0 if whole else pick(v, w)) for (d, s, v), (_, _, w), whole in zip(one, other, full)])[0] for pick in (min, max)]
        found.append(rounded(min(shared) + own[0]) != rounded(max(shared) + own[1]))
    return found


# ================================================ the second way: the weather of a day

E15 = 10**15
WEIGHTS = {'code': {1: 64, 2: 128, 3: 191, 4: 255}, 'alike': {1: 1, 2: 1, 3: 1, 4: 1}}


def average(values):
    there = [v for v in values if v is not None]
    return Fraction(sum(there)) / len(there) if there else None


def has_cell(block, cells, column, row):
    """Whether all that the cell stands on is in the block."""
    first, top, width, height = block
    wide = 4 if cells == 'degree' else 1
    return first <= column * wide and (column + 1) * wide <= first + width and top <= row * wide and (row + 1) * wide <= top + height


def in_image(numbers, block, cells, parts, column, row):
    """The number of a cell in one image, by one sum over all of its numbers."""
    first, top, width, height = block

    def at(i, j):
        i, j = i - first, j - top
        if slip('the numbers column by column'):
            return numbers[i * height + j]
        if slip('the numbers from the south'):
            j = height - 1 - j
        return numbers[j * width + i] if 0 <= i < width and 0 <= j < height else None

    if cells == 'quarter':
        return at(column, row)
    if slip('`parts` the other way'):
        parts = {'code': 'alike', 'alike': 'code'}[parts]
    if slip('the first of the 16'):
        return at(4 * column, 4 * row)
    move = 1 if slip('the 16 cells begin one later') else 0
    those = {(i, j): at(4 * column + i + move, 4 * row + j) for j in range(4) for i in range(4)}
    if slip('a missing one of the 16 is 0'):
        those = {place: v or 0 for place, v in those.items()}
    if slip('a cell needs all 16') and None in those.values():
        return None
    group = (lambda i, j: j) if slip('each row of four is a group') else (lambda i, j: i) if slip('each column of four is a group') else (lambda i, j: (i // 2, j // 2))
    full = Counter(group(i, j) for (i, j), v in those.items() if v is not None)
    if slip('the mean of the four means'):
        return average([average([v for (i, j), v in those.items() if group(i, j) == g]) for g in full])
    if not full:
        return None
    if parts == 'code':
        weight = dict(WEIGHTS['code'])
        weight.update({3: 192} if slip('192 for 191') else {4: 256} if slip('256 for 255') else {1: 63} if slip('63 for 64') else {2: 127} if slip('127 for 128') else {})
        share = {g: Fraction(weight[n], n) for g, n in full.items()}
    else:
        share = {g: 1 for g in full}
    there = [(v, share[group(i, j)]) for (i, j), v in those.items() if v is not None]
    return sum(v * w for v, w in there) / Fraction(sum(w for _, w in there))


def of_the_day(q, time):
    """The images of the 24 hours."""
    if slip('the weather of the calendar day'):
        return [(t, each) for t, each in q['weather'] if t // DAY == time // DAY]
    if slip('all weather images'):
        return q['weather']
    found = [(t, each) for t, each in q['weather'] if (-DAY < 2 * (t - time) if slip('12 h before is too early') else -DAY <= 2 * (t - time)) and (2 * (t - time) <= DAY if slip('12 h after is in time') else 2 * (t - time) < DAY)]
    if slip('the nearest weather image') and found:
        return [min(found, key=lambda one: (abs(one[0] - time), one[0]))]
    if slip('the last weather image is left out'):
        return found[:-1]
    return found


def quantities_at(q, time, position):
    """'Cells', None without an image, or the 17 quantities."""
    block, cells, parts, short = q['block'], q['cells'], q['parts'], q['short']
    if slip('`degree` and `quarter` exchanged'):
        cells = {'degree': 'quarter', 'quarter': 'degree'}[cells]
    corners = corners_of(*place_in(cells, position))
    for column, row, weight in corners:
        if (weight > 0 or slip('a cell with the weight 0 is needed')) and not has_cell(block, cells, column, row) and not slip('a cell outside the block is missing'):
            return 'Cells'
    images = of_the_day(q, time)
    if not images:
        return None
    first, top, width, height = block
    found, known = [], {}
    for k in range(17):
        key = tuple(id(each[k]) for _, each in images), slip('`none` is not asked for the last quantity') and k == 16
        if key not in known and all(each[k] == [each[k][0]] * len(each[k]) and each[k][0] is not None for _, each in images) and not slip('a cell outside the block is missing'):
            known[key] = average([each[k][0] for _, each in images])
        if key not in known:
            of_images = []
            for _, each in images:
                of_images.append([in_image(each[k], block, cells, parts, column, row) if weight > 0 or has_cell(block, cells, column, row) else None for column, row, weight in corners])
            if slip('the mean over the images before the groups') and cells == 'degree':
                middle = [average([each[k][i] for _, each in images]) for i in range(width * height)]
                of_images = [[in_image(middle, block, cells, parts, column, row) if weight > 0 or has_cell(block, cells, column, row) else None for column, row, weight in corners]]
            own = 'leave' if key[1] else short
            if slip('the line for each image and then the mean'):
                v = average([between(numbers, corners, own) for numbers in of_images])
            else:
                if slip('a cell needs a number in each image'):
                    numbers = [None if None in values else average(values) for values in zip(*of_images)]
                else:
                    numbers = [average(values) for values in zip(*of_images)]
                used = corners
                if slip('a cell counts by how many of its 16 are there') and cells == 'degree':
                    there = [sum(images[0][1][k][(4 * row + j - top) * width + 4 * column + i - first] is not None for i in range(4) for j in range(4)) if has_cell(block, cells, column, row) else 0 for column, row, _ in corners]
                    used = [(column, row, weight * n) for (column, row, weight), n in zip(corners, there)]
                    v = None if own == 'none' and any(v is None and weight for v, (_, _, weight) in zip(numbers, corners)) else sum((v or 0) * w for v, (_, _, w) in zip(numbers, used)) / sum(w for _, _, w in used) if any(w for _, _, w in used) else None
                else:
                    v = between(numbers, used, own)
            if v is not None and slip('a quantity is rounded to billionths'):
                v = rounded(Fraction(v))
            known[key] = v
        found.append(known[key])
    return found


# ================================================ the second way: the trees

NAMES = ('MSAVI NDMI NDVI NDWI SAVI NDBI NDIIB7 Albedo LST Rainf_tavg RootMoist_inst SoilMoi0_10cm_inst CanopInt_inst AvgSurfT_inst Qair_f_inst Wind_f_inst Psurf_f_inst SoilTMP0_10cm_inst '
         'Qsb_acc Swnet_tavg Lwnet_tavg Qg_tavg Qh_tavg Qle_tavg SWdown_f_tavg Tair_f_inst').split()


def features_of(pixel, quantities):
    """The 26 features. Feature 0 has a root and stays open."""
    b1, b2, b3, b4, b5, b6, b7, t = map(Fraction, pixel)

    def ratio(u, v):
        return 1 - 2 * v / (u + v) if u + v else Fraction(0)

    return [None, ratio(b5, b6), ratio(b5, b4), ratio(b3, b5), Fraction(3, 2) * (b5 - b4) / (b5 + b4 + HALF), ratio(b6, b5), ratio(b5, b7),
            (356 * b1 + 130 * b2 + 373 * b3 + 85 * b4 + 72 * b5 - 18) / 1016, Fraction(341_802, 10**8) * t + 149] + [Fraction(v) / E9 for v in quantities]


def is_at_most(feature, limit, features, pixel):
    if feature:
        if slip('a feature of 64 bits'):
            return float(features[feature]) <= limit / E9
        return features[feature] * E9 < limit if slip('a pixel at the limit goes to the second node') else features[feature] * E9 <= limit
    with localcontext() as c:
        c.prec = 120
        b4, b5 = pixel[3], pixel[4]
        return (2 * b5 + 1 - Decimal((2 * b5 + 1)**2 - 8 * (b5 - b4)).sqrt()) / 2 - Decimal(limit) / E9 < Decimal(10)**-60


def leaf_of(tree, features, pixel):
    """The leaf from which each question on the way back to node 0 was answered in this way."""
    above = {to: (i, k == 2) for i, node in enumerate(tree) if len(node) == 4 for k, to in ((2, node[2]), (3, node[3]))}
    found = []
    for i, node in enumerate(tree):
        if len(node) == 1:
            at = i
            while at and is_at_most(*tree[above[at][0]][:2], features, pixel) == above[at][1]:
                at = above[at][0]
            if at == 0:
                found.append(node[0])
    assert len(found) == 1
    return found[0]


def nodes_of(text):
    """The nodes of a text that is known to be right: by the numbers of its lines."""
    rows = {}
    for line in text.splitlines():
        words = line.split()
        rows[int(words[0][:-1])] = words[1:]
    place = {k: i for i, k in enumerate(rows)}
    found = []
    for k, words in rows.items():
        if words[-1] == '*':
            found.append([int(Decimal(words[-3] if k == 1 else words[-2]) * E6)])
        else:
            name, _, limit = rows[2 * k][:3]
            found.append([NAMES.index(name), int(Decimal(limit) * E9), place[2 * k], place[2 * k + 1]])
    return found


def mean_of_trees(trees, pixel, quantities):
    trees = [nodes_of(tree) if type(tree) is str else tree for tree in trees]
    features = features_of(pixel, quantities)
    numbers = [leaf_of(tree, features, pixel) for tree in (trees[:1] if slip('only the first tree') else trees)]
    return Fraction(sum(numbers), 1 if slip('the sum of the trees') else len(numbers))


# ================================================ the second way: the zone

def cross(p, q):
    return p[0] * q[1] - p[1] * q[0]


def have_common(p, q, s, t):
    """Two edges have a point in common when 0 is in the hull of the four differences of their ends: at one of them,
    on a line between two, or in a triangle of three."""
    if max(p[0], q[0]) < min(s[0], t[0]) or max(s[0], t[0]) < min(p[0], q[0]) or max(p[1], q[1]) < min(s[1], t[1]) or max(s[1], t[1]) < min(p[1], q[1]):
        return False
    four = [(a[0] - b[0], a[1] - b[1]) for a in (p, q) for b in (s, t)]
    if slip('a corner on a side does not count') and any(cross(a, b) == 0 and a[0] * b[0] + a[1] * b[1] <= 0 for i, a in enumerate(four) for b in four[i:]):
        return False
    if slip('a corner in common does not count') and (0, 0) in four:
        return False
    for i, a in enumerate(four):
        if a == (0, 0):
            return True
        for j in range(i):
            b = four[j]
            if cross(a, b) == 0 and a[0] * b[0] + a[1] * b[1] <= 0:
                return True
            for c in four[:j]:
                turns = cross(a, b), cross(b, c), cross(c, a)
                if min(turns) > 0 or max(turns) < 0:
                    return True
    return False


def parts_of(outline):
    if slip('only the first part'):
        return outline[:1]
    if slip('a hole counts as land'):
        return [[ring] for part in outline for ring in part[:1]]
    if slip('a hole is a part of its own'):
        return [[ring] for part in outline for ring in part]
    if slip('a line without an area is left out'):
        return [[ring for ring in part if len(set(map(tuple, ring))) > 2] for part in outline]
    return outline


def lies_in(at, outline):
    """For a point on no edge: by the edges north of it."""
    x, y = at
    odd = [0]
    for part in outline:
        crossed = 0
        for ring in part:
            for (x1, y1), (x2, y2) in zip(ring, ring[1:] + ring[:1]):
                if x1 > x2:
                    x1, y1, x2, y2 = x2, y2, x1, y1
                if x1 <= x < x2 and (y1 - y) * (x2 - x1) + (y2 - y1) * (x - x1) > 0:
                    crossed += 1
        odd.append(crossed % 2)
    return sum(odd) % 2 == 1 if slip('in an odd number of parts') else max(odd) == 1


def touches(one, other):
    one, other = ([[[tuple(corner) for corner in ring] for ring in part] for part in parts_of(outline)] for outline in (one, other))
    corners, others = ([corner for part in outline for ring in part for corner in ring] for outline in (one, other))
    if not corners or not others:
        return False
    if slip('the rectangles around them'):
        return all(max(c[i] for c in corners) >= min(c[i] for c in others) and max(c[i] for c in others) >= min(c[i] for c in corners) for i in (0, 1))
    sides, other_sides = ([(p, q) for part in outline for ring in part for p, q in (zip(ring, ring[1:]) if slip('the last side of a ring is left out') and len(ring) > 1 else zip(ring, ring[1:] + ring[:1]))] for outline in (one, other))
    if not slip('only corners in the other') and any(have_common(*side, *other_side) for side in sides for other_side in other_sides):
        return True
    if slip('only sides'):
        return False
    return not slip('the zone in the area does not count') and any(lies_in(corner, one) for corner in others) or not slip('the area in the zone does not count') and any(lies_in(corner, other) for corner in corners)


def zone_of(area, zones):
    if slip('the last zone'):
        zones = zones[::-1]
    if slip('the smallest number'):
        zones = sorted(zones)
    if slip('the largest number'):
        zones = sorted(zones)[::-1]
    for number, outline in zones:
        if touches(area, outline):
            return number
    return None


# ================================================ the second way: a day and a month

def answer_of_day(q):
    quantities = quantities_at(q, q['time'], q['position'])
    if quantities == 'Cells':
        return {'refused': 'Cells'}
    forests, pixel = dict(q['forests']), q['pixel']
    zone = zone_of(q['area'], [each for each in q['zones'] if each[0] in forests] if slip('the first zone with a forest') else q['zones'])
    asked = {node[0] - 9 for tree in forests.get(zone, []) for node in (nodes_of(tree) if type(tree) is str else tree) if len(node) == 4}
    if slip('a missing band is 0'):
        pixel = [v or 0 for v in pixel]
    if slip('only a quantity that is asked for has to be there') and quantities:
        quantities = [0 if v is None and k not in asked else v for k, v in enumerate(quantities)]
    holds = {1: zone is None, 2: zone is not None and zone not in forests, 3: None in pixel, 4: quantities is None, 5: quantities is not None and None in quantities}
    order = [1, 2, 3, 4, 5]
    for one, other, name in ((0, 2, 'reason 3 before 1 and 2'), (2, 3, 'reason 4 before 3')):
        if slip(name):
            order.insert(one, order.pop(other))
    for reason in order:
        if holds[reason]:
            return {'figure': None, 'reason': reason, 'zone': zone}
    return {'figure': rounded(mean_of_trees(forests[zone], pixel, quantities) * q['a'] / q['b']), 'reason': 0, 'zone': zone}


def answer_of_month(q):
    values, positions = [], [position for _, _, position in q['scenes']]
    for time, pixel, position in q['scenes']:
        quantities = quantities_at(q, time, positions[0] if slip('the place of the first scene for all') else position)
        if quantities == 'Cells':
            return {'refused': 'Cells'}
        known = quantities is not None and None not in quantities and None not in pixel
        values.append((time, mean_of_trees(q['trees'], pixel, quantities) if known else None))
    found = []
    for start, end in windows_of(q['windows']):
        inside = [v for time, v in values if start <= time // DAY < end]
        there = [v for v in inside if v is not None]
        v = sum(there) / Fraction(len(inside) if slip('the mean over all scenes') else len(there)) * q['a'] / q['b'] if there else None
        found.append([None if v is None else rounded(v), 0 if there else 2 if inside else 1, len(inside), len(there)])
    return {'windows': found}


# ================================================ the slips that questions have to find

ROUNDING = ['a half goes down', 'a half goes away from 0', 'cut off and not rounded']
WINDOWS = ['`whole` for `cut`', '`cut` for `fit`']
POSITION = ['the corner of the pixel', 'column and row exchanged', 'the rows go to the north', 'longitude and latitude exchanged', 'the west is the east', 'the south is the north']
CELLS = ['no half of a cell', 'the place in billionths', 'the place in millionths', 'cut towards 0', 'left and right exchanged', 'up and down exchanged', '`right` and `down` exchanged', 'the mean of the four', 'the nearest cell',
         'the numbers column by column', 'the numbers from the south', 'a cell with the weight 0 is needed', 'a cell outside the block is missing',
         '`short` the other way', 'a missing cell is 0', 'a missing cell with the weight 0 counts', 'the weight of a missing cell stays in the sum']
WEATHER = ['`degree` and `quarter` exchanged', '`parts` the other way', 'the first of the 16', 'the 16 cells begin one later', 'a missing one of the 16 is 0', 'a cell needs all 16', 'each row of four is a group', 'each column of four is a group',
           'the mean of the four means', '192 for 191', '256 for 255', '63 for 64', '127 for 128', 'a cell counts by how many of its 16 are there', 'the mean over the images before the groups', 'a cell needs a number in each image', 'the line for each image and then the mean',
           'a quantity is rounded to billionths', '12 h before is too early', '12 h after is in time', 'the weather of the calendar day', 'all weather images', 'the nearest weather image', 'the last weather image is left out', '`none` is not asked for the last quantity']
TREES = ['a feature of 64 bits', 'a pixel at the limit goes to the second node', 'only the first tree', 'the sum of the trees']
OF_DAY = ROUNDING[::2] + POSITION + CELLS + WEATHER + TREES + ['a missing band is 0', 'only a quantity that is asked for has to be there']
SLIPS = {
    'day': OF_DAY + ['reason 3 before 1 and 2', 'reason 4 before 3', 'the last zone', 'the first zone with a forest'],
    'month': WINDOWS + [name for name in OF_DAY if name not in ('a missing band is 0', 'only a quantity that is asked for has to be there')] + ['the place of the first scene for all', 'the mean over all scenes'],
    'zone': ['the last zone', 'the smallest number', 'the largest number', 'the first zone with a forest', 'the rectangles around them', 'a corner on a side does not count', 'a corner in common does not count', 'only corners in the other', 'only sides',
             'the zone in the area does not count', 'the area in the zone does not count', 'only the first part', 'a hole counts as land', 'a hole is a part of its own', 'a line without an area is left out', 'in an odd number of parts', 'the last side of a ring is left out'],
    'pet': ROUNDING + WINDOWS + POSITION + CELLS + ['no cosine', 'the cosine of the row of cells', 'a cosine of 64 bits', 'a column of 64 bits',
                                                    'a window with the day of its end', '`start` and `days` exchanged', 'images without a value are counted', 'exactly `least` is too little', '`least` with `start` too', 'no look at `least`',
                                                    'all days of an image count', '`mean` and `total` exchanged', 'the mean over the days with `start`', 'the mean over 8 days for each image', 'the mean over 8 days for all images', 'a number at `lo` or `hi` is missing',
                                                    '`valid` after the line', 'no `valid`', 'the mean first and then the line', 'the value at the pixel is rounded', 'the value at the pixel is rounded to thousandths'],
}


# ================================================ where the pixel lies, and what the block has

def places_of(q, grid, position=None):
    """The names of all places that this question reaches."""
    position, block = position or q['position'], q['block']
    longitude, latitude = degrees_of(position)
    C, L = place_in(grid, position)
    corners = corners_of(C, L)
    needed = [(column, row) for column, row, weight in corners if weight > 0]
    east, west = max(column for column, _ in needed), min(column for column, _ in needed)
    north, south = min(row for _, row in needed), max(row for _, row in needed)
    outside = [cell for cell in needed if not has_cell(block, grid, *cell)]
    columns, rows, _ = SIZES[grid]
    wide = 4 if grid == 'degree' else 1
    if grid == 'degree':
        rows = 150                          # GLDAS ends at 60 degrees south
    away = abs(C - rounded(C))
    yield f"`{position['way']}`"
    yield 'west of the meridian' if longitude < 0 else 'on the meridian' if longitude == 0 else 'east of the meridian'
    yield 'south of the equator' if latitude < 0 else 'on the equator' if latitude == 0 else 'north of the equator'
    if abs(latitude) == 60:
        yield 'latitude 60' if latitude > 0 else 'latitude -60'
    if abs(longitude) == 180:
        yield 'longitude 180 or -180'
    if 0 < away < Fraction(1, 10**9):
        side = 'above' if C > rounded(C) else 'below'
        yield f'a column less than 10^-9 {side} a whole number'
        if away < Fraction(1, 10**18):
            yield f'a column less than 10^-18 {side} a whole number'
    if away == 0:
        yield 'a column that is a whole number'
    if L == rounded(L):
        yield 'a row that is a whole number'
    if away == 0 and L == rounded(L):
        yield 'the centre of a cell'
    if west < 0 or east >= columns or south >= rows:
        yield 'a needed cell outside the grid'
    if not outside:
        yield 'a block with all needed cells'
        if block == [west * wide, north * wide, (east - west + 1) * wide, (south - north + 1) * wide]:
            yield 'a block that just holds the needed cells'
        if len(needed) < 4 and block[2] * block[3] < 4 * wide * wide:
            yield 'a block without the cells of weight 0'
    elif len(outside) < len(needed):
        for name, (column, row, weight) in zip(('lower left', 'lower right', 'upper left', 'upper right'), corners):
            if (column, row) in outside and 0 <= column < columns and 0 <= row < rows:
                yield f'a block without the {name} cell'


CORNERS = ('lower left', 'lower right', 'upper left', 'upper right')
PLACES = ['`point`', '`grid`', 'west of the meridian', 'on the meridian', 'east of the meridian', 'south of the equator', 'on the equator', 'north of the equator', 'latitude 60', 'latitude -60', 'longitude 180 or -180',
          'a column that is a whole number', 'a row that is a whole number', 'the centre of a cell', 'a needed cell outside the grid', 'a block with all needed cells', 'a block that just holds the needed cells', 'a block without the cells of weight 0'] + [f'a block without the {name} cell' for name in CORNERS]
NEAR = [f'a column less than 10^-{n} {side} a whole number' for n in (9, 18) for side in ('above', 'below')]
MISSING = [f'the {name} cell alone is missing in an image' for name in CORNERS]


def places_of_pet(q):
    yield from places_of(q, 'modis')
    C, L = place_in('modis', q['position'])
    corners = corners_of(C, L)
    at = places_in(q['block'], corners, 'modis')
    if at is None:
        return
    rows = [[i is not None and numbers[i] is not None and q['lo'] <= numbers[i] <= q['hi'] for i in at] for _, _, numbers in q['images']]
    if all(weight > 0 for _, _, weight in corners):
        for i, name in enumerate(CORNERS):
            if any(not row[i] and sum(row) == 3 for row in rows):
                yield MISSING[i]
    if len(rows) >= 20 and sum(map(any, rows)) * 4 <= len(rows):
        yield '20 images or more, at most a quarter of them known'


# ================================================ questions with an answer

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


def best_fractions(v, largest):
    """The fractions of the chain of v whose bottom is at most `largest`. Each is nearer than the one before, on the other side."""
    found, (p, q), (s, t), rest = [], (1, 0), (0, 1), v
    while True:
        whole = math.floor(rest)
        (p, q), (s, t) = (whole * p + s, whole * q + t), (p, q)
        if q > largest:
            return found
        found.append(Fraction(p, q))
        if rest == whole:
            return found
        rest = 1 / (rest - whole)


def as_position(r, longitude, latitude, form=None):
    """This point in one of the two forms, exactly."""
    under = math.lcm(longitude.denominator, latitude.denominator)
    more = r.choice([1, 1, 2, 7]) if under < 10**17 else 1
    under *= more
    x, y = int(longitude * under), int(latitude * under)
    if (form or r.choice(['point', 'grid'])) == 'point' or under * 2 > E18:
        return {'way': 'point', 'x': x, 'y': y, 'under': under}
    half, column, row = r.choice([1, 1, 3, 10, max(1, under // 7000)]), r.choice([0, 1, r.randrange(100), 10**7, r.randrange(10**7)]), r.choice([0, 1, r.randrange(100), 10**7, r.randrange(10**7)])
    if r.random() < 0.3:                                    # an odd size, so that the centre lies between two units
        return {'way': 'grid', 'west': 2 * x - (2 * column + 1) * half, 'north': 2 * y + (2 * row + 1) * half, 'size': 2 * half, 'under': 2 * under, 'column': column, 'row': row}
    return {'way': 'grid', 'west': x - (2 * column + 1) * half, 'north': y + (2 * row + 1) * half, 'size': 2 * half, 'under': under, 'column': column, 'row': row}


def simple_grid(r, longitude, latitude):
    """A grid with pixels of one unit, whose centre is near this point."""
    under = r.choice([4, 3600, 3711, 12_000, 10**5])
    column, row = r.randrange(3000), r.randrange(3000)
    return {'way': 'grid', 'west': math.floor(longitude * under) - column, 'north': math.ceil(latitude * under) + row, 'size': 1, 'under': under, 'column': column, 'row': row}


def some_position(r, grid):
    columns, rows, cells = SIZES[grid]
    how = r.random()
    longitude = Fraction(r.choice([r.randrange(68_000, 98_000), r.randrange(68_000, 98_000), r.randrange(-179_000, 179_000)]), r.choice([1000, 1000, 1024, 1017]))
    latitude = Fraction(r.choice([r.randrange(6_000, 38_000), r.randrange(6_000, 38_000), r.randrange(-59_000, 59_000)]), 1000)
    longitude = max(Fraction(-179), min(Fraction(179), longitude))
    if how < 0.10:
        longitude = Fraction(0)
    elif how < 0.24:
        latitude = Fraction(0)
    elif how < 0.36:
        latitude = Fraction(r.choice([60, 60, -60]))
    if how < 0.42 and r.random() < 0.6 or r.random() < 0.08:    # a row that is a whole number
        if abs(latitude) != 60 and latitude != 0:
            latitude = 90 - Fraction(2 * r.randrange(rows // 5, rows // 5 * 4) + 1, 2 * cells)
    if 0.10 <= how < 0.36 and r.random() < 0.5 and longitude != 0:    # a column that is one
        part = 1 if latitude == 0 or grid != 'modis' else HALF
        longitude = Fraction(2 * r.randrange(-60 * cells, 60 * cells) + 1, 2 * cells) / part
        if grid != 'modis' and r.random() < 0.35:
            latitude = 90 - Fraction(2 * r.randrange(rows // 5, rows // 5 * 4) + 1, 2 * cells)
    elif 0.42 <= how < 0.62:                                    # a column beside one
        whole = math.floor((180 + longitude * (cosine(latitude) if grid == 'modis' else 1)) * cells)
        aim = (Fraction(2 * whole + 1, 2 * cells) - 180) / (cosine(latitude) if grid == 'modis' else 1)
        if grid != 'modis':
            longitude = aim + Fraction(r.choice([-1, 1]), 10**r.choice([10, 12, 17]))
        elif r.random() < 0.5:
            near = [v for v in best_fractions(aim, 10**14 // 1000 * 7) if v.denominator > 10**9 // 2]
            longitude = r.choice(near) if near else longitude
        else:
            under = 10**r.choice([12, 13, 15])
            longitude = Fraction(math.floor(aim * under) + r.choice([0, 1]), under)
    elif 0.62 <= how < 0.71:                                    # the edges of the grid
        longitude = r.choice([Fraction(180), *[Fraction(-180)] * 4, Fraction(1, 5 * cells) - 180, 180 - Fraction(1, 2 * cells), Fraction(1, 2 * cells) - 180, 180 - Fraction(1, 3 * cells), Fraction(1, 3 * cells) - 180])
        latitude = r.choice([Fraction(0), latitude])
    elif how >= 0.8:
        return simple_grid(r, longitude, latitude)
    return as_position(r, longitude, latitude)


def some_block(r, corners, grid, wide=1):
    """Mostly one that holds the needed cells, and sometimes one that lacks a cell. It lies in the grid. Each cell stands on `wide` by `wide` of the grid."""
    columns, rows, _ = SIZES[grid]
    needed = [(column, row) for column, row, weight in corners if weight > 0]
    west, east = min(column for column, _ in needed), max(column for column, _ in needed)
    north, south = min(row for _, row in needed), max(row for _, row in needed)
    west, north, east, south = west * wide, north * wide, (east + 1) * wide - 1, (south + 1) * wide - 1
    how = r.random()
    if how < 0.55:
        west, north, east, south = west - r.choice([0, 1, 2]), north - r.choice([0, 1]), east + r.choice([0, 1, 2]), south + r.choice([0, 0, 1, 2])
    elif how > 0.92:                                            # one side, or two, without a cell
        side = r.randrange(6)
        west, east = (west + 1, east + 1) if side in (0, 4) else (west - 1, east - 1) if side in (1, 5) else (west, east)
        north, south = (north + 1, south + 1) if side in (2, 4, 5) else (north - 1, south - 1) if side == 3 else (north, south)
    west, north, east, south = max(0, west), max(0, north), min(columns - 1, east), min(rows - 1, south)
    west, north = min(west, columns - 1), min(north, rows - 1)
    if west == 0 and corners[0][0] < 0:
        east = r.choice([0, 1, 1, 2]) * wide + wide - 1
    return [west, north, max(1, east - west + 1), max(1, south - north + 1)]


def some_pet(r, full=False):
    windows = some_windows(r)
    found = windows_of(windows) or [(5, 40)]
    if r.random() < 0.6:
        start = r.randrange(16, 80_000)
        found = [(start, start + r.choice([8, 16, 31]))]
        windows = {'way': 'one', 'from': start, 'to': found[0][1]}
    position = some_position(r, 'modis')
    corners = corners_of(*place_in('modis', position))
    while full and corners[1][0] >= 86_400 or full and corners[0][0] < 0:
        position = some_position(r, 'modis')
        corners = corners_of(*place_in('modis', position))
    block = some_block(r, corners, 'modis')
    while full and places_in(block, corners, 'modis') is None:
        block = some_block(r, corners, 'modis')
    first, top, width, height = block
    at = [(row - top) * width + column - first for column, row, _ in corners if first <= column < first + width and top <= row < top + height]
    lo, hi = r.choice([(0, 32_700), (0, 30), (5, 30), (-10, 10)])
    day, images = max(0, found[0][0] - r.choice([0, 0, 4, 8, 3])), []
    many = r.random() < 0.05 and not full
    if many:
        start = r.randrange(16, 80_000)
        found = [(start, start + 366)]
        windows, day = {'way': 'one', 'from': start, 'to': start + 366}, start - 3
    for _ in range(r.randint(20, 60) if many else max(full, r.randint(0, 5))):
        s = r.choice([8, 8, 8, 5, 6, 1])
        numbers = [r.choice([None, lo, hi, hi + 1, lo - 1] + [r.randint(lo, min(hi, 40)) for _ in range(12)]) for _ in range(width * height)]
        if at and r.random() < 0.35:
            numbers[r.choice(at)] = r.choice([None, hi + 5])
        if many and r.random() < 0.9:
            numbers = [None] * (width * height)
        images.append([day, s, numbers])
        day += s + r.choice([0, 0, 0, 2, 8])
        if r.random() < 0.15:
            day = max(day, found[-1][1] - r.choice([0, 1, 3]))
    q = {'question': 'pet of a month', 'windows': windows, 'position': position, 'block': block, 'images': images, 'lo': lo, 'hi': hi, 'short': r.choice(['none', 'leave', 'leave']), 'by': r.choice(['start', 'days', 'days']),
         'what': r.choice(['mean', 'total']), 'least': r.choice([1, 1, 4, 5, 8, 8, 13, 16, 31]), 'a': r.choice([1, 1, 2, 8, 100, E6, E9]), 'b': r.choice([1, 1, 2, 3])}
    if many and r.random() < 0.7:
        q.update(by='start', what='mean')
    if r.random() < 0.45 and is_exact(position) and not full:      # numbers whose figure is often a half
        q.update(images=[[found[0][0], 8, [r.randint(-6, 3) for _ in range(width * height)]]], lo=-10, hi=10, by='start', what='total', a=1, b=r.choice([1, 2]))
    return q


# ------------------------------------------------ the weather

def number_text(v, places):
    whole, rest = divmod(abs(v), 10**places)
    return ('-' if v < 0 else '') + str(whole) + ('.' + str(rest).rjust(places, '0').rstrip('0') if rest else '')


def text_of(tree):
    lines = []

    def write(k, own, steps, question):
        node = tree[own]
        end = f' 5 1.5 {number_text(node[0], 6)}' if len(node) == 1 else ' 9 2 3'
        lines.append(f'1) root{end} (9)' if k == 1 else '  ' * steps + f'{k}) {question}{end}')
        if len(node) == 1:
            lines[-1] += ' *'
        else:
            for i, sign in ((0, '<='), (1, '>')):
                write(2 * k + i, node[2 + i], steps + 1, f'{NAMES[node[0]]} {sign} {number_text(node[1], 9)}')

    write(1, 0, 0, '')
    return '\n'.join(lines) + '\n'


def grown(r, features, asked, depth):
    """A tree whose limits lie at the features of the scenes, or just beside them."""
    nodes = []

    def grow(depth):
        own = len(nodes)
        nodes.append(None)
        if depth == 0 or r.random() < 0.08:
            nodes[own] = [r.randrange(1, 10**7)]
            return own
        feature = r.choice([1, 2, 5, 8, *[9 + k for k in asked] * 6, r.randrange(9, 26), 0])
        limit = math.floor(r.choice(features)[feature] * E9) + r.choice([0, 0, 0, 1, -1, 3, 10**6, -10**6, 10**8, -10**8]) if feature else r.choice([0, E9, 2 * E9, r.randrange(3 * E9)])
        first, second = grow(depth - 1), grow(depth - 1)
        nodes[own] = [feature, max(-E18, min(E18, limit)), first, second]
        return own

    grow(depth)
    return nodes


def some_pixel(r):
    pixel = [r.choice([1, 2, 3, 4, 5, 7, 9]) if r.random() < 0.7 else r.randrange(7_000, 30_000) for _ in range(7)] + [r.choice([1, 40_000, 44_177])]
    if r.random() < 0.09:
        pixel[r.randrange(8)] = None
    return pixel


def some_numbers(r, block, cells, holes):
    """The numbers of one quantity in one image. `holes` are the places without one."""
    unit = r.choice([E9, E9, E9 // 4, 1, 10**17])
    return [None if i in holes else r.randint(0, 9) * unit + r.choice([0, 0, r.randint(-2, 2)]) for i in range(block[2] * block[3])]


def some_holes(r, block, cells, corners):
    """Whole cells, and with `degree` the coast: cells of which one to fifteen numbers are there."""
    first, top, width, height = block
    holes = set()
    how = r.random()
    if how < 0.2:
        return holes
    wide = 4 if cells == 'degree' else 1
    for column, row, _ in corners:
        those = [(j - top) * width + i - first for j in range(row * wide, (row + 1) * wide) for i in range(column * wide, (column + 1) * wide) if first <= i < first + width and top <= j < top + height]
        share = r.choice([0, 0, 0, 1, *([0.2, 0.5, 0.7, 0.9] if wide == 4 else [])])
        holes |= {at for at in those if r.random() < share}
        if wide == 4 and those and r.random() < 0.1:
            holes = (holes | set(those)) - {r.choice(those)}
    return holes


def some_weather(r, times, block, cells, corners, asked, many=False):
    images = {}
    holes = {k: some_holes(r, block, cells, corners) for k in asked}
    n = block[2] * block[3]
    for time in times:
        for _ in range(r.randint(10, 30) if many else r.choice([0, 1, 1, 2, 2, 3])):
            at = time + (r.randrange(-DAY // 2, DAY // 2) if many else r.choice([-DAY // 2, -DAY // 2, -DAY // 2 - 1, DAY // 2, DAY // 2 - 1, 0, r.randrange(-DAY // 2, DAY // 2), r.randrange(-DAY // 2, DAY // 2)]))
            quantities = [[E9] * n for _ in range(17)]
            for k in asked:
                there = holes[k] if r.random() < 0.6 else some_holes(r, block, cells, corners)
                quantities[k] = some_numbers(r, block, cells, set(range(n)) if many and r.random() < 0.85 else there)
            if at >= 0:
                images[at] = quantities
    return [[at, images[at]] for at in sorted(images)]


def some_forest(r, q, scenes, asked):
    """Trees whose limits lie next to the features of these scenes: time, pixel and position."""
    features = []
    for time, pixel, position in scenes:
        quantities = quantities_at({**q, 'short': 'leave'}, time, position)
        if quantities not in (None, 'Cells') and None not in pixel:
            features.append(features_of(pixel, [E9 if v is None else v for v in quantities]))
    trees = [grown(r, features or [[Fraction(1)] * 26], asked, r.choice([1, 2, 2, 3])) for _ in range(r.choice([1, 2, 2, 3]))]
    return [text_of(tree) if r.random() < 0.15 else tree for tree in trees]


def block_for(r, cells, corners, full=False):
    while True:
        block = some_block(r, corners, 'quarter', 4 if cells == 'degree' else 1)
        if not full or all(has_cell(block, cells, column, row) for column, row, weight in corners if weight > 0):
            return block


def some_place(r, cells, full=False):
    while True:
        position = some_position(r, cells)
        corners = corners_of(*place_in(cells, position))
        if not full or all(0 <= column < SIZES[cells][0] and row < (150 if cells == 'degree' else 600) for column, row, weight in corners if weight > 0):
            return position, corners


def some_square(r, touch):
    """A zone around the area of `some_day`, or away from it."""
    west, south = (-r.randint(0, 5), -r.randint(0, 5)) if touch else (r.randint(20, 30), 0)
    return [[[[x * E15 // 10, y * E15 // 10] for x, y in ((west, south), (west + 15, south), (west + 15, south + 15), (west, south + 15))]]]


def some_day(r, full=False):
    cells = r.choice(['degree', 'degree', 'quarter'])
    position, corners = some_place(r, cells, full)
    block = block_for(r, cells, corners, full)
    time, asked, many = r.randrange(5, 80_000) * DAY + r.choice([0, DAY // 2, r.randrange(DAY)]), r.sample(range(17), 2) + [r.choice([0, 16, 16, 16])], r.random() < 0.04 and not full
    weather = some_weather(r, [time], block, cells, corners, asked, many)
    while full and len(weather) < 2:
        weather = some_weather(r, [time], block, cells, corners, asked)
    numbers = r.sample(range(1, 20), r.choice([1, 2, 3]))
    q = {'question': 'evapotranspiration of a day', 'time': time, 'pixel': some_pixel(r), 'position': position, 'block': block, 'cells': cells, 'parts': r.choice(['code', 'code', 'alike']), 'weather': weather,
         'area': [[[[0, 0], [E15, 0], [E15, E15], [0, E15]]]], 'zones': [[number, some_square(r, r.random() < 0.8)] for number in numbers], 'forests': [], 'short': r.choice(['leave', 'none', 'leave' if asked[2] == 0 else 'none']), 'a': r.choice([1, 1, 3]), 'b': r.choice([1, 1, 7, 10**4])}
    q['forests'] = [[number, some_forest(r, q, [(time, q['pixel'], position)], asked)] for number in numbers if full or r.random() < 0.85]
    return q


def some_month(r, full=False):
    cells = r.choice(['quarter', 'degree'])
    position, corners = some_place(r, cells, full)
    block = block_for(r, cells, corners, full)
    windows = some_windows(r)
    found = windows_of(windows) or [(50, 81)]
    if r.random() < 0.6:
        start = r.randrange(3, 80_000)
        found = [(start, start + r.choice([1, 2, 31]))]
        windows = {'way': 'one', 'from': start, 'to': found[0][1]}
    times = []
    for _ in range(max(full, r.choice([0, 1, 2, 2, 3, 4]))):
        start, end = r.choice(found)
        times.append(max(0, r.choice([start * DAY, end * DAY, end * DAY - 1, start * DAY - 1, *[r.randrange(start * DAY, max(end * DAY, start * DAY + 1))] * 8])) if not times or r.random() < 0.6 else times[-1] + r.choice([0, DAY // 4, DAY // 2]))
    asked = r.sample(range(17), 2) + [r.choice([0, 16, 16])]
    weather = some_weather(r, times, block, cells, corners, asked)
    while full and len(weather) < 2:
        weather = some_weather(r, times, block, cells, corners, asked)
    longitude, latitude = degrees_of(position)
    scenes = []
    for time in times:                                      # places of their own, near the first
        more = [Fraction(r.randrange(-20, 21), 100 * SIZES[cells][2]) for _ in range(2)]
        other = as_position(r, max(Fraction(-180), min(Fraction(180), longitude + more[0])), max(Fraction(-60), min(Fraction(60), latitude + more[1]))) if longitude.denominator < 10**9 and latitude.denominator < 10**9 and r.random() < 0.6 else position
        if full or r.random() < 0.95:
            corners_too = corners_of(*place_in(cells, other))
            if any(weight > 0 and not has_cell(block, cells, column, row) for column, row, weight in corners_too):
                other = position
        scenes.append([time, some_pixel(r), other])
    q = {'question': 'evapotranspiration of a month', 'windows': windows, 'scenes': scenes, 'block': block, 'cells': cells, 'parts': r.choice(['code', 'alike']), 'weather': weather, 'trees': [], 'short': r.choice(['leave', 'leave', 'none']), 'a': r.choice([1, 1, 3]), 'b': r.choice([1, 1, 7, 10**4])}
    q['trees'] = some_forest(r, q, scenes, asked)
    return q


# ------------------------------------------------ the zone

def rectangle(west, south, east, north):
    return [(west, south), (east, south), (east, north), (west, north)]


# The area is the square from (0, 0) to (4, 4), and for some the triangle below its diagonal. Name, zone, whether it touches.
SHAPES = [('one corner in common', [[rectangle(4, 4, 6, 6)]], True), ('a corner of the zone on a side', [[[(4, 2), (6, 1), (6, 3)]]], True), ('a corner of the area on a side', [[[(2, 6), (6, 2), (9, 9)]]], True), ('a part of a side in common', [[rectangle(4, 1, 6, 3)]], True), ('a whole side in common', [[rectangle(4, 0, 6, 4)]], True),
          ('sides cross and no corner is inside', [[rectangle(2, -1, 3, 5)]], True), ('a corner inside', [[rectangle(3, 3, 6, 6)]], True), ('the zone inside', [[rectangle(1, 1, 2, 2)]], True), ('the zone around', [[rectangle(-2, -2, 6, 6)]], True), ('the same outline', [[rectangle(0, 0, 4, 4)]], True),
          ('in a hole', [[rectangle(-4, -4, 9, 9), rectangle(-1, -1, 5, 5)]], False), ('in a hole, with a side in common', [[rectangle(-4, -4, 9, 9), rectangle(-1, -1, 4, 5)]], True), ('in a hole, with an island that touches', [[rectangle(-4, -4, 9, 9), rectangle(-1, -1, 7, 7)], [rectangle(4, 1, 5, 2)]], True),
          ('in a hole, with an island beside', [[rectangle(-4, -4, 9, 9), rectangle(-1, -1, 7, 7)], [rectangle(5, 1, 6, 2)]], False), ('in two parts of the zone', [[rectangle(-2, -2, 6, 6)], [rectangle(-3, -3, 7, 7)]], True),
          ('a line through it', [[[(-1, 2), (5, 2)]]], True), ('a line inside', [[[(1, 1), (2, 3)]]], True), ('a line that ends on a side', [[[(4, 2), (7, 2)]]], True), ('a line beside', [[[(5, -1), (5, 6)]]], False), ('a line along a side', [[[(4, -3), (4, 9)]]], True),
          ('the zone inside, and then a part beside', [[rectangle(1, 1, 2, 2)], [rectangle(6, 1, 7, 2)]], True), ('the zone around, and then a part beside', [[rectangle(-2, -2, 6, 6)], [rectangle(8, 1, 9, 2)]], True),
          ('one point inside', [[[(1, 2)]]], True), ('one point on a side', [[[(4, 3)]]], True), ('one point beside', [[[(4, 5)]]], False), ('no corner', [[[]]], False), ('no part', [], False), ('beside it', [[rectangle(5, 0, 7, 4)]], False)]
GAPS = [('a gap of one unit', [[rectangle(4, 1, 6, 3)]], (1, 0)), ('a gap of one unit at the corner', [[rectangle(4, 4, 6, 6)]], (1, 1)), ('over the corner by one unit', [[rectangle(4, 4, 6, 6)]], (-1, -1))]
# These are asked more often: only one step of the rule finds each of them.
OFTEN = ['one corner in common', 'in two parts of the zone', 'a corner of the zone on a side', 'the zone inside, and then a part beside', 'the zone around, and then a part beside']
SLANTS = [('only in the rectangle around it', [[rectangle(3, 3, 4, 4)]], (0, 0), False), ('a corner on the slant', [[rectangle(2, 2, 5, 5)]], (0, 0), True), ('one unit beside the slant', [[rectangle(2, 2, 5, 5)]], (1, 0), False), ('one unit over the slant', [[rectangle(2, 2, 5, 5)]], (-1, 0), True)]
ZONES = [name for name, *_ in SHAPES] + [name for name, *_ in GAPS] + [name for name, *_ in SLANTS] + ['an area of many parts, only the last touches', 'a zone of many parts, only the last touches', 'an area without a corner', 'no zone', 'made up corner by corner']
ORDERS = ['two zones touch, the smaller number first', 'two zones touch, the larger number first', 'the first zone does not touch, and a later one does', 'no zone touches']


def some_ring(r):
    n = r.choice([1, 2, 3, 3, 4, 4, 5, 6])
    return [(r.randint(-2, 6), r.randint(-2, 6)) for _ in range(n)]


def some_zone(r, full=False):
    unit = r.choice([10**13, 10**14, 7 * 10**12, E15, 3])
    east, north = r.randint(-20 * E15, 60 * E15), r.randint(-15 * E15, 15 * E15)
    turns, flip = r.randrange(4), r.random() < 0.5
    slant, how = r.random() < 0.3, r.random()

    def put_down(outline, off=(0, 0)):
        found = []
        for part in outline:
            found.append([])
            for ring in part:
                corners = []
                for x, y in ring:
                    x, y = x * unit + off[0], y * unit + off[1]
                    if flip:
                        x, y = y, x
                    for _ in range(turns):
                        x, y = -y, x
                    corners.append([x + east, y + north])
                start = r.randrange(len(corners)) if corners else 0
                corners = corners[start:] + corners[:start]
                found[-1].append(corners[::-1] if r.random() < 0.5 else corners)
        return found

    cases, area = [], [[[(0, 0), (4, 0), (0, 4)]]] if slant else [[rectangle(0, 0, 4, 4)]]
    zones, truth = [], []
    if how < 0.25:
        area = [[some_ring(r) for _ in range(r.choice([1, 1, 2]))] for _ in range(r.choice([1, 2]))]
        cases.append('made up corner by corner')
        for _ in range(r.choice([1, 2])):
            zones.append(put_down([[some_ring(r) for _ in range(r.choice([1, 1, 2]))] for _ in range(r.choice([1, 2]))], (0, 0) if r.random() < 0.7 else (r.choice([5, -5]) * unit, 0)))
            truth.append(None)
    elif how < 0.29:
        area = r.choice([[], [[]], [[[]]]])
        cases.append('an area without a corner')
        zones, truth = [put_down([[rectangle(0, 0, 4, 4)]])], [False]
    elif how > 0.98:
        cases.append('no zone')
    else:
        for _ in range(r.choice([1, 2, 2, 3])):
            if slant:
                name, outline, off, touch = r.choice(SLANTS)
            else:
                name, outline, off, touch = r.choice([(name, outline, (0, 0), touch) for name, outline, touch in SHAPES + [each for each in SHAPES if each[0] in OFTEN] * 3] + [(*each, each[0].startswith('over')) for each in GAPS] * 2)
            cases.append(name)
            if touch and r.random() < 0.25:
                outline = [[rectangle(-44 + 3 * i, -9, -42 + 3 * i, -8)] for i in range(r.choice([5, 12]))] + outline
                cases.append('a zone of many parts, only the last touches')
            zones.append(put_down(outline, off))
            truth.append(touch)
        if r.random() < 0.25:
            area = [[rectangle(-44 + 3 * i, -7, -42 + 3 * i, -6)] for i in range(r.choice([5, 12]))] + area
            if True in truth:
                cases.append('an area of many parts, only the last touches')
    numbers = r.sample(range(1, 101) if r.random() < 0.2 else range(1, 21), len(zones))
    area = put_down(area)
    column, row = r.randrange(1_440), r.randrange(120, 600)
    q = {'question': 'evapotranspiration of a day', 'time': DAY, 'pixel': [1] * 8, 'position': {'way': 'point', 'x': 2 * column + 1 - 1_440, 'y': 720 - 2 * row - 1, 'under': 8}, 'block': [column, row, 1, 1], 'cells': 'quarter', 'parts': 'code', 'weather': [[DAY, [[E9]] * 17]],
         'area': area, 'zones': [[number, outline] for number, outline in zip(numbers, zones)], 'forests': [[number, [[[number * E6]]]] for number in numbers[:20] if r.random() < 0.9], 'short': 'none', 'a': 1, 'b': E6}
    if None not in truth:                                   # what the shapes were made for
        first = next((number for number, touch in zip(numbers, truth) if touch), None)
        assert zone_of(area, q['zones']) == first, (cases, q)
    touched = [number for number, outline in q['zones'] if touches(area, outline)]
    if len(touched) > 1:
        cases.append(ORDERS[0] if touched[0] < touched[1] else ORDERS[1])
    if touched and touched[0] != numbers[0]:
        cases.append(ORDERS[2])
    if not touched:
        cases.append(ORDERS[3])
    q['cases'] = cases
    return q


def some_open(r):
    """A question of `pet of a month` that the rule lets a program with two bounds leave open: a tie of two images by
    equal roots, or a column next to a whole number. And one that is just not so."""
    base = {'question': 'pet of a month', 'windows': {'way': 'one', 'from': 0, 'to': r.choice([8, 16, 31])}, 'lo': -E6, 'hi': E6, 'short': 'leave', 'by': r.choice(['start', 'days']), 'what': 'total', 'least': 1, 'a': 1, 'b': 2}
    if r.random() < 0.6:
        # C is 43,199.5 + s√2 at 45 degrees and s/120 of a degree, and `down` is 1/2. With u the rest of C, u = n + s√2.
        # The image UL, q, M, q is (2q - UL) + 2(UL - q) / (1 + u), and l, l + 8g, l, l + 8g is l + 8g · u.
        # 1 / (1 + u) = (1 + n - s√2) / N with N = (1 + n)² - 2s². So the roots go when UL - q = 4N · g.
        s, north, g = r.choice([-1, 1]) * r.randint(1, 60), r.random() < 0.7, r.choice([-3, -2, -1, 1, 2, 3])
        whole = math.floor(math.sqrt(2) * s - 0.5) if s else 0
        n = -HALF - whole
        N = (1 + n)**2 - 2 * s * s
        q, l = r.randint(-5, 5), r.randint(-5, 5)
        upper = q + int(4 * N * g)
        sum_of_both = 2 * q - upper + 8 * g * (1 + n) + l + 8 * g * n
        if sum_of_both % 2 == 0:
            l += 1
        base.update(position=as_position(r, Fraction(s, 120), Fraction(45 if north else -45)), block=[43_200 + whole, 10_799 if north else 32_399, 2, 2], images=[[0, 8, [upper, q, None, q]], [8, 8, [l, l + 8 * g] * 2]])
        base['windows'] = {'way': 'one', 'from': 0, 'to': r.choice([8, 16, 31])}
        if r.random() < 0.3:
            base.update(a=E9 // 2 + r.choice([-1, 1]), b=E9)
        return base
    latitude = Fraction(r.choice([-1, 1]) * r.randrange(1, 60))
    whole = 43_200 + r.randrange(-20_000, 20_000)
    aim = (Fraction(2 * whole + 1, 480) - 180) / cosine(latitude)
    near = best_fractions(aim, 10**18 // latitude.denominator)[-r.choice([1, 1, 2, 3, 5, 6]):][0]
    if abs(near) > 180:
        return some_open(r)
    down_of = math.floor((90 - latitude) * 240 - HALF)
    base.update(position=as_position(r, near, latitude), block=[whole - 1, down_of, 3, 2], images=[[0, 8, [r.randint(0, 50) for _ in range(6)]]], a=r.choice([1, 10]))
    return base


FLAT = ['a flat sum', 'a flat sum that is a tie', 'a flat tie of two images', 'a flat tie of three images or more', 'a flat tie with an image that lacks a cell', 'a flat tie with an image that lacks both cells of a side', 'a tie at each column, but for an image that lacks a cell and leans']


def some_flat(r):
    """Images with all their cells whose sum is the same at each column, mostly a tie, and sometimes one more that lacks a cell."""
    q = some_pet(r, 2)
    while is_exact(q['position']):
        q = some_pet(r, 2)
    corners = corners_of(*place_in('modis', q['position']))
    start, count, span, tie = r.randrange(0, 80_000), r.choice([2, 2, 2, 3, 4, 6]), r.choice([8, 8, 8, 5]), r.random() < 0.8
    base = {'lo': -E6, 'hi': E6, 'least': 1}
    height = r.choice([1, 2]) if len({row for _, row, weight in corners if weight > 0}) == 1 else 2
    q['block'] = [corners[2][0], corners[2][1], 2, height]
    images = [[r.randrange(0, 300) for _ in range(4)] for _ in range(count - 1)]
    left, right = ([sum(image[i] for image in images) for i in (j, j + 2)] for j in (0, 1))
    whole = max(left + right) + r.randrange(0, 200)     # each of the four cells has this sum
    images.append([whole - left[0], whole - right[0], whole - left[1], whole - right[1]])
    r.shuffle(images)
    cases = ['a flat sum']
    lacking = r.choice([None, None, None, 'even', 'even', 'leans', 'side'])
    if lacking == 'even':
        v = r.randrange(0, 50)
        images.append([v] * 4)
        whole += v
    if lacking:
        if lacking in ('leans', 'side'):
            images.append([r.randrange(0, 9), r.randrange(10, 20), r.randrange(20, 30), r.randrange(30, 40)])
        images[-1][r.randrange(4)] = None
        q['short'] = 'leave'
    if lacking == 'side':                               # its value is the same at each column, a fraction by the row
        side, down = r.choice([0, 1]), corners[0][2] + corners[1][2]
        images[-1] = [r.randrange(0, 50) if i % 2 == side else None for i in range(4)]
        whole += images[-1][side] * (1 - down) + images[-1][2 + side] * down
    base['what'], base['by'] = r.choice(['mean', 'mean', 'total']), r.choice(['start', 'start', 'days'])
    over = 1 if base['what'] == 'total' else len(images) * (span if base['by'] == 'days' else 8)
    # whole · a / (over · b) is to be a half: with a = over / 2 · an odd number, as whole / b is 1 for b = whole
    base['a'], base['b'] = (over * r.choice([1, 3, 5]), 2 * whole) if tie else (r.choice([1, 2, 100]), r.choice([1, 3, 7]))
    if tie and r.random() < 0.6 and whole % 2 == 1:
        base['a'], base['b'] = over, 2
    if tie:
        both = Fraction(base['a']) / Fraction(base['b'])
        base['a'], base['b'] = both.numerator, both.denominator
        if max(base['a'], base['b']) > E9:              # a row of too many digits
            return some_flat(r)
    q.update(base, windows={'way': 'one', 'from': start, 'to': start + span * len(images)}, images=[[start + span * i, span, numbers[:2 * height]] for i, numbers in enumerate(images)])
    if tie and lacking != 'leans':
        cases += ['a flat sum that is a tie', 'a flat tie with an image that lacks both cells of a side' if lacking == 'side' else 'a flat tie with an image that lacks a cell' if lacking else 'a flat tie of two images' if count == 2 else 'a flat tie of three images or more']
    if tie and lacking == 'leans':
        cases = [FLAT[-1]]
    return q, cases


# ================================================ questions that are refused
# A fault is (name, what it is, how it is put into a question). Two of the windows cannot stand in one question.

ONE = {'way': 'one', 'from': 100, 'to': 131}
MONTHS = {'way': 'months', 'y': 2016, 'm': 6, 'n': 2}
YEAR = {'way': 'year', 'y': 2016}
STEPS = {'way': 'steps', 'A': 100, 'B': 131, 'S': 16, 'L': 16, 'end': 'cut'}


def put(name, v):
    def act(q, r):
        q[name] = v
    return act


def windows_as(way, **change):
    def act(q, r):
        q['windows'] = {**way, **change}
    act.is_window = True
    return act


def in_position(way, **change):
    """The position in the form `way`, with the changes. It stays the same point where it can."""
    def act(q, r):
        longitude, latitude = degrees_of(q['position']) if q['position'].get('under') else (Fraction(78), Fraction(13))
        position = as_position(r, Fraction(math.floor(longitude * 100), 100), Fraction(math.floor(latitude * 100), 100), way)
        for name, v in change.items():
            position[name] = v(position) if callable(v) else v
        q['position'] = position
    return act


def moved(name, v):
    """`column` or `row` as v, and the corner moved so that the point stays."""
    corner, sign = {'column': ('west', -1), 'row': ('north', 1)}[name]
    return in_position('grid', **{corner: lambda p: p[corner] + sign * (v - p[name]) * p['size'], name: v})


def block_as(change):
    def act(q, r):
        q['block'] = change(list(q['block']), r)
    return act


def in_images(change):
    def act(q, r):
        q['images'] = change(q['images'], r)
    return act


def in_one_image(place, v):
    """The first day of the last image, or the span or a stored number of any."""
    def act(q, r):
        one = q['images'][0 if v == -1 and place == 0 else -1] if place == 0 else r.choice(q['images'])
        if place == 2:
            one[2][r.randrange(len(one[2]))] = v
        else:
            one[place] = v
    return act


def without_a_cell(q, r):
    """The block beside the cells."""
    first, top, width, height = q['block']
    side = r.randrange(4)
    q['block'] = [first + width if side == 0 else first - width if side == 1 else first, top + height if side == 2 else top - height if side == 3 else top, width, height]
    if not (0 <= q['block'][0] <= 86_400 - width and 0 <= q['block'][1] <= 43_200 - height):
        q['block'] = [0 if first > 1000 else 5000, 0, width, height]


OF_WINDOW = [('Window', what, windows_as(way, **change)) for what, way, change in (
    ('`from` -1', ONE, {'from': -1}), ('`to` after the last day', ONE, {'to': LAST_DAY + 1}), ('`to` before `from`', ONE, {'to': 99}), ('year 1969', MONTHS, {'y': 1969}), ('year 2200', MONTHS, {'y': 2200}), ('month 0', MONTHS, {'m': 0}), ('month 13', MONTHS, {'m': 13}),
    ('December 2199', MONTHS, {'y': 2199, 'm': 12, 'n': 1}), ('July 1969', YEAR, {'y': 1969}), ('July 2199', YEAR, {'y': 2199}), ('A -1', STEPS, {'A': -1}), ('B before A', STEPS, {'B': 99}), ('B after the last day', STEPS, {'A': LAST_DAY - 5, 'B': LAST_DAY + 1, 'L': 1}), ('S 0', STEPS, {'S': 0}), ('S 367', STEPS, {'S': 367}),
    ('L 0', STEPS, {'L': 0}), ('L 367', STEPS, {'L': 367}), ('a window ends after the last day', STEPS, {'A': LAST_DAY - 20, 'B': LAST_DAY - 3, 'L': 30, 'end': 'whole'}))]
OF_NUMBER = [('Size', what, windows_as(way, **change)) for what, way, change in (
    ('no month', MONTHS, {'n': 0}), ('1,001 months', MONTHS, {'n': 1001}), ('1,001 steps', STEPS, {'A': 100, 'B': 1100, 'S': 1}), ('1,001 steps, some left out', STEPS, {'A': 100, 'B': 1100, 'S': 1, 'end': 'fit'}))]
OF_POSITION = [('Position', what, act) for what, act in (
    ('`under` 0', in_position('point', under=0)), ('`under` too large', in_position('point', under=E18 + 1)), ('`under` 0 in a grid', in_position('grid', under=0)), ('`under` too large in a grid', in_position('grid', west=lambda p: 7 * p['under'], north=lambda p: 7 * p['under'], column=0, row=0, size=1, under=E18 + 1)), ('`size` 0', in_position('grid', west=0, north=0, size=0)), ('`size` -1', in_position('grid', size=-1)),
    ('`size` too large', in_position('grid', west=0, north=0, column=0, row=0, size=E18 + 1, under=E18)), ('column -1', moved('column', -1)), ('row -1', moved('row', -1)), ('column 10^7 + 1', moved('column', 10**7 + 1)), ('row 10^7 + 1', moved('row', 10**7 + 1)),
    ('just east of 180', in_position('point', x=lambda p: 180 * p['under'] + 1)), ('just west of -180', in_position('point', x=lambda p: -180 * p['under'] - 1)), ('just north of 60', in_position('point', y=lambda p: 60 * p['under'] + 1)), ('just south of -60', in_position('point', y=lambda p: -60 * p['under'] - 1)),
    ('the centre of a pixel just east of 180', in_position('grid', west=lambda p: 180 * p['under'] - p['column'] * p['size'])), ('the centre of a pixel just south of -60', in_position('grid', north=lambda p: -60 * p['under'] + p['row'] * p['size'])))]
OF_BLOCK = [('Block', what, block_as(change)) for what, change in (
    ('width 0', lambda b, r: [b[0], b[1], 0, b[3]]), ('height 0', lambda b, r: [b[0], b[1], b[2], 0]), ('width 401', lambda b, r: [b[0] % 1000, b[1], 401, 1]), ('height 401', lambda b, r: [b[0], b[1] % 200, 1, 401]), ('column -1', lambda b, r: [-1, *b[1:]]), ('row -1', lambda b, r: [b[0], -1, *b[2:]]))]
SCALE = [('Scale', f'{name} {v}', put(name, v)) for name in ('a', 'b') for v in (0, E9 + 1)]
FAULTS = {'pet': OF_WINDOW + OF_NUMBER + [('Size', '1,001 images', in_images(lambda images, r: [[8 * i, 8, list(images[0][2])] for i in range(1001)]))] + OF_POSITION + OF_BLOCK + [
    ('Block', 'east of the grid', block_as(lambda b, r: [86_401 - b[2], *b[1:]])), ('Block', 'south of the grid', block_as(lambda b, r: [b[0], 43_201 - b[3], *b[2:]])),
    ('Image', 'day -1', in_one_image(0, -1)), ('Image', 'a day after the last', in_one_image(0, LAST_DAY + 1)), ('Image', 'span 0', in_one_image(1, 0)), ('Image', 'span 9', in_images(lambda images, r: images[:-1] + [[images[-1][0], 9, images[-1][2]]])),
    ('Image', 'two images overlap by a day', in_images(lambda images, r: images[:1] + [[images[0][0] + images[0][1] - 1, 8, list(images[0][2])]])), ('Image', 'not in order', in_images(lambda images, r: images[::-1])),
    ('Value', 'a number too large', in_one_image(2, E6 + 1)), ('Value', 'a number too small', in_one_image(2, -E6 - 1)), ('Value', '`lo` above `hi`', lambda q, r: q.update(lo=q['hi'] + 1)), ('Value', '`lo` too small', put('lo', -E9 - 1)), ('Value', '`hi` too large', put('hi', E9 + 1)),
    ('Least', '`least` 0', put('least', 0)), ('Least', '`least` 367', put('least', 367))] + SCALE + [('Cells', 'a block beside the cells', without_a_cell)]}


def in_a_scene(place, v):
    """The time of a scene, or any of its eight numbers."""
    def act(q, r):
        scene = r.choice(q['scenes'])
        if place == 0:
            scene[0] = v
        else:
            scene[1][r.randrange(8)] = v
    return act


def in_pixel(v):
    def act(q, r):
        q['pixel'][r.randrange(8)] = v
    return act


def in_weather(v):
    def act(q, r):
        numbers = r.choice(r.choice(q['weather'])[1])
        numbers[r.randrange(len(numbers))] = v
    return act


def moment(i, v):
    def act(q, r):
        q['weather'][i][0] = v
    return act


def same_moment(q, r):
    q['weather'][-1][0] = q['weather'][-2][0]


def back_to_front(q, r):
    q['weather'].reverse()


def of_a_scene(act):
    """A fault of the position, put into one scene."""
    def in_scene(q, r):
        scene = r.choice(q['scenes'])
        own = {'position': scene[2]}
        act(own, r)
        scene[2] = own['position']
    return in_scene


def without_a_part(q, r):
    """The block moved by one to four cells of the grid, so that a needed cell is not whole."""
    first, top, width, height = q['block']
    try:
        corners = corners_of(*place_in(q['cells'], q['position'] if 'position' in q else r.choice(q['scenes'])[2]))
    except ZeroDivisionError:                               # beside a position that is refused before
        return
    needed = [(column, row) for column, row, weight in corners if weight > 0]
    moves = [[first + i, top + j, width, height] for i in range(-12, 13) for j in range(-12, 13) if (i == 0 or j == 0) and 0 <= first + i <= 1_440 - width and 0 <= top + j <= 600 - height]
    moves = [block for block in moves if not all(has_cell(block, q['cells'], *cell) for cell in needed)]
    nearest = min(abs(b[0] - first) + abs(b[1] - top) for b in moves)
    q['block'] = r.choice([b for b in moves if abs(b[0] - first) + abs(b[1] - top) == nearest])


def in_outline(axis, v):
    def act(q, r):
        outline = r.choice([q['area']] + [outline for _, outline in q['zones']])
        ring = r.choice(r.choice(outline))
        ring[r.randrange(len(ring))][axis] = v
    return act


def in_trees(*trees):
    """These trees with a sound one behind, in the only forest of a month or the last of a day."""
    def act(q, r):
        those = list(trees) + [[[5]]]
        if 'trees' in q:
            q['trees'] = those
        else:
            q['forests'][-1][1] = those
    return act


def all_trees(trees):
    def act(q, r):
        if 'trees' in q:
            q['trees'] = trees
        else:
            q['forests'][-1][1] = trees
    return act


def twice(name):
    def act(q, r):
        q[name] = q[name] + [json.loads(json.dumps(q[name][0]))]
    return act


def number_as(name, v):
    def act(q, r):
        r.choice(q[name])[0] = v
    return act


LEAF_TEXT = '1) root 1 1 5 (1) *\n'
OF_TREES = [('Tree', what, act) for what, act in (
    ('no tree', all_trees([])), ('1,001 trees', all_trees([[[5]]] * 1001)), ('a tree without a node', in_trees([])), ('a node named twice', in_trees([[2, 0, 1, 1], [1]])), ('a node that nobody names', in_trees([[1], [2]])), ('a node that is not there', in_trees([[2, 0, 1, 3], [1], [2]])),
    ('a leaf too large', in_trees([[E9 + 1]])), ('feature 26', in_trees([[26, 0, 1, 2], [1], [2]])), ('a limit too large', in_trees([[2, E18 + 1, 1, 2], [1], [2]])), ('a text without its last newline', in_trees(LEAF_TEXT[:-1])))]
OF_WEATHER_BLOCK = OF_BLOCK + [('Block', 'east of the grid', block_as(lambda b, r: [1_441 - b[2], *b[1:]])), ('Block', 'south of the grid', block_as(lambda b, r: [b[0], 601 - b[3], *b[2:]])),
                               ('Weather', 'a number too large', in_weather(E18 + 1)), ('Weather', 'a number too small', in_weather(-E18 - 1)), ('Cells', 'a block that lacks a needed cell', without_a_part)]


def of_times(low, high):
    return [('Time', f'weather at {low - 1:,}', moment(0, low - 1)), ('Time', f'weather at {high + 1:,}', moment(-1, high + 1)), ('Time', 'two weather images at one time', same_moment), ('Time', 'weather not in order', back_to_front)]


FAULTS['day'] = [('Size', '101 weather images', lambda q, r: q.update(weather=[[i, q['weather'][0][1]] for i in range(101)])), ('Size', '101 zones', lambda q, r: q.update(zones=[[i % 100 + 1, q['zones'][0][1]] for i in range(101)])), ('Size', '21 forests', lambda q, r: q.update(forests=[[i + 1, [[[5]]]] for i in range(21)])),
                 ('Scene', 'a number of -1', in_pixel(-1)), ('Scene', 'a number of 65,536', in_pixel(65_536)), ('Time', 'a time too early', put('time', -10**14 - 1)), ('Time', 'a time too late', put('time', 10**14 + 1))] + of_times(-10**14, 10**14) + OF_POSITION + OF_WEATHER_BLOCK + [
    ('Outline', 'a corner west of -180', in_outline(0, -180 * E15 - 1)), ('Outline', 'a corner east of 180', in_outline(0, 180 * E15 + 1)), ('Outline', 'a corner south of -60', in_outline(1, -60 * E15 - 1)), ('Outline', 'a corner north of 60', in_outline(1, 60 * E15 + 1)),
    ('Zone', 'zone 0', number_as('zones', 0)), ('Zone', 'zone 101', number_as('zones', 101)), ('Zone', 'a zone twice', twice('zones')), ('Zone', 'a forest of zone 0', number_as('forests', 0)), ('Zone', 'a forest of zone 101', number_as('forests', 101)), ('Zone', 'two forests of one zone', twice('forests'))] + OF_TREES + SCALE
FAULTS['month'] = OF_WINDOW + OF_NUMBER + [('Size', '401 scenes', lambda q, r: q.update(scenes=[json.loads(json.dumps(q['scenes'][0])) for _ in range(401)])), ('Scene', 'a number of -1', in_a_scene(1, -1)), ('Scene', 'a number of 65,536', in_a_scene(1, 65_536)),
                                           ('Time', 'a scene at -1', in_a_scene(0, -1)), ('Time', 'a scene too late', in_a_scene(0, 10**13 + 1))] + of_times(0, 10**13) + [(name, what, of_a_scene(act)) for name, what, act in OF_POSITION] + OF_WEATHER_BLOCK + OF_TREES + SCALE


def name_alone(kind, i):
    return f'{FAULTS[kind][i][0]}, {FAULTS[kind][i][1]}'


def pairs_of(kind):
    names = list(dict.fromkeys(name for name, _, _ in FAULTS[kind]))
    return [(one, other) for i, one in enumerate(names) for other in names[i + 1:]]


def mend_pet(q):
    """The lists as long as the block asks for. A number outside its range stays."""
    n = max(0, q['block'][2] * q['block'][3])
    for image in q['images']:
        image[2] = (sorted(image[2], key=lambda v: abs(v or 0) <= E6) * (n + 1))[:n]


def mend_weather(q):
    n = max(0, q['block'][2] * q['block'][3])
    for i, (_, quantities) in enumerate(q['weather'][:2]):
        for numbers in quantities:
            if len(numbers) != n:
                numbers[:] = (sorted(numbers, key=lambda v: abs(v or 0) <= E18) * (n + 1))[:n]


FULL = {'pet': some_pet, 'day': some_day, 'month': some_month}
MEND = {'pet': mend_pet, 'day': mend_weather, 'month': mend_weather}


def refused(r, kind, faults):
    """A question with these faults, the first of which gives the name."""
    q = json.loads(json.dumps(FULL[kind](r, full=2)))
    for _, _, act in reversed(faults):
        act(q, r)
    MEND[kind](q)
    return q


# ================================================ large ones

def around(count):
    """A zone with this many corners: a line up and down between x = 20 and 40, and back below, all north of the area."""
    return [[[[(20 + 20 * i / count).__floor__() * E15 + i, (5 + i % 7) * E15] for i in range(count - 2)] + [[41 * E15, 3 * E15], [19 * E15, 3 * E15]]]]


def large_day(corners, touch):
    area = [[[[0, 0], [E15, 0], [E15, E15], [0, E15]]], [[[30 * E15, (4 if touch else 1) * E15], [31 * E15, 2 * E15], [32 * E15, 2 * E15]]]]
    return {'question': 'evapotranspiration of a day', 'time': 100 * DAY, 'pixel': [1] * 8, 'position': {'way': 'point', 'x': 78, 'y': 13, 'under': 1}, 'block': [1000, 200, 100, 200], 'cells': 'degree', 'parts': 'code', 'weather': [[100 * DAY + i, [[(i + k) * E9] * 20_000 if k == 0 else [E9] * 20_000 for k in range(17)]] for i in range(3)],
            'area': area, 'zones': [[8, around(corners - 7)]], 'forests': [[8, [[[9, 1, 1, 2], [1_000_000], [2_000_000]]]]], 'short': 'leave', 'a': 1, 'b': 1}


def many_images():
    q = large_day(100, True)
    zones = [[100 - i, [[[[(50 + i) * E15, 0], [(50 + i) * E15, E15], [(50 + i) * E15 + 5, E15]]]]] for i in range(99)] + [[1, around(50)]]
    return {**q, 'block': [1028, 304, 8, 8], 'weather': [[100 * DAY - DAY // 2 + i * DAY // 99, [[i * E9 + k] * 64 for k in range(17)]] for i in range(100)], 'zones': zones, 'forests': [[i + 1, [[[9, 49 * E9, 1, 2], [1_000_000], [2_000_000]]] * (1000 if i == 0 else 1)] for i in range(20)]}


def large_month(scenes, images):
    return {'question': 'evapotranspiration of a month', 'windows': {'way': 'steps', 'A': 0, 'B': 620, 'S': 31, 'L': 31, 'end': 'cut'}, 'scenes': [[i * 7919 % 625 * DAY + i * 60_000, [1] * 8, {'way': 'grid', 'west': 780, 'north': 130, 'size': 1, 'under': 10_000, 'column': i, 'row': 2 * i}] for i in range(scenes)],
            'block': [720, 359, 2, 2], 'cells': 'quarter', 'parts': 'code', 'weather': [[i * DAY // 8, [[i % 7 * E9, 3 * E9, E9, i % 3 * E9]] + [[E9] * 4] * 16] for i in range(images)], 'trees': [[[9, 2 * E9, 1, 2], [1_000_000], [3_500_001]]], 'short': 'leave', 'a': 1, 'b': 1}


def large_pet(images, width, height):
    return {'question': 'pet of a month', 'windows': {'way': 'months', 'y': 1970, 'm': 1, 'n': 1000}, 'position': {'way': 'point', 'x': 7_805, 'y': 1_340, 'under': 100}, 'block': [61_423 - width, 18_385 - height, width, height], 'images': [[31 * i, 1 + i % 8, [None if (i + j) % 5 == 0 else (i * 31 + j) % 1000 for j in range(width * height)]] for i in range(images)],
            'lo': 0, 'hi': 900, 'short': 'leave', 'by': 'days', 'what': 'mean', 'least': 1, 'a': 1000, 'b': 1}


LARGE = [('1,000,000 corners, and one touch', lambda: large_day(E6, True), None), ('1,000,000 corners, and none', lambda: large_day(E6, False), None), ('1,000,001 corners', lambda: large_day(E6 + 1, True), 'Size'), ('100 images, 100 zones, 20 forests, 1,000 trees', many_images, None),
         ('400 scenes and 5,000 images', lambda: large_month(400, 5000), None), ('5,001 images', lambda: large_month(400, 5001), 'Size'), ('1,000 images and 1,000 windows', lambda: large_pet(1000, 2, 2), None), ('a block of 400 by 400', lambda: large_pet(3, 400, 400), None)]


# ================================================ all together

# No centre of a cell of MODIS is a fraction in degrees, as no row that is a whole number has a cosine that is one.
def places_of_weather(q, time=None, position=None):
    time, position = q['time'] if time is None else time, position or q['position']
    cells = q['cells']
    yield from places_of(q, cells, position)
    yield f'`{cells}`'
    if cells == 'degree':
        yield f"`degree` with `{q['parts']}`"
    images = of_the_day(q, time)
    corners = corners_of(*place_in(cells, position))
    if quantities_at(q, time, position) == 'Cells':
        return
    first, top, width, _ = q['block']
    yield 'no image in the 24 hours' if not images else 'one image' if len(images) == 1 else 'two images or more'
    few = 0
    for k in range(17):
        known = 0
        for _, each in images:
            there = []
            for column, row, weight in corners:
                if weight == 0:
                    there.append(True)
                    continue
                if cells == 'quarter':
                    there.append(each[k][(row - top) * width + column - first] is not None)
                    continue
                groups = Counter((i // 2, j // 2) for i in range(4) for j in range(4) if each[k][(4 * row + j - top) * width + 4 * column + i - first] is not None)
                there.append(bool(groups))
                if 0 < sum(groups.values()) < 16:
                    for n in groups.values():
                        yield GROUPS[n - 1]
                    if len(groups) == 1:
                        yield GROUPS[4]
                    if sum(groups.values()) == 1:
                        yield GROUPS[5]
            known += any(there)
            if there.count(False) == 1:
                yield f'the {CORNERS[there.index(False)]} cell alone is missing in an image'
        few += len(images) >= 10 and 4 * known <= len(images)
    if few:
        yield 'ten images or more, at most a quarter of them known'


def places_of_day(q):
    yield from places_of_weather(q)
    yield f"reason {answer_of_day(q).get('reason')}"


def places_of_month(q):
    positions = []
    for time, _, position in q['scenes']:
        yield from places_of_weather(q, time, position)
        positions.append(degrees_of(position))
    if len(set(positions)) > 1:
        yield 'scenes with different places'
    for _, reason, *_ in answer_of_month(q).get('windows', []):
        yield f'reason {reason}'


GROUPS = [f'a group with {n} numbers in a cell at the coast' for n in (1, 2, 3, 4)] + ['a cell with one group', 'a cell with one of its 16 numbers']
OF_WEATHER = PLACES + NEAR[:2] + MISSING + GROUPS + ['`degree`', '`quarter`', '`degree` with `code`', '`degree` with `alike`', 'no image in the 24 hours', 'one image', 'two images or more']
REACHED = {'day': OF_WEATHER + ['ten images or more, at most a quarter of them known'] + [f'reason {n}' for n in range(6)], 'month': OF_WEATHER + ['scenes with different places', 'reason 0', 'reason 1', 'reason 2'], 'zone': ZONES + ORDERS,
           'pet': [name for name in PLACES if name != 'the centre of a cell'] + NEAR + MISSING + ['20 images or more, at most a quarter of them known']}
WHERE = {'pet': places_of_pet, 'day': places_of_day, 'month': places_of_month}

KINDS = ['day', 'zone', 'month', 'pet', 'flat pet', 'open pet', 'refused day', 'two faults of day', 'refused month', 'two faults of month', 'refused pet', 'two faults of pet', 'large']
SOME = {'pet': some_pet, 'day': some_day, 'month': some_month, 'zone': some_zone}
SECOND_WAY = {'pet of a month': answer_of_pet, 'evapotranspiration of a day': answer_of_day, 'evapotranspiration of a month': answer_of_month}


def cases_of(kind):
    """All that has to be reached by at least 20 of 2,000 questions of this kind."""
    if kind == 'flat pet':
        return FLAT + ['each image has a column of its own']
    if kind == 'large':
        return [name for name, _, _ in LARGE]
    if kind == 'open pet':
        return ['a tie of two images', 'a column within 10^-30 of a whole number', 'decided']
    if kind.startswith('refused '):
        return [name_alone(kind[8:], i) for i in range(len(FAULTS[kind[8:]]))]
    if kind.startswith('two faults of '):
        return [' and '.join(names) for names in pairs_of(kind[14:])]
    return SLIPS[kind] + REACHED[kind]


def made(seed=1, count=2000, kind='pet'):
    """(question, cases, answer), all from this file."""
    for turn in range(count):
        r = random.Random(f'{seed} {kind} {turn}')
        if kind == 'large':
            if turn < len(LARGE):
                name, question, refusal = LARGE[turn]
                question = question()
                yield question, [name], {'refused': refusal} if refusal else SECOND_WAY[question['question']](question)
            continue
        if kind.startswith('refused '):
            of = kind[8:]
            i = turn % len(FAULTS[of])
            yield refused(r, of, [FAULTS[of][i]]), [name_alone(of, i)], {'refused': FAULTS[of][i][0]}
            continue
        if kind.startswith('two faults of '):
            of = kind[14:]
            names = pairs_of(of)[turn % len(pairs_of(of))]
            while True:
                faults = [r.choice([fault for fault in FAULTS[of] if fault[0] == name]) for name in names]
                if sum(hasattr(act, 'is_window') for _, _, act in faults) < 2:
                    break
            yield refused(r, of, faults), [' and '.join(names)], {'refused': names[0]}
            continue
        if kind == 'flat pet':
            question, cases = some_flat(r)
            question = json.loads(json.dumps(question))
            answer = answer_of_pet(question)
            SLIP[0] = 'each image has a column of its own'
            if answer_of_pet(question) != answer:
                cases.append(SLIP[0])
            SLIP[0] = None
            yield question, cases, answer
            continue
        if kind == 'open pet':
            question = json.loads(json.dumps(some_open(r)))
            answer = answer_of_pet(question)
            is_open = may_be_undecided(question)[0]
            yield question, ['decided' if not is_open else 'a tie of two images' if answer['windows'][0][1] == 5 else 'a column within 10^-30 of a whole number'], answer
            continue
        question = json.loads(json.dumps(SOME[kind](r)))
        way = SECOND_WAY[question['question']]
        answer = way(question)
        cases = question.pop('cases') if kind == 'zone' else list(WHERE[kind](question))
        for name in SLIPS[kind]:
            SLIP[0] = name
            try:
                if way(question) != answer:
                    cases.append(name)
            finally:
                SLIP[0] = None
        yield question, cases, answer


def questions(seed, count, answer, kind='pet'):
    """(question, answer(question), cases) for any function `answer`. Nothing is compared."""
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
    import image_places
    bad = 0
    for kind in kinds:
        seen, reached, different = Counter(), Counter(), 0
        for question, cases, answer in made(seed, count, kind):
            seen.update(set(cases))
            reached['refused' if 'refused' in answer else 'answered'] += 1
            got = image_places.answer(question)
            if got != answer or question['question'] == 'pet of a month' and 'refused' not in answer and image_places.may_be_undecided(question) != may_be_undecided(question):
                different += 1
                if different < 3:
                    print('DIFFERENT', json.dumps(question)[:1500], got, answer)
        wanted = cases_of(kind)
        seldom = [name for name in wanted if seen[name] * 2000 < 20 * count and not (kind == 'large' and seen[name])]
        print(f'{kind}, seed {seed}: {dict(reached)}, {different} different, {len(wanted)} cases, the rarest {min((seen[name], name) for name in wanted)}', flush=True)
        for name in wanted:
            if name in seldom or '--cases' in sys.argv:
                print(f'  {seen[name]:5} {name}' + ('   TOO SELDOM' if name in seldom else ''))
        bad += different + len(seldom)
    return bad > 0


if __name__ == '__main__':
    sys.exit(main())
