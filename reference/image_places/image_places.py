"""The place of a pixel, its cells of weather, and its zone: a plain program for experiments/coverage/images/rule_11.md.

    answer(question)    the answer, or {'refused': name}

README.md gives the form of a question and of its answer. Every number is a whole number or an exact fraction. The
cosine is kept between two bounds, which are made closer until they decide.
"""
import re
import sys
from fractions import Fraction
from math import ceil, floor

LAST_DAY = 84_005
DAY = 86_400_000
HALF_DAY = DAY // 2
MILLION, BILLION = 10**6, 10**9
WEATHER, LEAF = 10**18, 10**9
NAMES = ['MSAVI', 'NDMI', 'NDVI', 'NDWI', 'SAVI', 'NDBI', 'NDIIB7', 'Albedo', 'LST',
         'Rainf_tavg', 'RootMoist_inst', 'SoilMoi0_10cm_inst', 'CanopInt_inst', 'AvgSurfT_inst', 'Qair_f_inst', 'Wind_f_inst', 'Psurf_f_inst', 'SoilTMP0_10cm_inst',
         'Qsb_acc', 'Swnet_tavg', 'Lwnet_tavg', 'Qg_tavg', 'Qh_tavg', 'Qle_tavg', 'SWdown_f_tavg', 'Tair_f_inst']

# A number that is used, and one that is not. `is_plain` looks at the points of the second kind.
USED, PLAIN = r'-?[0-9]+(?:\.[0-9]+)?', r'[0-9.]+'
ROOT = re.compile(rf'1\) root ({PLAIN}) ({PLAIN}) (-?{PLAIN}) \(({PLAIN})\)( \*)?')
LINE = re.compile(rf'( *)([1-9][0-9]*)\) ([^ ]+) (<=|>) ({USED}) ({PLAIN}) ({PLAIN}) (-?{PLAIN})( \*)?')
sys.set_int_max_str_digits(0)                            # the number of a node doubles with each step down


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


def windows_of(way):
    """The windows, or a refusal with Window or Size."""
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


# ------------------------------------------------ the position (section 2)

def degrees_of(position):
    """Longitude and latitude as exact fractions, or a refusal."""
    if position['way'] == 'point':
        x, y, under = (position[name] for name in ('x', 'y', 'under'))
        refuse_if(outside(under, 1, 10**18), 'Position')
        found = Fraction(x, under), Fraction(y, under)
    elif position['way'] == 'grid':
        west, north, size, under, column, row = (position[name] for name in ('west', 'north', 'size', 'under', 'column', 'row'))
        refuse_if(outside(under, 1, 10**18) or outside(size, 1, 10**18) or outside(column, 0, 10**7) or outside(row, 0, 10**7), 'Position')
        found = Fraction(2 * west + (2 * column + 1) * size, 2 * under), Fraction(2 * north - (2 * row + 1) * size, 2 * under)
    else:
        raise ValueError('no question')
    refuse_if(outside(found[0], -180, 180) or outside(found[1], -60, 60), 'Position')
    return found


GRIDS = {'degree': (360, 180), 'quarter': (1_440, 600), 'modis': (86_400, 43_200)}


def is_wrong_block(block, columns, rows):
    column, row, width, height = block
    return outside(width, 1, 400) or outside(height, 1, 400) or outside(column, 0, columns - width) or outside(row, 0, rows - height)


def cell_of(block, column, row):
    """Where the numbers of the block have this cell, or None when the block has not got it."""
    first, top, width, height = block
    if outside(column, first, first + width - 1) or outside(row, top, top + height - 1):
        return None
    return (row - top) * width + column - first


# ------------------------------------------------ the place between four cells (section 3)

def pi_between(p):
    """pi between two whole numbers of units of 2^-p, by 16 arctan(1/5) - 4 arctan(1/239)."""
    def arctan(n):
        one = total = (1 << p) // n
        k = 1
        while one:
            one //= n * n
            total += (-1)**k * (one // (2 * k + 1))
            k += 1
        return total, 2 * k + 2
    (one, wrong), (other, wrong_too) = arctan(5), arctan(239)
    return 16 * one - 4 * other - 16 * wrong - 4 * wrong_too, 16 * one - 4 * other + 16 * wrong + 4 * wrong_too


def cos_between(angle, p):
    """The cosine of an angle from 0 to 60 degrees between two fractions, about 2^-p apart."""
    n, d = angle.numerator, angle.denominator
    one, bounds = 1 << p, []
    low, high = pi_between(p)
    for x in (n * high // (180 * d) + 1, n * low // (180 * d)):
        square = x * x >> p
        term = total = one
        k = 0
        while term:
            term = term * square // ((k + 1) * (k + 2)) >> p
            k += 2
            total += -term if k % 4 else term
        bounds.append((total, 2 * k + 8))
    return Fraction(bounds[0][0] - bounds[0][1], one), Fraction(bounds[1][0] + bounds[1][1], one)


def column_between(longitude, latitude, p):
    """The column of the pixel in the grid of MODIS between two fractions, which are one where it is a fraction."""
    if longitude == 0 or latitude == 0:
        low = high = longitude
    elif abs(latitude) == 60:
        low = high = longitude / 2
    else:
        low, high = sorted(longitude * bound for bound in cos_between(abs(latitude), p))
    return 240 * (180 + low) - Fraction(1, 2), 240 * (180 + high) - Fraction(1, 2)


def weights_of(right, down):
    """Of the cells lower left, lower right, upper left and upper right."""
    return (1 - right) * down, right * down, (1 - right) * (1 - down), right * (1 - down)


def four_cells(k, r):
    return (k, r + 1), (k + 1, r + 1), (k, r), (k + 1, r)


def between(numbers, weights, short):
    """Rule 8, section 3, step 3."""
    top = under = Fraction(0)
    for v, weight in zip(numbers, weights):
        if weight == 0:
            continue
        if v is not None:
            top += weight * v
            under += weight
        elif short == 'none':
            return None
    return top / under if under else None


# ------------------------------------------------ evapotranspiration at full water, of a month (36)

def month_of(images, window, by, what, least):
    """Rule 1, section 5. `images` has for each image its first day, its span and whether it has a value. The answer is
    what each value is multiplied by, for the images that count, then the reason, n and C."""
    start, end = window
    belong = []
    for i, (d, s, known) in enumerate(images):
        c = max(0, min(d + s, end) - max(d, start)) if by == 'days' else s if start <= d < end else 0
        if c > 0:
            belong.append((i, known, s, c))
    known = [each for each in belong if each[1]]
    n, C = len(known), sum(c for _, _, _, c in known)
    if not known:
        return {}, 2 if belong else 1, 0, 0
    if by == 'days' and C < least:
        return {}, 3, n, C
    over = 1 if what == 'total' else C if by == 'days' else 8 * n
    return {i: Fraction(c, s * over) for i, _, s, c in known}, 0, n, C


CLOSEST = 4_000         # bits. A figure that is open with these is a tie by an equality of roots.


def pet_of_a_month(windows, position, block, images, lo, hi, short, by, what, least, a, b, wider=None):
    if short not in ('none', 'leave') or by not in ('start', 'days') or what not in ('total', 'mean') or len(block) != 4:
        raise ValueError('no question')
    list_of_windows = windows_of(windows)
    refuse_if(list_of_windows is None or len(images) > 1_000, 'Size')
    longitude, latitude = degrees_of(position)
    refuse_if(is_wrong_block(block, *GRIDS['modis']), 'Block')
    if any(len(numbers) != block[2] * block[3] for _, _, numbers in images):
        raise ValueError('no question')
    refuse_if(any(outside(d, 0, LAST_DAY) or outside(s, 1, 8) for d, s, _ in images) or any(d + s > after for (d, s, _), (after, _, _) in zip(images, images[1:])), 'Image')
    refuse_if(any(v is not None and outside(v, -MILLION, MILLION) for _, _, numbers in images for v in numbers) or outside(lo, -BILLION, BILLION) or outside(hi, -BILLION, BILLION) or lo > hi, 'Value')
    refuse_if(outside(least, 1, 366), 'Least')
    refuse_if(outside(a, 1, BILLION) or outside(b, 1, BILLION), 'Scale')

    line = 240 * (90 - latitude) - Fraction(1, 2)
    r = floor(line)
    p = 128 if wider is None else 256
    low, high = column_between(longitude, latitude, p)
    while floor(low) != floor(high):                    # no fraction, so never a whole number
        p *= 2
        low, high = column_between(longitude, latitude, p)
    k = floor(low)
    places = [cell_of(block, *cell) for cell in four_cells(k, r)]
    refuse_if(any(at is None and weight for at, weight in zip(places, weights_of(low - k if low == high else Fraction(1, 2), line - r))), 'Cells')
    cells = [(d, s, [None if at is None or numbers[at] is None or outside(numbers[at], lo, hi) else numbers[at] for at in places]) for d, s, numbers in images]

    down = line - r
    months = [month_of([(d, s, between(numbers, weights_of(low - k, down), short) is not None) for d, s, numbers in cells], window, by, what, least) for window in list_of_windows]
    needed = [weight > 0 for weight in weights_of(low - k, down)]
    # The value of an image with all its cells is A + B · `right`. The cells without a weight count as 0 there.
    straight = {}
    for i, (_, _, numbers) in enumerate(cells):
        if all(v is not None for v, asked in zip(numbers, needed) if asked):
            lower_left, lower_right, upper_left, upper_right = (v or 0 for v in numbers)
            straight[i] = down * lower_left + (1 - down) * upper_left, down * (lower_right - lower_left) + (1 - down) * (upper_right - upper_left)

    def figures(low, high):
        """For each window the figure from the smaller and from the larger sum, when `right` is from low - k to high - k."""
        others = {}
        for i, (_, _, numbers) in enumerate(cells):
            if i not in straight:
                one, other = (between(numbers, weights_of(bound - k, down), short) for bound in (low, high))
                if one is not None and one != other:    # whole numbers of units of 2^-p, so that sums stay short
                    one, other = Fraction(floor(min(one, other) * 2**p), 2**p), Fraction(ceil(max(one, other) * 2**p), 2**p)
                others[i] = one, other
        for factors, reason, _, _ in months:
            if reason:
                yield None, None
                continue
            A, B = (sum(factor * straight[i][j] for i, factor in factors.items() if i in straight) for j in (0, 1))
            sums = sorted(A + B * (bound - k) for bound in (low, high))
            yield tuple(nearest((sums[j] + sum(factor * others[i][j] for i, factor in factors.items() if i in others)) * a / b) for j in (0, 1))

    if wider is not None:
        if low == high:
            return [False] * len(list_of_windows)
        if floor(low - wider) != floor(high + wider):
            return [True] * len(list_of_windows)
        return [one != other for one, other in figures(low - wider, high + wider)]
    while True:
        found = list(figures(low, high))
        if p > CLOSEST or all(one == other for one, other in found):
            return {'k': k, 'r': r, 'windows': [[one, reason, n, C] if one == other else [None, 5, n, C] for (one, other), (_, reason, n, C) in zip(found, months)]}
        p *= 2
        low, high = column_between(longitude, latitude, p)


# ------------------------------------------------ stored trees (rule 8, section 3)

def is_wrong_node(node, own, count):
    if len(node) == 1:
        return outside(node[0], -LEAF, LEAF)
    feature, limit, first, second = node
    return outside(feature, 0, 25) or outside(limit, -WEATHER, WEATHER) or any(outside(to, own + 1, count - 1) for to in (first, second))


def is_wrong_tree(tree):
    if tree is None or outside(len(tree), 1, 100_000) or any(is_wrong_node(node, own, len(tree)) for own, node in enumerate(tree)):
        return True
    named = [to for node in tree if len(node) == 4 for to in node[2:]]
    return sorted(named) != list(range(1, len(tree)))    # each node but node 0 once


def is_plain(word):
    return word.count('.') <= 1 and word.strip('-') != '.'


def scaled(word, places):
    """The decimal number in units of its last allowed place, or None when it has more places."""
    whole, _, rest = word.partition('.')
    return None if len(rest) > places or not re.fullmatch(USED, word) else int(whole + rest.ljust(places, '0'))


def nodes_of(text, names):
    """The list of nodes that a text says, in the order of its lines, or None when the form is another one.

    `waiting` holds the lines that have to come, the next one last: the number of the node, its steps
    from the root, and its parent in the list. A split has the name and the limit of its first child
    until its second child is read."""
    if not text.endswith('\n'):
        return None
    lines = text[:-1].split('\n')
    waiting, nodes = [(1, 0, None)], []
    for line in lines:
        if not waiting:
            return None
        k, steps, parent = waiting.pop()
        found = (ROOT if k == 1 else LINE).fullmatch(line)
        if not found:
            return None
        if k == 1:
            *unused, value, inside, star = found.groups()
            unused.append(inside)
        else:
            blanks, number, name, sign, limit, *unused, value, star = found.groups()
            if len(blanks) != 2 * steps or number != str(k) or name not in names or sign != ('>' if k % 2 else '<='):
                return None
            if k % 2 == 0:
                nodes[parent] = [name, limit, len(nodes)]
            elif nodes[parent][:2] != [name, limit]:
                return None
            else:
                limit = scaled(limit, 9)
                if limit is None:
                    return None
                nodes[parent] = [names.index(name), limit, nodes[parent][2], len(nodes)]
        if not all(map(is_plain, [*unused, value])):
            return None
        if star:
            leaf = scaled(value, 6)
            if leaf is None:
                return None
            nodes.append([leaf])
        else:
            waiting += [(2 * k + 1, steps + 1, len(nodes)), (2 * k, steps + 1, len(nodes))]
            nodes.append(None)
    return None if waiting else nodes


def ratio(u, v):
    return Fraction(u - v, u + v) if u + v else Fraction(0)


def features_of(pixel, quantities):
    """The features 1 to 25. Feature 0 has a root and is None here."""
    b1, b2, b3, b4, b5, b6, b7, t = pixel
    return [None, ratio(b5, b6), ratio(b5, b4), ratio(b3, b5), Fraction(3 * (b5 - b4), 2 * (b5 + b4) + 1), ratio(b6, b5), ratio(b5, b7),
            Fraction(356 * b1 + 130 * b2 + 373 * b3 + 85 * b4 + 72 * b5 - 18, 1_016), Fraction(341_802 * t, 10**8) + 149, *(each / BILLION for each in quantities)]


def is_at_most(feature, limit, features, pixel):
    limit = Fraction(limit, BILLION)
    if feature:
        return features[feature] <= limit
    b4, b5 = pixel[3], pixel[4]
    s = 2 * b5 + 1 - 2 * limit
    return s <= 0 or s * s <= (2 * b5 - 1)**2 + 8 * b4


def number_of_tree(tree, features, pixel):
    at = 0
    while len(tree[at]) == 4:
        feature, limit, first, second = tree[at]
        at = first if is_at_most(feature, limit, features, pixel) else second
    return tree[at][0]


# ------------------------------------------------ the weather of a day at the pixel (section 4)

PARTS = {'code': (None, 64, 128, 191, 255), 'alike': (None, 1, 2, 3, 4)}
GROUPS = [[(column + i, row + j) for j in (0, 1) for i in (0, 1)] for row in (0, 2) for column in (0, 2)]


def cells_of_weather(position, block, cells):
    """The weights of the four cells, and where their numbers stand in the block: one place with `quarter`, and four
    groups of four with `degree`. A cell with the weight 0 is None. Refused as *Cells*."""
    longitude, latitude = position
    each = {'degree': 1, 'quarter': 4}[cells]
    C, L = each * (longitude + 180) - Fraction(1, 2), each * (90 - latitude) - Fraction(1, 2)
    k, r = floor(C), floor(L)
    weights, found = weights_of(C - k, L - r), []
    for (column, row), weight in zip(four_cells(k, r), weights):
        if weight == 0:
            found.append(None)
            continue
        groups = [[(column, row)]] if cells == 'quarter' else [[(4 * column + i, 4 * row + j) for i, j in group] for group in GROUPS]
        found.append([[cell_of(block, *cell) for cell in group] for group in groups])
        refuse_if(any(None in group for group in found[-1]), 'Cells')
    return weights, found


def mean(values):
    there = [v for v in values if v is not None]
    return Fraction(sum(there), len(there)) if there else None


def number_of_cell(numbers, groups, parts):
    """The number of a cell in one image."""
    if len(groups) == 1:
        return numbers[groups[0][0]]
    top = under = 0
    for group in groups:
        there = [numbers[at] for at in group if numbers[at] is not None]
        if there:
            weight = PARTS[parts][len(there)]
            top += Fraction(weight * sum(there), len(there))
            under += weight
    return top / under if under else None


def quantities_of(time, weather, weights, cells, parts, short):
    """The 17 quantities in billionths, each a fraction or None. None for all without an image in the 24 hours."""
    of_the_day = [quantities for t, quantities in weather if time - HALF_DAY <= t < time + HALF_DAY]
    if not of_the_day:
        return None
    return [between([None if groups is None else mean([number_of_cell(quantities[q], groups, parts) for quantities in of_the_day]) for groups in cells], weights, short) for q in range(17)]


def look_at_weather(block, cells, parts, weather, short):
    """What makes no question."""
    if short not in ('none', 'leave') or cells not in GRIDS or cells == 'modis' or parts not in PARTS or len(block) != 4 or any(len(quantities) != 17 for _, quantities in weather):
        raise ValueError('no question')


def refuse_weather(block, weather):
    refuse_if(is_wrong_block(block, *GRIDS['quarter']), 'Block')
    if any(len(numbers) != block[2] * block[3] for _, quantities in weather for numbers in quantities):
        raise ValueError('no question')
    refuse_if(any(v is not None and outside(v, -WEATHER, WEATHER) for _, quantities in weather for numbers in quantities for v in numbers), 'Weather')


def refuse_times(times, weather, low, high):
    moments = [t for t, _ in weather]
    refuse_if(any(outside(t, low, high) for t in times + moments) or any(t >= after for t, after in zip(moments, moments[1:])), 'Time')


# ------------------------------------------------ the zone (section 5, and rule 1 of the places, section 2)

UNIT = 10**15


def edges_of(outline):
    return [(corner, ring[(i + 1) % len(ring)]) for part in outline for ring in part for i, corner in enumerate(ring)]


def side_of(p, q, at):
    """Above 0 when `at` is on the left of the way from p to q, and 0 on the line."""
    return (q[0] - p[0]) * (at[1] - p[1]) - (q[1] - p[1]) * (at[0] - p[0])


def is_within(p, q, at):
    """Whether a point of the line through p and q is between them."""
    return min(p[0], q[0]) <= at[0] <= max(p[0], q[0]) and min(p[1], q[1]) <= at[1] <= max(p[1], q[1])


def do_meet(one, other):
    """Whether two edges have a point in common."""
    (p, q), (s, t) = one, other
    a, b, c, d = side_of(p, q, s), side_of(p, q, t), side_of(s, t, p), side_of(s, t, q)
    if (a > 0 > b or a < 0 < b) and (c > 0 > d or c < 0 < d):
        return True
    return a == 0 and is_within(p, q, s) or b == 0 and is_within(p, q, t) or c == 0 and is_within(s, t, p) or d == 0 and is_within(s, t, q)


def is_in(at, outline):
    """In at least one part, that is in an odd number of its rings."""
    x, y = at
    for part in outline:
        inside = False
        for ring in part:
            for i, (x1, y1) in enumerate(ring):
                x2, y2 = ring[(i + 1) % len(ring)]
                if (y1 > y) != (y2 > y) and ((x1 - x) * (y2 - y1) + (y - y1) * (x2 - x1)) * (1 if y2 > y1 else -1) > 0:
                    inside = not inside
        if inside:
            return True
    return False


def box_of(edge):
    (x1, y1), (x2, y2) = edge
    return min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2)


def do_touch(one, other):
    """Edges are compared only where their rectangles can meet. When no two edges meet, a ring is as a whole in the
    other outline or out of it, so its first corner is enough."""
    sides, others = ([(box_of(edge), edge) for edge in edges_of(outline)] for outline in (one, other))
    if not sides or not others:
        return False
    for _ in range(2):                              # only what lies in the rectangle around the other outline
        west, south, east, north = min(box[0] for box, _ in others), min(box[1] for box, _ in others), max(box[2] for box, _ in others), max(box[3] for box, _ in others)
        sides = [(box, edge) for box, edge in sides if box[0] <= east and box[2] >= west and box[1] <= north and box[3] >= south]
        if not sides:                               # so no edges meet, but one can be in the other
            break
        sides, others = others, sides
    sides.sort()
    others.sort()
    first, second, open_ones, open_others = 0, 0, [], []
    while first < len(sides) or second < len(others):
        if second == len(others) or first < len(sides) and sides[first][0] <= others[second][0]:
            box, edge = sides[first]
            first += 1
            mine, theirs = open_ones, open_others
        else:
            box, edge = others[second]
            second += 1
            mine, theirs = open_others, open_ones
        theirs[:] = [each for each in theirs if each[0][2] >= box[0]]
        if any(other_box[1] <= box[3] and other_box[3] >= box[1] and do_meet(edge, other_edge) for other_box, other_edge in theirs):
            return True
        mine.append((box, edge))
    return any(is_in(ring[0], other) for part in one for ring in part if ring) or any(is_in(ring[0], one) for part in other for ring in part if ring)


def is_wrong_outline(outline):
    return any(outside(x, -180 * UNIT, 180 * UNIT) or outside(y, -60 * UNIT, 60 * UNIT) for part in outline for ring in part for x, y in ring)


# ------------------------------------------------ evapotranspiration of a day (34) and of a month (35)

def trees_of(trees):
    """The trees as lists of nodes, or a refusal."""
    if any(type(tree) is list and any(len(node) not in (1, 4) for node in tree) for tree in trees):
        raise ValueError('no question')
    refuse_if(outside(len(trees), 1, 1_000), 'Tree')
    trees = [nodes_of(tree, NAMES) if type(tree) is str else tree for tree in trees]
    refuse_if(any(map(is_wrong_tree, trees)), 'Tree')
    return trees


def mean_of_trees(trees, pixel, quantities):
    features = features_of(pixel, quantities)
    return Fraction(sum(number_of_tree(tree, features, pixel) for tree in trees), len(trees))


def is_wrong_pixel(pixel):
    return any(v is not None and outside(v, 0, 65_535) for v in pixel)


def evapotranspiration_of_a_day(time, pixel, position, block, cells, parts, weather, area, zones, forests, short, a, b):
    look_at_weather(block, cells, parts, weather, short)
    if len(pixel) != 8:
        raise ValueError('no question')
    refuse_if(len(weather) > 100 or len(zones) > 100 or len(forests) > 20 or sum(len(ring) for outline in [area] + [outline for _, outline in zones] for part in outline for ring in part) > MILLION, 'Size')
    refuse_if(is_wrong_pixel(pixel), 'Scene')
    refuse_times([time], weather, -10**14, 10**14)
    position = degrees_of(position)
    refuse_weather(block, weather)
    weights, places = cells_of_weather(position, block, cells)
    refuse_if(is_wrong_outline(area) or any(is_wrong_outline(outline) for _, outline in zones), 'Outline')
    for numbers in ([number for number, _ in zones], [number for number, _ in forests]):
        refuse_if(any(outside(number, 1, 100) for number in numbers) or len(set(numbers)) < len(numbers), 'Zone')
    forests = {number: trees_of(trees) for number, trees in forests}
    refuse_if(outside(a, 1, BILLION) or outside(b, 1, BILLION), 'Scale')

    zone = next((number for number, outline in zones if do_touch(area, outline)), None)
    quantities = quantities_of(time, weather, weights, places, parts, short)
    reason = 1 if zone is None else 2 if zone not in forests else 3 if None in pixel else 4 if quantities is None else 5 if None in quantities else 0
    return {'figure': None if reason else nearest(mean_of_trees(forests[zone], pixel, quantities) * a / b), 'reason': reason, 'zone': zone}


def evapotranspiration_of_a_month(windows, scenes, block, cells, parts, weather, trees, short, a, b):
    look_at_weather(block, cells, parts, weather, short)
    if any(len(pixel) != 8 for _, pixel, _ in scenes):
        raise ValueError('no question')
    list_of_windows = windows_of(windows)
    refuse_if(list_of_windows is None or len(scenes) > 400 or len(weather) > 5_000, 'Size')
    refuse_if(any(is_wrong_pixel(pixel) for _, pixel, _ in scenes), 'Scene')
    refuse_times([time for time, _, _ in scenes], weather, 0, 10**13)
    positions = [degrees_of(position) for _, _, position in scenes]
    refuse_weather(block, weather)
    places = [cells_of_weather(position, block, cells) for position in positions]
    trees = trees_of(trees)
    refuse_if(outside(a, 1, BILLION) or outside(b, 1, BILLION), 'Scale')

    values = []
    for (time, pixel, _), (weights, those) in zip(scenes, places):
        quantities = None if None in pixel else quantities_of(time, weather, weights, those, parts, short)
        values.append((time, None if quantities is None or None in quantities else mean_of_trees(trees, pixel, quantities)))
    found = []
    for start, end in list_of_windows:
        inside = [v for time, v in values if start * DAY <= time < end * DAY]
        there = [v for v in inside if v is not None]
        found.append([nearest(sum(there) / len(there) * a / b) if there else None, 0 if there else 2 if inside else 1, len(inside), len(there)])
    return {'windows': found}


# ------------------------------------------------ all together

QUESTIONS = {'pet of a month': pet_of_a_month, 'evapotranspiration of a day': evapotranspiration_of_a_day, 'evapotranspiration of a month': evapotranspiration_of_a_month}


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
    """For each window of a `pet of a month` that is not refused, whether the rule allows a program to answer `M` with
    reason 5: a whole number, or a column with another figure, lies within 10^-30 of the column."""
    return pet_of_a_month(**{name: v for name, v in question.items() if name != 'question'}, wider=Fraction(1, 10**30))
