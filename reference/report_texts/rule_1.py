"""Figures in the texts of the watershed and tehsil reports: a plain program for
experiments/coverage/report_texts/rule_1.md, with a function for each of the sections 3 to 12.

A cell is a pair [value, reason], and so is a figure of an answer. The value is M when the reason is
not 0. An absent list is 'absent'. In section 12 a value is a pair [a, b] for a / b.

A limit of size that is too large for a test with real lists is an argument `most_...`, with the
value of the words as its default. What the words do not describe at all, such as a line of three
cells, is a ValueError and not a refusal.
"""
from fractions import Fraction
from math import floor, isqrt

M = 'M'                   # a mark that no number is equal to
ABSENT = 'absent'
KNOWN, NO_LAYER, NO_LINE, DIFFER, BLANK, NO_ANSWER = range(6)
MILLION = 1_000_000

AREA = (0, 10**14)
LENGTH = (0, 10**10)
LONGITUDE = (-180 * 10**9, 180 * 10**9)
LATITUDE = (-90 * 10**9, 90 * 10**9)
SHARE = (0, MILLION)
WEEKS = (0, 100)
AMOUNT = (-10**14, 10**14)

COMPARE = {
    '=': lambda x, l: x == l,
    '≠': lambda x, l: x != l,
    '>': lambda x, l: x > l,
    '<': lambda x, l: x < l,
    '≥': lambda x, l: x >= l,
    '≤': lambda x, l: x <= l,
}


class Refused(Exception):
    def __init__(self, reason):
        super().__init__(reason)
        self.reason = reason


# ---------------------------------------------------------------- section 1

def nearest(a, b=1):
    """R(a, b): the nearest whole number, and a half goes up."""
    return floor(Fraction(a) / b + Fraction(1, 2))


def outside(x, limits):
    return not limits[0] <= x <= limits[1]


# ---------------------------------------------------------------- section 2

def first_missing(cells):
    """The reason of the first missing cell, and 0 when all are known."""
    return next((reason for _, reason in cells if reason != KNOWN), KNOWN)


def figure(cells, value):
    """A figure that names these cells. `value` is called when all are known, and gives None for no
    answer."""
    missing = first_missing(cells)
    if missing:
        return [M, missing]
    result = value()
    return [M, NO_ANSWER] if result is None else [result, KNOWN]


def figure_of_list(cells, gaps, value):
    """A figure over a list with gaps. `value` gets the known values, of which there is at least one."""
    known = [v for v, reason in cells if reason == KNOWN]
    missing = first_missing(cells)
    if missing and (gaps == 'strict' or not known):
        return [M, missing]
    return figure([], lambda: value(known) if known else None)


# ---------------------------------------------------------------- section 13

def refuse_first(*reasons):
    """Each reason is a name and a function that says whether it holds."""
    for name, holds in reasons:
        if holds():
            raise Refused(name)


def is_wrong(cell, limits):
    value, reason = cell
    return (outside(reason, (0, 5)) or (value == M) != (reason != KNOWN)
            or (value != M and outside(value, limits)))


def any_wrong(cells, limits):
    return any(is_wrong(cell, limits) for cell in cells)


# ---------------------------------------------------------------- section 3

def group_share(members, op, limit, quorum, edge, gaps, most_members=10_000_000):
    c, d = quorum
    refuse_first(
        ('Argument', lambda: op not in COMPARE or outside(limit, AMOUNT) or outside(d, (1, 1_000))
         or outside(c, (0, d)) or edge not in ('at_least', 'above') or gaps not in ('strict', 'skip')),
        ('Size', lambda: members != ABSENT and len(members) > most_members),
        ('Range', lambda: members != ABSENT and any_wrong(members, AMOUNT)))
    if members == ABSENT:
        return {name: [M, NO_LAYER] for name in ('n', 'k', 'h', 'share', 'enough')}

    def holding(known):
        return sum(COMPARE[op](x, limit) for x in known)

    def enough(known):
        h, k = holding(known), len(known)
        return int(h * d >= c * k if edge == 'at_least' else h * d > c * k)

    known = [v for v, reason in members if reason == KNOWN]
    return {'n': [len(members), KNOWN],
            'k': [len(known), KNOWN],
            'h': [holding(known), KNOWN],
            'share': figure_of_list(members, gaps, lambda known: nearest(MILLION * holding(known), len(known))),
            'enough': figure_of_list(members, gaps, enough)}


# ---------------------------------------------------------------- section 4

def arctan_bounds(n, terms):
    """Two fractions with arctan(1 / n) between them. The terms of the series get smaller and change
    their sign, so the value lies between two partial sums that follow each other."""
    before = total = Fraction(0)
    for j in range(terms + 1):
        before, total = total, total + Fraction((-1)**j, (2 * j + 1) * n**(2 * j + 1))
    return min(before, total), max(before, total)


def pi_bounds(terms):
    """Two fractions with pi between them, from pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    low_5, high_5 = arctan_bounds(5, terms)
    low_239, high_239 = arctan_bounds(239, terms)
    return 16 * low_5 - 4 * high_239, 16 * high_5 - 4 * low_239


def compactness(perimeter, area):
    refuse_first(('Range', lambda: is_wrong(perimeter, LENGTH) or is_wrong(area, AREA)))

    def hundredths():
        P, A = perimeter[0], area[0]
        if A == 0:
            return None

        def largest_k(pi):
            """The largest k with (2k - 1)^2 pi A <= 100 P^2, and 0 when there is none."""
            root = isqrt(floor(100 * P**2 / (pi * A)))
            return (root + 1) // 2

        terms = 2
        while True:
            low, high = pi_bounds(terms)
            if largest_k(low) == largest_k(high):     # k gets smaller or stays when pi gets larger
                return largest_k(low)
            terms *= 2

    return figure([perimeter, area], hundredths)


# ---------------------------------------------------------------- section 5

SIDES = {(0, 1): 1, (1, 1): 2, (1, 0): 3, (1, -1): 4, (0, -1): 5, (-1, -1): 6, (-1, 0): 7, (-1, 1): 8, (0, 0): 0}


def sign(x):
    return (x > 0) - (x < 0)


def side_of_centre(centre_longitude, centre_latitude, longitude, latitude, axis):
    refuse_first(
        ('Argument', lambda: axis not in ('centre', 'single')),
        ('Range', lambda: any_wrong([centre_longitude, longitude], LONGITUDE)
         or any_wrong([centre_latitude, latitude], LATITUDE)))

    def side():
        east = sign(longitude[0] - centre_longitude[0])
        north = sign(latitude[0] - centre_latitude[0])
        if axis == 'centre' and (east == 0 or north == 0):
            return 0
        return SIDES[east, north]

    return figure([centre_longitude, centre_latitude, longitude, latitude], side)


# ---------------------------------------------------------------- section 6

def largest_features(areas, least, top, most_features=1_000_000):
    refuse_first(
        ('Argument', lambda: outside(least, AREA) or outside(top, (0, 1_000_000))),
        ('Size', lambda: areas != ABSENT and len(areas) > most_features),
        ('Range', lambda: areas != ABSENT and any_wrong(areas, AREA)))
    if areas == ABSENT:
        return {**{name: [M, NO_LAYER] for name in ('features', 'large', 'missing', 'cut')}, 'places': []}
    large = [(area, place) for place, (area, reason) in enumerate(areas, 1) if reason == KNOWN and area >= least]
    large.sort(key=lambda feature: (-feature[0], feature[1]))
    chosen, left_out = large[:top], large[top:]
    cut = bool(chosen and left_out) and chosen[-1][0] == left_out[0][0]
    return {'features': [len(areas), KNOWN],
            'large': [len(large), KNOWN],
            'missing': [sum(reason != KNOWN for _, reason in areas), KNOWN],
            'cut': [int(cut), KNOWN],
            'places': [place for _, place in chosen]}


# ---------------------------------------------------------------- section 7
# Bounds of logarithms are whole numbers in units of 2^-bits.

def up(a, b):
    """a / b rounded up."""
    return -(-a // b)


def artanh_bounds(a, b, bits):
    """Bounds of artanh(a / b) for 0 <= a / b <= 1/3, which is the sum of z^(2j+1) / (2j+1). Each
    term is rounded down for the lower bound and up for the upper one."""
    if a == 0:
        return 0, 0
    low = high = 0
    power_low, power_high, odd = (a << bits) // b, up(a << bits, b), 1
    while power_high > 1:
        low += power_low // odd
        high += up(power_high, odd)
        power_low, power_high, odd = power_low * a**2 // b**2, up(power_high * a**2, b**2), odd + 2
    return low, high + 2        # the terms left out are at most 1 + 1/9 + 1/81 + ... units


def ln_bounds(a, b, bits):
    """Bounds of ln(a / b) for whole numbers a and b above 0."""
    twos = 0                    # a / b is 2^twos times the fraction that is left, from 2/3 to 4/3
    while 3 * a < 2 * b:
        a, twos = 2 * a, twos - 1
    while 3 * a > 4 * b:
        b, twos = 2 * b, twos + 1
    low, high = artanh_bounds(abs(a - b), a + b, bits)
    if a < b:
        low, high = -high, -low
    two = sorted(twos * half for half in artanh_bounds(1, 3, bits))      # ln 2 = 2 artanh(1/3)
    return 2 * (low + two[0]), 2 * (high + two[1])


def divergence_bounds(first, second, bits):
    """Two fractions with D between them, for two lists of shares with sums above 0."""
    S, T = sum(first), sum(second)
    low = high = 0
    for a, b in zip(first, second):
        u, v = a * T, b * S     # p and q times S * T
        for w in (u, v):
            if w > 0:
                least, most = ln_bounds(2 * w, u + v, bits)
                low, high = low + w * least, high + w * most
    scale = 2 * S * T << bits
    return Fraction(low, scale), Fraction(high, scale)


def mixes_differ(first, second, on, limit):
    S, T = sum(first), sum(second)
    if limit == 0:
        return any(a * T != b * S for a, b in zip(first, second))
    t = Fraction(limit, 1_000)
    border = t**2 if on == 'distance' else t
    bits = 16
    while True:
        low, high = divergence_bounds(first, second, bits)
        if low > border:
            return True
        if high <= border:
            return False
        bits *= 2


def two_largest(cells):
    """The number of the largest, that of the second, and how many are as large as the largest."""
    if first_missing(cells):
        return {name: [M, first_missing(cells)] for name in ('largest', 'second', 'equal')}
    shares = [share for share, _ in cells]
    order = sorted(range(1, 6), key=lambda number: (-shares[number - 1], number))

    def answer(value):
        return figure(cells, lambda: value if sum(shares) > 0 else None)

    return {'largest': answer(order[0]), 'second': answer(order[1]), 'equal': answer(shares.count(max(shares)))}


def landforms(watershed, tehsil, on, limit):
    refuse_first(
        ('Argument', lambda: on not in ('distance', 'divergence') or outside(limit, (0, 1_000))),
        ('Size', lambda: len(watershed) != 5 or len(tehsil) != 5),
        ('Range', lambda: any_wrong(watershed + tehsil, SHARE)))

    def differ():
        first, second = [share for share, _ in watershed], [share for share, _ in tehsil]
        if sum(first) == 0 or sum(second) == 0:
            return None
        return int(mixes_differ(first, second, on, limit))

    return {'differ': figure(watershed + tehsil, differ),
            'watershed': two_largest(watershed),
            'tehsil': two_largest(tehsil)}


# ---------------------------------------------------------------- section 8

def parts_and_rest(parts, whole, op, limit):
    refuse_first(
        ('Argument', lambda: op not in COMPARE or outside(limit, (0, 10**16))),
        ('Size', lambda: outside(len(parts), (1, 100))),
        ('Range', lambda: any_wrong([*parts, whole], AREA)))
    s = None if first_missing(parts) else sum(area for area, _ in parts)
    T = whole[0]
    rest = None if first_missing([*parts, whole]) else max(T - s, 0)

    def share(area):
        return None if T == 0 else nearest(MILLION * area, T)

    return {'sum': figure(parts, lambda: s),
            'alert': figure(parts, lambda: int(COMPARE[op](s, limit))),
            'rest': figure([*parts, whole], lambda: rest),
            'over': figure([*parts, whole], lambda: int(s > T)),
            'shares': [figure([part, whole], lambda: share(part[0])) for part in parts],
            'share_of_sum': figure([*parts, whole], lambda: share(s)),
            'share_of_rest': figure([*parts, whole], lambda: share(rest))}


# ---------------------------------------------------------------- section 9

def drought_years(lines, weeks, edge, gaps, limit, ratio, on):
    """The figures of a group are triples: value, reason, and the number of years that are used."""
    if any(len(line) != 4 for line in lines):
        raise ValueError('a year has four cells')
    refuse_first(
        ('Argument', lambda: outside(weeks, WEEKS) or edge not in ('at_least', 'above')
         or gaps not in ('strict', 'skip') or outside(limit, (0, 10**14))
         or ratio not in ('sums', 'years') or on not in ('percent', 'amount')),
        ('Size', lambda: len(lines) > 200),
        ('Range', lambda: any(any_wrong(line[:2], WEEKS) or any_wrong(line[2:], AMOUNT) for line in lines)))

    no_weeks = first_missing([cell for line in lines for cell in line[:2]]) if gaps == 'strict' else KNOWN
    groups = {'drought': [], 'other': []}
    apart = 0
    for moderate, severe, a, b in lines:
        if first_missing([moderate, severe]):
            apart += 1
            continue
        together = moderate[0] + severe[0]
        is_drought = together >= weeks if edge == 'at_least' else together > weeks
        groups['drought' if is_drought else 'other'].append((a, b))

    def used_by(group, columns):
        """The values in these columns of the years in which all of them are known."""
        years = [[year[column] for column in columns] for year in groups[group]]
        return [[value for value, _ in year] for year in years if not first_missing(year)]

    def exact(group, columns, value):
        """A figure of a group before it is rounded. `value` gets the used years, at least one."""
        used = used_by(group, columns)
        missing = first_missing([year[column] for year in groups[group] for column in columns])
        if no_weeks:
            return [M, no_weeks]
        if missing and (gaps == 'strict' or not used):
            return [M, missing]
        return figure([], lambda: value(used) if used else None)

    def mean(used):
        return Fraction(sum(value for value, in used), len(used))

    def part(used):
        if ratio == 'sums':
            total = sum(a for a, _ in used)
            return Fraction(MILLION * sum(b for _, b in used), total) if total > 0 else None
        each = [Fraction(b, a) for a, b in used if a > 0]
        return MILLION * sum(each) / len(each) if each else None

    def drop(used):
        total = sum(a for a, _ in used)
        return Fraction(MILLION * (total - sum(b for _, b in used)), total) if total > 0 else None

    def loss(used):
        return Fraction(sum(a - b for a, b in used), len(used))

    def rounded(figure_, change=nearest):
        value, reason = figure_
        return [value if reason else change(value), reason]

    A, B, BOTH = (0,), (1,), (0, 1)
    answer = {'apart': apart}
    for group in groups:
        answer[group] = {
            'years': len(groups[group]),
            'mean_a': rounded(exact(group, A, mean)) + [len(used_by(group, A))],
            'sign': rounded(exact(group, A, mean), sign) + [len(used_by(group, A))],
            'mean_b': rounded(exact(group, B, mean)) + [len(used_by(group, B))],
            'part': rounded(exact(group, BOTH, part)) + [len(used_by(group, BOTH))],
            'drop': rounded(exact(group, BOTH, drop)) + [len(used_by(group, BOTH))]}

    means = exact('drought', A, mean), exact('other', A, mean)
    in_drought, in_others = means[0][0], means[1][0]
    contrast = None if first_missing(means) else in_others - in_drought
    answer['less'] = figure(means, lambda: nearest(contrast))
    answer['strong'] = figure(means, lambda: int(contrast > limit))
    answer['percent'] = figure(means, lambda: nearest(MILLION * contrast, in_others) if in_others > 0 else None)
    measure = drop if on == 'percent' else loss
    both = exact('drought', BOTH, measure), exact('other', BOTH, measure)
    answer['harder'] = figure(both, lambda: sign(both[0][0] - both[1][0]))
    return answer


# ---------------------------------------------------------------- section 10

def groundwater(balance, trend, aquifer, stage, zero, flat):
    refuse_first(
        ('Argument', lambda: zero not in ('plus', 'own') or flat not in ('falling', 'own')),
        ('Range', lambda: is_wrong(balance, AMOUNT) or is_wrong(trend, (-1, 1))
         or is_wrong(aquifer, (0, 1)) or is_wrong(stage, (0, 4))))

    def state():
        row = 1 - sign(balance[0])        # 0 for a balance above 0, 1 for 0, 2 below
        column = 1 - trend[0]             # 0 improves, 1 no trend, 2 gets worse
        if row == 1 and zero == 'plus':
            row = 0
        if column == 1 and flat == 'falling':
            column = 2
        return 3 * row + column + 1

    hard_rock = aquifer == [0, KNOWN]
    return {'state': figure([balance, trend], state),
            'extraction': [0, KNOWN] if hard_rock
            else figure([aquifer, stage], lambda: stage[0] + 1 if stage[0] < 4 else None)}


# ---------------------------------------------------------------- section 11

def latest_year(cells, w, filled, years, sums, most_watersheds=100_000):
    """`cells[i][f][y]` is the cell of watershed i + 1, column f + 1 and year y + 1."""
    W = len(cells)
    F = len(cells[0]) if cells else 0
    Y = len(cells[0][0]) if F else 0
    if any(len(columns) != F or any(len(column) != Y for column in columns) for columns in cells):
        raise ValueError('all watersheds have the same columns and years')
    refuse_first(
        ('Argument', lambda: outside(w, (1, W)) or filled not in ('nonzero', 'known')
         or years not in ('own', 'common')
         or any(outside(f, (1, F)) for columns in sums for f in columns)
         or any(len(set(columns)) < len(columns) for columns in sums)),
        ('Size', lambda: W > most_watersheds or outside(F, (1, 20)) or outside(Y, (1, 100))
         or len(sums) > 20 or any(columns == [] for columns in sums)),
        ('Range', lambda: any(any_wrong(column, AMOUNT) for columns in cells for column in columns)))

    def is_filled(f, y):
        there = [columns[f][y] for columns in cells]
        return any(reason == KNOWN and (filled == 'known' or value != 0) for value, reason in there)

    def last(is_good):
        """The last year, from 1 on, for which this holds, and 0 when there is none."""
        return max((y + 1 for y in range(Y) if is_good(y)), default=0)

    if years == 'own':
        year_of = [last(lambda y: is_filled(f, y)) for f in range(F)]
    else:
        year_of = [last(lambda y: all(is_filled(f, y) for f in range(F)))] * F
    figures = []
    for f, year in enumerate(year_of):
        if year:
            figures.append(list(cells[w - 1][f][year - 1]))
        else:
            no_layer = all(reason == NO_LAYER for columns in cells for _, reason in columns[f])
            figures.append([M, NO_LAYER if no_layer else NO_ANSWER])
    return {'years': year_of,
            'figures': figures,
            'sums': [figure([figures[f - 1] for f in columns], lambda: sum(figures[f - 1][0] for f in columns))
                     for columns in sums]}


# ---------------------------------------------------------------- section 12

FAR = 10**300


def is_wrong_fraction(pair):
    a, b = pair
    return outside(a, (-FAR, FAR)) or outside(b, (1, FAR))


def is_wrong_figure_cell(cell):
    """M stands in place of the whole fraction."""
    value, reason = cell
    return (outside(reason, (0, 5)) or (value == M) != (reason != KNOWN)
            or (value != M and is_wrong_fraction(value)))


def patterns(kinds, watersheds, table, unknown, most_watersheds=100_000, most_figures=1_000, most_cells=10_000):
    """`kinds` has 'one' or 'any' for each figure. A watershed is a list with one entry for each
    figure: a cell for `one`; a list of cells, or the reason alone when it is absent, for `any`. A
    pattern is {'counted': 0 or 1, 'conditions': [[number of a figure, op, [a, b]], ...]}."""
    F = len(kinds)
    if any(len(figures) != F for figures in watersheds):
        raise ValueError('all watersheds have the same figures')
    conditions = [condition for pattern in table for condition in pattern['conditions']]
    singles = [figures[f] for figures in watersheds for f in range(F) if kinds[f] == 'one']
    lists = [figures[f] for figures in watersheds for f in range(F) if kinds[f] == 'any']
    absent = [there for there in lists if isinstance(there, int)]
    lists = [there for there in lists if not isinstance(there, int)]
    refuse_first(
        ('Argument', lambda: unknown not in ('open', 'fails') or any(kind not in ('one', 'any') for kind in kinds)
         or any(pattern['counted'] not in (0, 1) for pattern in table)
         or any(outside(number, (1, F)) or op not in COMPARE or is_wrong_fraction(limit)
                for number, op, limit in conditions)),
        ('Size', lambda: len(watersheds) > most_watersheds or outside(F, (1, most_figures)) or len(table) > 100
         or any(outside(len(pattern['conditions']), (1, 20)) for pattern in table)
         or any(len(there) > most_cells for there in lists)),
        ('Range', lambda: any(outside(reason, (1, 5)) for reason in absent)
         or any(is_wrong_figure_cell(cell) for cell in singles)
         or any(is_wrong_figure_cell(cell) for there in lists for cell in there)))

    def condition_state(figures, condition):
        """'holds', 'fails', or the reason for which it is unknown."""
        number, op, limit = condition
        there = figures[number - 1]
        if kinds[number - 1] == 'one':
            there = [there]
        elif isinstance(there, int):
            return there
        if any(COMPARE[op](Fraction(*value), Fraction(*limit)) for value, reason in there if reason == KNOWN):
            return 'holds'
        return first_missing(there) or 'fails'

    def pattern_state(states):
        if 'fails' in states:
            return [0, KNOWN]
        reasons = [state for state in states if state != 'holds']
        return [M, reasons[0]] if reasons else [1, KNOWN]

    answers = []
    for figures in watersheds:
        states, holding = [], []
        for pattern in table:
            of_conditions = [condition_state(figures, condition) for condition in pattern['conditions']]
            if unknown == 'fails':
                of_conditions = [state if state == 'holds' else 'fails' for state in of_conditions]
            states.append(pattern_state(of_conditions))
            holding.append(of_conditions.count('holds'))
        counted = [state for state, pattern in zip(states, table) if pattern['counted'] == 1]
        answers.append({'patterns': states,
                        'holding': holding,
                        'intensity': counted.count([1, KNOWN]),
                        'unknown': sum(reason != KNOWN for _, reason in counted)})
    return answers


PUBLISHED_KINDS = ['one'] * 10 + ['any'] * 2 + ['one']


def published_table(hectare=100_000_000):
    """The published table. `hectare` is the size of one in the unit of the areas."""
    def pattern(counted, *conditions):
        return {'counted': counted, 'conditions': [[number, op, [a, b]] for number, op, a, b in conditions]}
    return [
        pattern(1, (1, '≠', 0, 1), (2, '=', -1, 1)),
        pattern(1, (3, '≥', 2, 1), (4, '≥', 2, 1)),
        pattern(1, (5, '<', 30, 100), (6, '=', -1, 1)),
        pattern(1, (7, '>', 30 * hectare, 1), (8, '>', 30 * hectare, 1)),
        pattern(1, (9, '>', 50 * hectare, 1)),
        pattern(1, (10, '≥', 1, 1)),
        pattern(0, (11, '>', 17, 1), (12, '>', 33, 1)),
        pattern(0, (13, '<', 100, 1))]
