"""The indicators of a watershed from its own figures: a plain program for
experiments/coverage/report_indicators/rule_1.md, with a function for each section.

All numbers are int, or Fraction on the way, and nothing is ever a float.
A layer is None when it is absent, else a list of lines. A line is (key, field, field, ...),
with the fields in the order in which the section names them. `M` is a missing value.
A figure is (value, reason), and a list with gaps gives (value, reason, k, n).
Every function that can refuse raises Refused with the reason of the words.
`W` is the number of watersheds of the tehsil, and `w` the one that is asked for.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from math import floor

M = -1_000_000_000_000
KNOWN, NO_LAYER, NO_LINE, DIFFER, BLANK, NO_ANSWER, NO_NAME = range(7)

HECTARE = 100_000_000                 # cm2
MOST_AREA = 10**14
MOST_LENGTH = 10**10
MOST_FIRES = 10**9
MOST_NUTRIENT = 10**9
MOST_OLD_AREA = 10**10                # m2, section 11
MOST_LINES = 10_000_000
MOST_WATERSHEDS = 100_000
MOST_ENTRIES = 1_000
MOST_YEARS = 100
MOST_LABELS = 60

AREA = (0, MOST_AREA)                 # the range of a field
ANY = (None, None)                    # a field without a range

seen = Counter()                      # how often each branch was reached, for made_up.py


def note(name, reached=True):
    if reached:
        seen[name] += 1


class Refused(Exception):
    """The question is refused. The text is the reason."""


def refuse_unless(ok, reason):
    if not ok:
        raise Refused(reason)


def whole(v, low, high):
    """A whole number from low to high, where None is no limit."""
    return type(v) is int and (low is None or low <= v) and (high is None or v <= high)


def one_of(v, *allowed):
    return any(type(v) is type(a) and v == a for a in allowed)


# ---------------------------------------------------------------- section 1

def R(a, b):
    """The largest whole number that is at most a / b + 1/2."""
    exact = Fraction(a) / b
    note('R: exactly a half', exact.denominator == 2)
    return floor(exact + Fraction(1, 2))


# ---------------------------------------------------------------- section 2

def by_key(layer):
    """The lines of each key, or None for an absent layer."""
    if layer is None:
        return None
    lines = defaultdict(list)
    for line in layer:
        lines[line[0]].append(line)
    return lines


def cell(lines, key, field):
    """The value and the reason. `lines` is from by_key, and `field` counts from 1."""
    if lines is None:
        note('cell: no layer')
        return M, NO_LAYER
    if key not in lines:
        note('cell: no line')
        return M, NO_LINE
    values = [line[field] for line in lines[key]]
    note('cell: several lines', len(values) > 1)
    if any(v != values[0] for v in values):
        note('cell: differ')
        note('cell: a blank and a known value differ', M in values)
        return M, DIFFER
    if values[0] == M:
        note('cell: blank')
        note('cell: several lines, all blank', len(values) > 1)
        return M, BLANK
    note('cell: several lines, all the same known value', len(values) > 1)
    return values[0], KNOWN


def first_missing(cells):
    """The reason of the first missing cell, or 0 when all are known."""
    for _, reason in cells:
        if reason != KNOWN:
            return reason
    return KNOWN


def figure(cells, answer):
    """The figure that names these cells. `answer` gets their values, and gives None when
    there is no answer."""
    reason = first_missing(cells)
    if reason != KNOWN:
        return M, reason
    value = answer(*[v for v, _ in cells])
    return (M, NO_ANSWER) if value is None else (value, KNOWN)


def with_gaps(places, gaps, answer):
    """The figure over the places of a list. `answer` gets the list of the known values, and
    gives None when there is no answer."""
    known = [v for v, reason in places if reason == KNOWN]
    k, n = len(known), len(places)
    if n == 0:
        note('gaps: no place')
        return M, NO_ANSWER, k, n
    if k < n and gaps == 'strict':
        note('gaps: strict, one is missing')
        note('gaps: strict, a later one has another reason',
             len({reason for _, reason in places if reason != KNOWN}) > 1)
        return M, first_missing(places), k, n
    if k == 0:
        note('gaps: skip, all are missing')
        return M, places[0][1], k, n
    note('gaps: skip, some are missing', k < n)
    note('gaps: all are known', k == n)
    value = answer(known)
    if value is None:
        return M, NO_ANSWER, k, n
    return value, KNOWN, k, n


# What is refused, section 13. The callers go through it in its order: first all arguments,
# then all sizes, then all ranges.

def check_asked(W, w):
    refuse_unless(whole(W, None, None) and whole(w, 1, W), 'Argument')


def check_W(W):
    refuse_unless(whole(W, 1, MOST_WATERSHEDS), 'Size')


def check_lines(*layers):
    for layer in layers:
        refuse_unless(layer is None or len(layer) <= MOST_LINES, 'Size')


def check_entries(layer, most):
    """For a layer with one field, which is a list or M."""
    for _, entries in layer or []:
        refuse_unless(entries == M or len(entries) <= most, 'Size')


def in_range(v, limits):
    return whole(v, None, None) and (v == M or whole(v, *limits))


def check_ranges(layer, *limits):
    """The keys, and each field against its limits. A field can be a list."""
    for key, *fields in layer or []:
        refuse_unless(whole(key, 1, None), 'Range')
        if len(fields) != len(limits):
            raise ValueError(f'a line with {len(fields)} fields, not {len(limits)}')
        for v, limit in zip(fields, limits):
            for entry in v if isinstance(v, (list, tuple)) else [v]:
                refuse_unless(in_range(entry, limit), 'Range')


def cell_of(W, w, layer):
    """The cell of watershed w in a layer with one field, a number or a list."""
    check_asked(W, w)
    check_W(W)
    check_lines(layer)
    for _, v in layer or []:
        refuse_unless(not isinstance(v, (list, tuple)) or len(v) <= MOST_ENTRIES, 'Size')
    check_ranges(layer, ANY)
    return cell(by_key(layer), w, 1)


def read(column, marks):
    """The column with M for each blank, which is None, and for each mark."""
    refuse_unless(all(whole(m, None, None) and m != M for m in marks), 'Argument')
    note('read: blank', None in column)
    note('read: a mark', any(x in marks for x in column))
    return [M if x is None or x in marks else x for x in column]


def write(column, mark):
    """The column with the mark for each M. `mark` is None for `none`, and then a blank,
    also None, is written."""
    refuse_unless(mark is None or (whole(mark, None, None) and mark != M), 'Argument')
    refuse_unless(mark is None or mark not in column, 'Clash')
    note('write: a missing value as blank', mark is None and M in column)
    note('write: a missing value as a mark', mark is not None and M in column)
    return [mark if x == M else x for x in column]


# ---------------------------------------------------------------- section 3

def cropping_worse(W, w, farmland, crops, L, second):
    """Lines of `farmland`: key, fb, fs. Of `crops`: key, ds, td, ts, all."""
    check_asked(W, w)
    refuse_unless(whole(L, 0, MOST_AREA) and one_of(second, 'all', 'less'), 'Argument')
    check_W(W)
    check_lines(farmland, crops)
    check_ranges(farmland, AREA, AREA)
    check_ranges(crops, AREA, AREA, AREA, AREA)

    farmland, crops = by_key(farmland), by_key(crops)
    fb, fs = cell(farmland, w, 1), cell(farmland, w, 2)
    ds, td, ts, every = [cell(crops, w, field) for field in (1, 2, 3, 4)]

    def flag(fb, fs, *others):
        note('3: lost farmland exactly the limit', fb + fs == L)
        note('3: second area exactly the limit', sum(others) == L)
        note('3: only the lost farmland above the limit', fb + fs > L >= sum(others))
        note('3: only the second area above the limit', fb + fs <= L < sum(others))
        return 1 if fb + fs > L and sum(others) > L else 0

    second_area = [every] if second == 'all' else [ds, td, ts]
    return {'area': figure([fb, fs, ds, td, ts], lambda *parts: sum(parts)),
            'flag': figure([fb, fs] + second_area, flag)}


# ---------------------------------------------------------------- section 4

def tree_cover(W, w, gained, lost, part):
    """Lines of `gained`: key, up. Of `lost`: key, down, farm."""
    check_asked(W, w)
    refuse_unless(whole(part, 0, 100), 'Argument')
    check_W(W)
    check_lines(gained, lost)
    check_ranges(gained, AREA)
    check_ranges(lost, AREA, AREA)

    gained, lost = by_key(gained), by_key(lost)
    down = cell(lost, w, 1)
    return {'up': cell(gained, w, 1), 'down': down, 'farm': cell(lost, w, 2),
            'part of down': figure([down], lambda down: R(part * down, 100))}


# ---------------------------------------------------------------- section 5

TABLES = {
    'aquifer': {'hard rock': 0, 'alluvium': 1, 'alluvial': 1},
    'groundwater': {'safe': 0, 'semi critical': 1, 'critical': 2, 'over exploited': 3,
                    'not assessed': 4, 'not accessed': 4},
    'drainage': {'excessively drained': 0, 'somewhat excessively drained': 0,
                 'well drained': 1, 'moderately well drained': 1,
                 'poorly drained': 2, 'very poorly drained': 2,
                 'imperfectly drained': 3},
    'texture': {'sand': 0, 'loamy sand': 0, 'sandy loam': 0,
                'silt': 1, 'silt loam': 1, 'loam': 1,
                'sandy clay loam': 2, 'silty clay loam': 2, 'clay loam': 2,
                'clay (heavy)': 3, 'silty clay': 3, 'clay': 3, 'sandy clay': 3}}
LANDFORMS = {0: 'Broad Sloppy and Hilly', 1: 'Mostly Plains', 2: 'Mostly Hills and Valleys',
             3: 'Broad Plains and Slopes'}


def plain(text):
    """Steps 1 and 2. Only the letters A to Z change, and only the five signs are spaces."""
    letters = []
    for sign in text:
        if 'A' <= sign <= 'Z':
            sign = chr(ord(sign) + 32)
        elif sign in '-_\t\n\r':
            sign = ' '
        letters.append(sign)
    return ' '.join(word for word in ''.join(letters).split(' ') if word)


def code_of(name, table):
    """`name` is None when it is blank."""
    refuse_unless(type(table) is str and table in TABLES, 'Argument')
    if name is None:
        note('5: blank name')
        return M, BLANK
    text = plain(name)
    note('5: nothing is left', text == '')
    note('5: no data', text == 'no data')
    if text in ('', 'no data'):
        return M, BLANK
    if text not in TABLES[table]:
        note('5: no such name')
        note('5: a name of another table', any(text in names for names in TABLES.values()))
        return M, NO_NAME
    note('5: the exact name', text == name)
    note('5: another spelling of the name', text != name)
    return TABLES[table][text], KNOWN


def name_of_landform(number):
    if not whole(number, None, None):
        raise ValueError(f'{number!r} is not a whole number')
    if number == M:
        return M, BLANK
    if number not in LANDFORMS:
        return M, NO_NAME
    return LANDFORMS[number], KNOWN


# ---------------------------------------------------------------- section 6

def land_cover(W, w, n, cover, cropped, gaps):
    """Lines of `cover`: key, A, x1, ..., xn. Of `cropped`: key, C."""
    check_asked(W, w)
    refuse_unless(one_of(gaps, 'strict', 'skip'), 'Argument')
    check_W(W)
    check_lines(cover, cropped)
    refuse_unless(n <= MOST_YEARS, 'Size')
    check_ranges(cover, *[AREA] * (1 + n))
    check_ranges(cropped, AREA)

    cover, cropped = by_key(cover), by_key(cropped)
    A = cell(cover, w, 1)
    years = [cell(cover, w, 1 + i) for i in range(1, n + 1)]

    def share_of_years(known):
        note('6: a share above 100 percent', sum(known) > len(known) * A[0])
        return R(10_000 * sum(known), len(known) * A[0])

    if A[1] != KNOWN or A[0] == 0:
        k = sum(1 for _, reason in years if reason == KNOWN)
        note('6: A is 0', A[1] == KNOWN)
        note('6: A is 0 and a year is missing', A[1] == KNOWN and k < n)
        mean = M, A[1] or NO_ANSWER, k, n
    else:
        mean = with_gaps(years, gaps, share_of_years)
    return {'mean share': mean,
            'cropped share': figure([A, cell(cropped, w, 1)],
                                    lambda A, C: None if A == 0 else R(10_000 * C, A))}


# ---------------------------------------------------------------- section 7

def upstream_and_fires(W, w, upstream, fires, quiet):
    """Lines of `upstream`: key, a list or M. Of `fires`: key, fires."""
    check_asked(W, w)
    refuse_unless(one_of(quiet, 0, 1), 'Argument')
    check_W(W)
    check_lines(upstream, fires)
    check_entries(upstream, MOST_ENTRIES)
    check_ranges(upstream, ANY)
    check_ranges(fires, (0, MOST_FIRES))

    entries, reason = cell(by_key(upstream), w, 1)
    if reason != KNOWN:
        count = M, reason
    elif M in entries:
        note('7: a missing number in the list')
        count = M, BLANK
    else:
        note('7: empty list', len(entries) == 0)
        note('7: the watershed itself in the list', w in entries)
        note('7: a number twice', len(set(entries)) < len(entries))
        count = len(set(entries) - {w}), KNOWN

    burnt = cell(by_key(fires), w, 1)
    if quiet == 1 and burnt[1] == BLANK:
        note('7: a blank is no fire')
        burnt = 0, KNOWN
    return {'upstream': count, 'fires': burnt}


# ---------------------------------------------------------------- section 8

PERCENTS = (5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95)


def low_in_nutrient(W, w, soil, cropped, t, edge):
    """Lines of `soil`: key, v1, ..., v11. Of `cropped`: key, C."""
    check_asked(W, w)
    refuse_unless(whole(t, 0, MOST_NUTRIENT) and one_of(edge, 'with', 'below'), 'Argument')
    check_W(W)
    check_lines(soil, cropped)
    check_ranges(soil, *[(0, MOST_NUTRIENT)] * 11)
    check_ranges(cropped, AREA)

    soil = by_key(soil)
    values = [cell(soil, w, i) for i in range(1, 12)]
    C = cell(by_key(cropped), w, 1)

    def share(*v):
        """The exact percent and its bounds, or None when a value is less than the one before."""
        if any(v[i] < v[i - 1] for i in range(1, 11)):
            note('8: a value less than the one before')
            note('8: the same, and the cropped area is missing', C[1] != KNOWN)
            return None
        note('8: a value equal to the limit', t in v)
        note('8: two values equal to the limit', v.count(t) > 1)
        j = sum(1 for value in v if (value <= t if edge == 'with' else value < t))
        if j == 0:
            note('8: no value is low')
            return 0, 0, 5
        if j == 11:
            note('8: all values are low')
            return 100, 95, 100
        note('8: between two values')
        P, Pnext = PERCENTS[j - 1], PERCENTS[j]
        return P + (Pnext - P) * Fraction(t - v[j - 1], v[j] - v[j - 1]), P, Pnext

    def part(answer):
        """A figure from the exact percent and its bounds."""
        return lambda *v: None if share(*v) is None else answer(*share(*v))

    return {'percent': figure(values, part(lambda x, low, high: R(100 * x, 1))),
            'low bound': figure(values, part(lambda x, low, high: low)),
            'high bound': figure(values, part(lambda x, low, high: high)),
            # The general rule of section 2: a missing C comes before "no answer".
            'area': figure(values + [C], lambda *v: part(lambda x, low, high: R(x * v[11], 100))(*v[:11]))}


# ---------------------------------------------------------------- section 9

def trees(W, w, cover, change, gaps):
    """Lines of `cover`: key, 2017, 2018, 2019. Of `change`: key, d, g."""
    check_asked(W, w)
    refuse_unless(one_of(gaps, 'strict', 'skip'), 'Argument')
    check_W(W)
    check_lines(cover, change)
    check_ranges(cover, AREA, AREA, AREA)
    check_ranges(change, AREA, AREA)

    cover, change = by_key(cover), by_key(change)
    years = [cell(cover, w, i) for i in (1, 2, 3)]
    mean = with_gaps(years, gaps, lambda known: R(sum(known), len(known)))
    X = sum(v for v, reason in years if reason == KNOWN)
    k = mean[2]

    def share(own):
        if mean[1] != KNOWN:
            return M, mean[1]
        note('9: no trees, and the change is missing', X == 0 and own[1] != KNOWN)
        note('9: no trees', X == 0)
        note('9: a share above 100 percent', own[1] == KNOWN and X > 0 and k * own[0] > X)
        return figure([own], lambda area: None if X == 0 else R(10_000 * k * area, X))

    return {'mean': mean, 'loss': share(cell(change, w, 1)), 'gain': share(cell(change, w, 2))}


# ---------------------------------------------------------------- section 10

def streams(W, w, lengths):
    """Lines of `lengths`: key, a list or M."""
    check_asked(W, w)
    check_W(W)
    check_lines(lengths)
    check_entries(lengths, MOST_ENTRIES)
    check_ranges(lengths, (0, MOST_LENGTH))

    entries, reason = cell(by_key(lengths), w, 1)
    if reason != KNOWN:
        return {'length': (M, reason)}
    note('10: empty list', len(entries) == 0)
    if M in entries:
        note('10: a missing length in the list')
        return {'length': (M, BLANK)}
    return {'length': (sum(entries), KNOWN)}


# ---------------------------------------------------------------- section 11

def ever_cropped(W, w, years, areas, e, year):
    """`years` are the last years y, one for each column of areas. Lines of `areas`: key,
    c for each of the years, s. The year taken is given beside the area."""
    check_asked(W, w)
    refuse_unless(whole(e, 2000, 2100) and one_of(year, 'asked', 'latest'), 'Argument')
    check_W(W)
    check_lines(areas)
    refuse_unless(len(years) <= MOST_YEARS and len(set(years)) == len(years), 'Size')
    refuse_unless(all(whole(y, 2000, 2100) for y in years), 'Range')
    check_ranges(areas, *[AREA] * len(years), (0, MOST_OLD_AREA))

    areas = by_key(areas)
    known = {}
    for i, y in enumerate(years):
        value, reason = cell(areas, w, 1 + i)
        if reason == KNOWN:
            known[y] = value
        note('11: the area of the asked year is missing', reason != KNOWN and y == e)
    able = [y for y in known if (y == e if year == 'asked' else y <= e)]
    note('11: only later years are known', bool(known) and min(known) > e)
    if able:
        taken = max(able)
        note('11: the asked year', taken == e)
        note('11: an earlier year', taken < e)
        return {'area': (known[taken], KNOWN), 'year': taken}
    s, reason = cell(areas, w, 1 + len(years))
    if reason != KNOWN:
        note('11: nothing is found')
        return {'area': (M, reason), 'year': M}
    note('11: the older figure')
    return {'area': (10_000 * s, KNOWN), 'year': 0}


# ---------------------------------------------------------------- section 12

DROUGHT = ('none', 'mild', 'moderate', 'severe', 'others')


def drought_weeks(W, w, labels):
    """Lines of `labels`: key, a list or M."""
    check_asked(W, w)
    check_W(W)
    check_lines(labels)
    check_entries(labels, MOST_LABELS)
    check_ranges(labels, ANY)

    entries, reason = cell(by_key(labels), w, 1)
    if reason == KNOWN and len(entries) == 0:
        note('12: no labels')
        reason = NO_ANSWER
    if reason != KNOWN:
        return {name: (M, reason) for name in DROUGHT}
    note('12: a missing label', M in entries)
    counts = [sum(1 for v in entries if v == label) for label in (0, 1, 2, 3)]
    counts.append(sum(1 for v in entries if v not in (0, 1, 2, 3)))
    return {name: (count, KNOWN) for name, count in zip(DROUGHT, counts)}
