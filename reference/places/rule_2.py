"""Records of villages and figures of watersheds: a plain program for
experiments/coverage/places/rule_2.md, with a function for each section.

Whole numbers are int, quotients are Fraction, and nothing is ever a float.

- `M` is the number -10^12, as in the words. In section 5 it is a mark, and there it is None.
- A layer is None when it is absent, or a list of lines (key, (value, value, ...)).
- A figure is a tuple (value, reason).
- A refusal is the exception Refused with the reason of the words. `limits` is as in rule_1.py.
"""
from fractions import Fraction
from math import floor

from rule_1 import MOST_CHARACTERS, Refused, clean, limit, note, refuse_unless, seen  # noqa: F401

M = -10**12
ABSENT = None

# ---------------------------------------------------------------- section 1

MILLION = 1_000_000


def R(a, b):
    return floor(Fraction(a, b) + Fraction(1, 2))


# ---------------------------------------------------------------- section 2

KNOWN, NO_LAYER, NO_LINE, DIFFER, BLANK, NO_ANSWER, NO_NUMBER = 0, 1, 2, 3, 4, 5, 7


def by_key(layer):
    """key -> the values of its lines."""
    if layer is ABSENT:
        return ABSENT
    lines = {}
    for key, values in layer:
        lines.setdefault(key, []).append(values)
    return lines


def state_of(lines, key):
    """The first three reasons, which do not depend on the field. `lines` is from by_key."""
    if lines is ABSENT:
        note('cell: no layer and no number', key < 1)
        return NO_LAYER
    if key < 1:                               # also M
        return NO_NUMBER
    return KNOWN if key in lines else NO_LINE


def cell(lines, key, field):
    reason = state_of(lines, key)
    if reason != KNOWN:
        return M, reason
    values = {line[field] for line in lines[key]}
    if len(values) > 1:
        note('cell: a known value and a missing one differ', M in values)
        return M, DIFFER
    value = values.pop()
    note('cell: two equal lines', len(lines[key]) > 1)
    return (M, BLANK) if value == M else (value, KNOWN)


def first_missing(figures):
    """The first figure that is missing, or None."""
    return next((figure for figure in figures if figure[1] != KNOWN), None)


def with_gaps(figures, gaps, result):
    """A list with gaps: (figure, k). `result` gives the value of the known ones, or M when they have
    no answer."""
    known = [value for value, reason in figures if reason == KNOWN]
    if not figures:
        return (M, NO_ANSWER), 0
    if not known or (gaps == 'strict' and len(known) < len(figures)):
        note('gaps: strict, and one is missing', bool(known))
        note('gaps: skip, and none is known', gaps == 'skip')
        return (M, first_missing(figures)[1]), len(known)
    note('gaps: skip, and one is missing', len(known) < len(figures))
    value = result(known)
    return (value, NO_ANSWER if value == M else KNOWN), len(known)


# ---------------------------------------------------------------- section 9

def is_whole(v, low, high):
    return type(v) is int and low <= v <= high


def is_whole_or_missing(v, low, high):
    return is_whole(v, low, high) or (type(v) is int and v == M)


def check_lines(limits, *lists):
    refuse_unless(all(lines is ABSENT or len(lines) <= limit(limits, 'lines') for lines in lists), 'Size')


def check_layer(layer, *ranges):
    """ranges: (lowest, highest) for each field."""
    for key, values in layer or []:
        refuse_unless(is_whole(key, 1, 10**9), 'Range')
        refuse_unless(all(is_whole_or_missing(v, *ends) for v, ends in zip(values, ranges)), 'Range')


# ---------------------------------------------------------------- section 3

def records_of_rows(rows, F, records, limits=None):
    """rows: numbers of villages or M. records: a layer with F fields."""
    refuse_unless(is_whole(F, 0, 1_000), 'Argument')
    check_lines(limits, rows, records)
    refuse_unless(all(len(values) == F for _, values in records or []), 'Size')
    refuse_unless(all(is_whole_or_missing(row, -10**9, 10**9) for row in rows), 'Range')
    check_layer(records, *[(-10**18, 10**18)] * F)

    lines = by_key(records)
    answers = [(state_of(lines, row), [cell(lines, row, field) for field in range(F)]) for row in rows]
    numbers = {row for row in rows if row >= 1}
    matched_rows = sum(state == KNOWN for state, _ in answers)
    matched_villages = sum(state_of(lines, number) == KNOWN for number in numbers)

    def coverage(matched, of):
        if lines is ABSENT:
            return M, NO_LAYER
        if of == 0:
            return M, NO_ANSWER
        note('rows: a coverage that ends in a half', 2 * MILLION * matched % of == 0 != MILLION * matched % of)
        return R(MILLION * matched, of), KNOWN
    note('rows: a village in two rows', len(numbers) < sum(row >= 1 for row in rows))
    note('rows: rows and no village', bool(rows) and not numbers)
    return {'rows': answers,
            'of_rows': (len(rows), sum(row < 1 for row in rows), matched_rows, coverage(matched_rows, len(rows))),
            'of_villages': (len(numbers), matched_villages, coverage(matched_villages, len(numbers))),
            'unused': 0 if lines is ABSENT else len(set(lines) - numbers)}


# ---------------------------------------------------------------- section 4

CATTLE, BUFFALO, SHEEP, GOATS, PIGS = (0, 1), (2, 3), (4, 5), (6, 7), (8, 9)
FIGURES = (CATTLE, BUFFALO, SHEEP, GOATS, PIGS, CATTLE + BUFFALO, SHEEP + GOATS + PIGS, tuple(range(10)))


def animals_of_village(records, village, quiet, limits=None):
    """records: a layer with the ten counts. Gives the eight figures and how many counts are known."""
    refuse_unless(is_whole(village, 1, 10**9) and is_whole(quiet, 0, 1), 'Argument')
    check_lines(limits, records)
    check_layer(records, *[(0, 10**7)] * 10)

    lines = by_key(records)
    counts = [cell(lines, village, field) for field in range(10)]
    known = sum(reason == KNOWN for _, reason in counts)
    if quiet == 1:
        note('animals: a blank is taken as 0', any(reason == BLANK for _, reason in counts))
        counts = [(0, KNOWN) if reason == BLANK else (value, reason) for value, reason in counts]
    figures = []
    for fields in FIGURES:
        named = [counts[field] for field in fields]
        missing = first_missing(named)
        note('animals: missing for two reasons', len({reason for _, reason in named if reason != KNOWN}) > 1)
        figures.append(missing or (sum(value for value, _ in named), KNOWN))
    return {'figures': figures, 'known': known}


# ---------------------------------------------------------------- section 5

MARK_M = None             # an entry that is missing
MARK_N = 'N'              # an entry of a column of numbers that is no number
NO_LIMIT = 'none'
LARGEST = 10**18


def numbers_allowed(column, lo, hi, limits=None):
    """column: None when absent, or a list of numbers, MARK_M and MARK_N."""
    refuse_unless(all(v == NO_LIMIT or is_whole(v, -LARGEST, LARGEST) for v in (lo, hi)), 'Argument')
    refuse_unless(NO_LIMIT in (lo, hi) or lo <= hi, 'Argument')
    check_lines(limits, column)
    refuse_unless(all(v is MARK_M or v == MARK_N or is_whole(v, -LARGEST, LARGEST) for v in column or []), 'Range')

    if column is ABSENT:
        return {'ok': (M, NO_LAYER)}
    missing = no_number = below = above = first = 0
    for place, v in enumerate(column, 1):
        if v is MARK_M:
            missing += 1
            continue
        note('numbers: the number -10^12', v == M)
        if v == MARK_N:
            no_number += 1
        elif lo != NO_LIMIT and v < lo:
            below += 1
        elif hi != NO_LIMIT and v > hi:
            above += 1
        else:
            note('numbers: at a limit', v in (lo, hi))
            continue
        first = first or place
    return {'ok': (int(first == 0), KNOWN), 'missing': missing, 'no_number': no_number,
            'below': below, 'above': above, 'first': first}


def is_missing_text(text):
    return text is MARK_M or clean(text) in ('', 'no data')


def names_allowed(column, allowed, limits=None):
    """column: None when absent, or a list of texts and MARK_M. allowed: texts."""
    refuse_unless(1 <= len(allowed) <= 100 and not any(is_missing_text(name) for name in allowed), 'Argument')
    names = [clean(name) for name in allowed]
    refuse_unless(len(set(names)) == len(names), 'Argument')
    check_lines(limits, column)
    refuse_unless(all(t is MARK_M or len(t) <= MOST_CHARACTERS for t in [*allowed, *(column or [])]), 'Size')

    if column is ABSENT:
        return {'ok': (M, NO_LAYER)}
    counts, missing, other, first = dict.fromkeys(names, 0), 0, 0, 0
    for place, text in enumerate(column, 1):
        if is_missing_text(text):
            note('names: no data', text is not MARK_M and clean(text) != '')
            missing += 1
        elif clean(text) in counts:
            note('names: allowed after cleaning', text not in allowed)
            counts[clean(text)] += 1
        else:
            other += 1
            first = first or place
    return {'ok': (int(other == 0), KNOWN), 'allowed': list(counts.values()), 'missing': missing,
            'other': other, 'first': first}


# ---------------------------------------------------------------- section 6

ANIMALS, INDEX, PEOPLE, CLASS = range(4)


def summary_of_groups(rows, records, repeat, gaps, weigh, limits=None):
    """rows: (village or M, group or M). records: a layer with the fields a, x, p, c."""
    refuse_unless(repeat in ('once', 'each') and gaps in ('skip', 'strict') and weigh in ('equal', 'people'), 'Argument')
    check_lines(limits, rows, records)
    refuse_unless(all(is_whole_or_missing(v, -10**9, 10**9) and is_whole_or_missing(g, 1, 10**9) for v, g in rows), 'Range')
    check_layer(records, (0, 10**8), (0, MILLION), (0, 10**8), (1, 3))

    lines = by_key(records)
    of_group = {}
    for village, group in rows:
        of_group.setdefault(group, []).append(village)
    return [summary_of_group(lines, group, of_group[group], repeat, gaps, weigh)
            for group in sorted(of_group, key=lambda group: (group == M, group))]


def summary_of_group(lines, group, villages, repeat, gaps, weigh):
    places = []
    for village in villages:
        if repeat == 'each' or village < 1 or village not in places:
            places.append(village)
        else:
            note('group: a row is left out')
    note('group: two rows without a number', sum(village < 1 for village in places) > 1)
    animals, known_animals = with_gaps([cell(lines, v, ANIMALS) for v in places], gaps, sum)
    index = [cell(lines, v, INDEX) for v in places]
    if weigh == 'equal':
        def mean_of(known):
            note('group: a mean that ends in a half', 2 * sum(known) % len(known) == 0 != sum(known) % len(known))
            return R(sum(known), len(known))
    else:
        people = [cell(lines, v, PEOPLE) for v in places]
        note('group: the index is missing and the people are not', any(x[1] and not p[1] for x, p in zip(index, people)))
        note('group: the people are missing and the index is not', any(p[1] and not x[1] for x, p in zip(index, people)))
        index = [first_missing((x, p)) or ((x[0], p[0]), KNOWN) for x, p in zip(index, people)]

        def mean_of(known):
            weight = sum(p for _, p in known)
            note('group: nobody lives there', weight == 0)
            return M if weight == 0 else R(sum(x * p for x, p in known), weight)
    mean, known_index = with_gaps(index, gaps, mean_of)
    classes = [cell(lines, v, CLASS) for v in places]
    return {'group': group, 'rows': len(villages), 'places': len(places),
            'matched': sum(state_of(lines, v) == KNOWN for v in places),
            'animals': animals, 'animals_k': known_animals, 'mean': mean, 'mean_k': known_index,
            'classes': [*(classes.count((c, KNOWN)) for c in (1, 2, 3)), sum(reason != KNOWN for _, reason in classes)]}


# ---------------------------------------------------------------- section 7

OWN, SHAPE = 0, 1
LARGEST_AREA = 10**14


def large_watersheds(W, areas, terrain, from_, least, limits=None):
    """areas: a layer with the fields own and shape. terrain: a layer with the field label. from_: the
    argument `from` of the words. Gives (area, plains, slopes) for each watershed, three figures."""
    refuse_unless(is_whole(W, 1, 100_000) and from_ in ('own', 'shape', 'each', 'column')
                  and is_whole(least, 0, LARGEST_AREA), 'Argument')
    check_lines(limits, areas, terrain)
    check_layer(areas, (0, LARGEST_AREA), (0, LARGEST_AREA))
    check_layer(terrain, (0, 3))

    area_lines, terrain_lines = by_key(areas), by_key(terrain)
    own, shape = ([cell(area_lines, w, field) for w in range(1, W + 1)] for field in (OWN, SHAPE))
    if from_ == 'own':
        chosen = own
    elif from_ == 'shape':
        chosen = shape
    elif from_ == 'each':
        chosen = [o if o[1] == KNOWN else s for o, s in zip(own, shape)]
        note('large: own is missing and shape is not', any(o[1] != KNOWN == s[1] for o, s in zip(own, shape)))
        note('large: own and shape are missing for two reasons', any(o[1] != s[1] and s[1] for o, s in zip(own, shape)))
    else:
        some = any(reason == KNOWN for _, reason in own)
        note('large: column, and no own is known', not some)
        note('large: column, and some own are missing', some and any(reason for _, reason in own))
        chosen = own if some else shape
    answer = []
    for w, area in enumerate(chosen, 1):
        note('large: exactly the limit', area == (least, KNOWN))
        note('large: one above the limit', area == (least + 1, KNOWN))
        if area[1] != KNOWN:
            plains = slopes = M, area[1]
        elif area[0] <= least:
            note('large: too small and without a label', cell(terrain_lines, w, 0)[1] != KNOWN)
            plains = slopes = 0, KNOWN
        else:
            label, reason = cell(terrain_lines, w, 0)
            note('large: enough and without a label', reason != KNOWN)
            plains, slopes = ((int(label in labels) if reason == KNOWN else M, reason) for labels in ((0, 1, 3), (0, 3)))
        answer.append((area, plains, slopes))
    return answer


# ---------------------------------------------------------------- section 8

def heights_of_watershed(pixels, gaps, limits=None):
    """pixels: None for an absent map, or the heights in cm."""
    refuse_unless(gaps in ('skip', 'strict'), 'Argument')
    refuse_unless(len(pixels or []) <= limit(limits, 'heights'), 'Size')
    refuse_unless(all(is_whole_or_missing(v, -100_000, 1_000_000) for v in pixels or []), 'Range')

    if pixels is ABSENT:
        absent = M, NO_LAYER
        return {'lowest': absent, 'highest': absent, 'mean': absent, 'k': 0, 'n': 0}
    figures = [(M, BLANK) if v == M else (v, KNOWN) for v in pixels]
    lowest, k = with_gaps(figures, gaps, lambda known: 10 * min(known))
    highest, _ = with_gaps(figures, gaps, lambda known: 10 * max(known))
    mean, _ = with_gaps(figures, gaps, lambda known: R(10 * sum(known), len(known)))
    note('heights: a mean that ends in a half', k > 0 == mean[1] and 20 * sum(v for v in pixels if v != M) % k == 0
         and 10 * sum(v for v in pixels if v != M) % k != 0)
    return {'lowest': lowest, 'highest': highest, 'mean': mean, 'k': k, 'n': len(pixels)}
