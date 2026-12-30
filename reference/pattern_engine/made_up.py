"""Made-up questions for rule_3.md, section 5, their answers worked out in another way, and what each question can find.

    made_up.py [SEED [COUNT [KIND]]] [--write | --cases]

KIND is one of KINDS below; without it all are made. A *slip* is a fault that changes the answer of a question, and a
*place* is something that a question has. This file works out the answer once by the rule and once with each slip. It
ends with an error when a slip or a place is reached by fewer than 20 of 2,000 questions, or when pattern_engine.py
gives another answer. README.md gives the form of a question.
"""
import json
import random
import re
import sys
from bisect import bisect_left, bisect_right, insort
from collections import Counter
from itertools import groupby
from math import gcd, isqrt

M = None
E14, E16, E300 = 10**14, 10**16, 10**300
SIGNS = ['=', '≠', '>', '<', '≥', '≤']
KINDS_OF_FIGURE = ['mean', 'trend', 'part', 'total', 'years', 'there', 'name', 'village']
SLIP, ASKED = [None], set()


def slip(name):
    """Whether this fault is to be made. A name that is not asked in a question cannot change its answer."""
    ASKED.add(name)
    return SLIP[0] == name


# ================================================ the second way: cells

def cell_of(layer, key):
    """The cell of a layer: all lines with the key are taken together."""
    if layer is None:
        return M, (2 if slip('an absent layer has no line') else 1)
    those = [v for own, v in layer if own == key]
    if not those:
        return M, 2
    if slip('the first of two lines counts'):
        those = those[:1]
    if slip('the last of two lines counts'):
        those = those[-1:]
    if slip('a blank line beside another is left out') and any(v is not M for v in those):
        those = [v for v in those if v is not M]
    if len({json.dumps(sorted(set(v), key=str) if slip('lists are compared without order and doubles') and isinstance(v, list) else v) for v in those}) > 1:
        return M, 3
    return (M, 4) if those[0] is M else (those[0], 0)


def known(cells, gaps):
    """The entries that count, or a reason. `cells` are pairs of a number, or a tuple of them, and a reason."""
    if slip('`gaps` the other way'):
        gaps = {'strict': 'skip', 'skip': 'strict'}[gaps]
    if slip('`gaps` is always `skip`'):
        gaps = 'skip'
    gone = [reason for _, reason in cells if reason]
    if gone and (gaps == 'strict' or len(gone) == len(cells)):
        return gone[-1] if slip('the last missing cell gives the reason') else min(gone) if slip('the smallest reason counts') else 4 if slip('each missing cell is blank') else gone[0]
    return [v for v, reason in cells if not reason] or 5


# ================================================ the second way: figures. A figure is (A, B, 0) or (M, M, reason)

def missing(reason):
    return M, M, reason


def mean(cells, gaps):
    used = known(cells, gaps)
    if isinstance(used, int):
        return missing(used)
    if slip('the mean over all years'):
        return sum(used), len(cells), 0
    return sum(used), len(used), 0


def trend(cells, gaps, crit):
    used = known(cells, gaps)
    if isinstance(used, int):
        return missing(used)
    k, before, s = len(used), [], 0
    if k < (3 if slip('three years are enough') else 4 if slip('four years are enough') else 6 if slip('six years are needed') else 5):
        return missing(5)
    for v in used:                                          # those before that are smaller, less those that are larger
        s += bisect_left(before, v) - (len(before) - bisect_right(before, v))
        insort(before, v)
    ties = [len(list(same)) for _, same in groupby(before)]
    spread = k * (k - 1) * (2 * k + 5) - (0 if slip('no look at ties') else sum(t * (t - 1) * (2 * t + 5) for t in ties))
    if slip('`crit` is always 384,145,882'):
        crit = 384_145_882
    away = abs(s) if slip('no 1 is taken from S') else abs(s) - 1 if s or slip('S of 0 can be a trend') else 0
    least = isqrt(crit * spread // (18 * 10**8))            # the largest whole number whose square is not above the limit
    if slip('exactly at `crit` is a trend') and away and away * away * 18 * 10**8 == crit * spread:
        return (1 if s > 0 else -1), 1, 0
    if abs(away) <= least and not (slip('S of 0 can be a trend') and s == 0 and crit * spread < 18 * 10**8):
        return 0, 1, 0
    return (-1 if (s > 0) == slip('a falling row is 1') else 1), 1, 0


def part(first, second, gaps):
    if slip('the two columns of `part` exchanged'):
        first, second = second, first
    pairs = [((x[0], y[0]), 0) if not x[1] and not y[1] else (M, (y[1] or x[1]) if slip('the second column of `part` gives the reason first') else x[1] or y[1]) for x, y in zip(first, second)]
    used = known(pairs, gaps)
    if isinstance(used, int):
        return missing(used)
    if slip('a year with a second number of 0 has no answer') and any(y == 0 for _, y in used):
        return missing(5)
    if slip('sum over sum'):
        x, y = sum(x for x, _ in used), sum(y for _, y in used)
        return (x, y, 0) if y > 0 else missing(5)
    dry = sum(y == 0 for _, y in used)
    used = [(x, y) for x, y in used if y > 0]
    if not used:
        return (0, 1, 0) if slip('no year with a second number above 0 is a share of 0') else missing(5)
    top, under = 0, 1
    for x, y in used:
        top, under = top * y + x * under, under * y
    return top, under * (len(used) + (dry if slip('a year with a second number of 0 counts as 0') else 0)), 0


def total(columns, gaps):
    if slip('only the first column of a `total`'):
        columns = columns[:1]
    if slip('the last column of a `total` is left out') and len(columns) > 1:
        columns = columns[:-1]
    cells = [cell for column in columns for cell in column]
    if slip('a `total` goes year by year') and len({len(column) for column in columns}) == 1:
        cells = [cell for year in zip(*columns) for cell in year]
    if slip('each column of a `total` for itself'):
        parts = [known(column, gaps) for column in columns]
        gone = [each for each in parts if isinstance(each, int)]
        return missing(gone[0]) if gone else (sum(map(sum, parts)), 1, 0)
    if slip('a `total` with nothing known is 0') and gaps == 'skip' and all(reason for _, reason in cells):
        return 0, 1, 0
    used = known(cells, gaps)
    return missing(used) if isinstance(used, int) else (sum(used), 1, 0)


def years(columns, limit, gaps):
    if slip('only the first column of `years`'):
        columns = columns[:1]
    tests = []
    for year in zip(*columns):
        gone = [reason for _, reason in year if reason]
        if slip('the sum of a year leaves out what is missing') and len(gone) < len(year):
            gone = []
        if gone:
            tests.append((M, gone[-1] if slip('the last missing cell gives the reason') else gone[0]))
            continue
        above = sum(v or 0 for v, _ in year) - limit
        if slip('each column of `years` for itself'):
            above = max(v for v, _ in year if v is not M) - limit
        tests.append((int(above > 0 if slip('a year has to be above `limit`') else above >= 0), 0))
    used = known(tests, gaps)
    if isinstance(used, int):
        return missing(used)
    return sum(used), (len(used) if slip('the share of the years') else 1), 0


def there(reason):
    if slip('a blank line is no line') and reason == 4:
        reason = 2
    if slip('lines that differ are missing') and reason == 3:
        return missing(3)
    if slip('no line is missing') and reason == 2:
        return missing(2)
    if slip('no layer is 0') and reason == 1 or slip('no answer is a line') and reason == 5:
        return int(reason == 5), 1, 0
    return (int(reason != 2), 1, 0) if reason not in (1, 5) else missing(reason)


NAMES = {'aquifer': [('hard rock', 0), ('alluvium', 1), ('alluvial', 1)], 'groundwater': [('safe', 0), ('semi critical', 1), ('critical', 2), ('over exploited', 3), ('not assessed', 4), ('not accessed', 4)]}
LOWER = {sign: sign + 32 for sign in range(65, 91)}


def name(text, table, unrated):
    if not slip('large letters stay'):
        text = text.translate(LOWER)
    text = re.sub('[_\t\n\r]' if slip('a hyphen stays') else '[-_ \t\n\r]' if slip('all signs between words go') else '[-_\t\n\r]', '' if slip('all signs between words go') else ' ', text)
    if not slip('several spaces stay'):
        text = re.sub(' +', ' ', text)
    if not slip('spaces at the ends stay'):
        text = re.sub('^ | $', '', text)
    if text in ('', 'no data'):
        return missing(5 if slip('an empty text has no answer') and not text or slip('`no data` has no answer') and text else 4)
    if slip('a name inside the text is enough'):
        return next(((code, 1, 0) for own, code in NAMES[table] if own in text), missing(5))
    code = dict(NAMES[table]).get(text)
    if slip('semi critical is critical') and text == 'semi critical':
        code = 2
    if slip('`not accessed` is not in the table') and text == 'not accessed':
        code = M
    if table == 'groundwater' and code == 4 and (unrated == 'blank') != slip('`unrated` the other way') and not (slip('only `not assessed` is blank') and text == 'not accessed'):
        return (0, 1, 0) if slip('an area that is not assessed is safe with `blank`') else missing(5 if slip('an area that is not assessed has no answer with `blank`') else 4)
    if code is M:
        return missing(4 if slip('a text that is not in the table is blank') else 5)
    return code, 1, 0


def village(lists, values, w):
    """A list of cells, or a reason."""
    those, reason = cell_of(lists, w)
    if reason:
        return [] if slip('a missing list is an empty one') else reason
    if slip('a village below 1 counts'):
        those = [v or 0 for v in those]
    elif slip('an `M` in a list is a missing village'):
        those = [v for v in those if v is M or v > 0]
    else:
        those = [v for v in those if v is not M and v > 0]
    if slip('the villages by growing number'):
        those = sorted(those, key=lambda v: v or 0)
    if slip('the last of a list is left out'):
        those = those[:-1]
    cells = [(M, 4) if v is M else cell_of(values, v) for v in those]
    if slip('a village without a line is left out'):
        cells = [cell for cell in cells if cell[1] != 2]
    return cells


def figure_at(q, f, w):
    figure = q['figures'][f]
    columns, gaps = figure['columns'], figure['gaps']
    if figure['kind'] == 'name':
        text, reason = q['names'][columns[0] - 1][w]
        return missing(reason) if reason else name(text, {'aquifer': 'groundwater', 'groundwater': 'aquifer'}[figure['table']] if slip('the other table of names') else figure['table'], q['unrated'])
    if figure['kind'] == 'village':
        return village(q['lists'], q['values'][columns[0] - 1], w + 1)
    rows = [q['columns'][c - 1]['rows'][w] for c in columns]
    if slip('a missing number is 0'):
        rows = [[(v or 0, 0) for v, _ in row] for row in rows] if figure['kind'] != 'there' else rows
    if slip('the first year is left out') and len(rows[0]) > 1:
        rows = [row[1:] or row for row in rows]
    if slip('-10^12 is missing'):
        rows = [[(M, 4) if v == -10**12 else (v, reason) for v, reason in row] for row in rows]
    kind = figure['kind']
    return mean(rows[0], gaps) if kind == 'mean' else trend(rows[0], gaps, q['crit']) if kind == 'trend' else part(*rows, gaps) if kind == 'part' else total(rows, gaps) if kind == 'total' else years(rows, figure['limit'], gaps) if kind == 'years' else there(rows[0][0][1])


# ================================================ the second way: the table

SIDES = {'=': (0,), '≠': (-1, 1), '>': (1,), '<': (-1,), '≥': (0, 1), '≤': (-1, 0)}
OTHERS = {'> for ≥': ('≥', '>'), '≥ for >': ('>', '≥'), '< for ≤': ('≤', '<'), '≤ for <': ('<', '≤'), '= for ≠': ('≠', '='), '≥ for =': ('=', '≥'), '> for ≠': ('≠', '>')}


def is_met(a, b, sign, c, d):
    """a / b against c / d, by the sign of a · d - b · c."""
    for own, (one, other) in OTHERS.items():
        if slip(own) and sign == one:
            sign = other
            break
    if slip('a figure is rounded'):
        a, b = (2 * a + b) // (2 * b), 1
    if slip('a figure is rounded to millionths'):
        a, b = (2 * a * 10**6 + b) // (2 * b), 10**6
    if slip('a limit is rounded down'):
        c, d = c // d, 1
    if slip('numbers of 64 bits'):
        side = a / b - c / d
    else:
        side = a * d - b * c
    return (side > 0) - (side < 0) in SIDES[sign]


def state_at(figure, sign, limit, unknown):
    """1, 0 or the reason as -1 to -5."""
    c, d = limit
    if isinstance(figure, tuple):
        a, b, reason = figure
        state = -reason if reason else int(is_met(a, b, sign, c, d))
    elif isinstance(figure, int):
        state = -figure
        if slip('an absent list stays unknown with `fails`') and unknown == 'fails':
            return state
    else:
        numbers = [v for v, reason in figure if not reason]
        if sign in '>≥<≤' and numbers:                      # the largest or the smallest decides
            numbers = [max(numbers) if sign in '>≥' else min(numbers)]
        if slip('all villages have to meet the condition'):
            numbers = [v for v, reason in figure if not reason]
            holds = bool(numbers) and all(is_met(v, 1, sign, c, d) for v in numbers)
        else:
            holds = any(is_met(v, 1, sign, c, d) for v in numbers)
        gone = [reason for _, reason in figure if reason]
        if slip('one missing village makes it unknown') and gone:
            holds = False
        if slip('a village that is missing fails') and numbers:
            gone = []
        state = 1 if holds else -(gone[-1] if slip('the last missing village gives the reason') else gone[0]) if gone else 0
        if slip('an empty list is unknown') and not figure:
            state = -5
    fails = (unknown == 'fails') != slip('`unknown` the other way')
    return 0 if state < 0 and fails else state


def pattern_at(states):
    """The state of a pattern: 1, 0 or a reason below 0."""
    if slip('one condition is enough') and 1 in states:
        return 1
    if slip('an unknown condition comes before one that fails') and min(states) < 0:
        return next(state for state in states if state < 0)
    if 0 in states:
        return 0
    gone = [state for state in states if state < 0]
    if slip('a condition that is unknown is passed over') and gone and len(gone) < len(states):
        gone = []
    return 1 if not gone else gone[-1] if slip('the last unknown condition gives the reason') else gone[0]


def answer_of(q):
    table = q['patterns']
    if slip('the last condition is left out'):
        table = [[counted, conditions[:-1] or conditions] for counted, conditions in table]
    if slip('a pattern that comes twice counts once'):
        table = [[counted and not any(each == conditions for _, each in table[:p]), conditions] for p, (counted, conditions) in enumerate(table)]
    wanted = {figure for _, conditions in table for figure, _, _ in conditions}
    lines, grid = [], []
    for w in range(q['W']):
        figures = {f: figure_at(q, f - 1, w) for f in wanted}
        states = [[state_at(figures[f], sign, limit, q['unknown']) for f, sign, limit in conditions] for _, conditions in table]
        grid.append([pattern_at(each) for each in states])
        if slip('no condition counts as holding in a pattern that fails'):
            states = [each if 0 not in each else [0] for each in states]
        if slip('conditions are counted up to the first that fails'):
            states = [each[:each.index(0)] if 0 in each else each for each in states]
        counts = [each.count(1) for each in states]
        if slip('a condition that comes twice counts once'):
            counts = [len({json.dumps(condition) for condition, state in zip(conditions, each) if state == 1}) for (_, conditions), each in zip(table, states)]
        weights = [1 if slip('patterns that are not counted count too') else counted for counted, _ in table]
        holds = sum(weight for weight, state in zip(weights, grid[-1]) if state == 1)
        gone = sum(1 if slip('unknown patterns that are not counted count too') else weight for weight, state in zip(weights, grid[-1]) if state < 0)
        lines.append([[[state, 0] if state >= 0 else [M, -state] for state in grid[-1]], counts, holds + (gone if slip('the intensity has the unknown ones too') else 0), gone])
    down = [list(each) for each in zip(*grid)] if grid else [[] for _ in table]
    if slip('the last watershed is not in the numbers of the tehsil'):
        down = [each[:-1] for each in down]
    if slip('only counted patterns are patterns of the tehsil'):
        down = [each if counted else [] for (counted, _), each in zip(table, down)]
    numbers = []
    for each in down:
        holds, gone = each.count(1), 0 if slip('the tehsil has no unknown ones') else sum(state < 0 for state in each)
        is_one = holds == q['W'] > 0 if slip('a pattern of the tehsil has to hold in all watersheds') else holds + gone > 0 if slip('an unknown pattern is one of the tehsil') else 1 in each
        numbers.append([holds, gone, int(is_one)])
    return {'answer': {'watersheds': lines, 'patterns': numbers}}


SLIPS = ['an absent layer has no line', 'the first of two lines counts', 'the last of two lines counts', 'a blank line beside another is left out', 'lists are compared without order and doubles', '`gaps` the other way', '`gaps` is always `skip`', 'the last missing cell gives the reason', 'the smallest reason counts', 'each missing cell is blank',
         'the mean over all years', 'three years are enough', 'four years are enough', 'six years are needed', 'no look at ties', '`crit` is always 384,145,882', 'no 1 is taken from S', 'S of 0 can be a trend', 'exactly at `crit` is a trend', 'a falling row is 1',
         'the two columns of `part` exchanged', 'the second column of `part` gives the reason first', 'a year with a second number of 0 has no answer', 'sum over sum', 'no year with a second number above 0 is a share of 0', 'a year with a second number of 0 counts as 0',
         'only the first column of a `total`', 'the last column of a `total` is left out', 'a `total` goes year by year', 'each column of a `total` for itself', 'a `total` with nothing known is 0', 'only the first column of `years`', 'the sum of a year leaves out what is missing', 'each column of `years` for itself', 'a year has to be above `limit`', 'the share of the years',
         'a blank line is no line', 'lines that differ are missing', 'no line is missing', 'no layer is 0', 'no answer is a line', 'large letters stay', 'a hyphen stays', 'all signs between words go', 'several spaces stay', 'spaces at the ends stay', 'an empty text has no answer', '`no data` has no answer', 'a name inside the text is enough', 'semi critical is critical', '`not accessed` is not in the table', 'a text that is not in the table is blank', 'the other table of names',
         'a missing list is an empty one', 'a village below 1 counts', 'an `M` in a list is a missing village', 'the villages by growing number', 'the last of a list is left out', 'a village without a line is left out', 'a missing number is 0', 'the first year is left out', '-10^12 is missing', *OTHERS, 'a figure is rounded', 'a figure is rounded to millionths', 'a limit is rounded down', 'numbers of 64 bits',
         'an absent list stays unknown with `fails`', 'all villages have to meet the condition', 'one missing village makes it unknown', 'a village that is missing fails', 'the last missing village gives the reason', 'an empty list is unknown', '`unknown` the other way', 'one condition is enough', 'an unknown condition comes before one that fails', 'a condition that is unknown is passed over', 'the last unknown condition gives the reason',
         'the last condition is left out', 'a pattern that comes twice counts once', 'no condition counts as holding in a pattern that fails', 'conditions are counted up to the first that fails', 'a condition that comes twice counts once', 'patterns that are not counted count too', 'unknown patterns that are not counted count too', 'the intensity has the unknown ones too', 'the last watershed is not in the numbers of the tehsil', 'only counted patterns are patterns of the tehsil', 'the tehsil has no unknown ones',
         '`unrated` the other way', 'only `not assessed` is blank', 'an area that is not assessed is safe with `blank`', 'an area that is not assessed has no answer with `blank`', 'a pattern of the tehsil has to hold in all watersheds', 'an unknown pattern is one of the tehsil']


# ================================================ the places that questions have to reach

REASONS = {'mean': (1, 2, 3, 4, 5), 'trend': (1, 2, 3, 4, 5), 'part': (1, 2, 3, 4, 5), 'total': (1, 2, 3, 4, 5), 'years': (1, 2, 3, 4, 5), 'there': (1, 5), 'name': (1, 2, 3, 4, 5), 'village': (1, 2, 3, 4)}
WORDS = {1: 'no layer', 2: 'no line', 3: 'differ', 4: 'blank', 5: 'no answer'}
BESIDE = ['at the limit', 'one unit above the limit', 'one unit below the limit']
PLACES = [f'`{kind}` with {sign}' for kind in KINDS_OF_FIGURE for sign in SIGNS] + [f'{sign}, the value {where}' for sign in SIGNS for where in BESIDE] + [f'`{kind}`, the value {where}' for kind in KINDS_OF_FIGURE for where in BESIDE] + [f'`{kind}` missing, {WORDS[n]}' for kind in KINDS_OF_FIGURE for n in REASONS[kind]] + [
    f'a pattern unknown with `open`, {WORDS[n]}' for n in WORDS] + ['`open`', '`fails`', 'a missing figure with `fails`', 'a pattern that fails beside an unknown condition', 'a pattern that is unknown beside a condition that holds', 'a pattern that holds in all of two or more watersheds', 'a pattern that fails in all of two or more watersheds', 'a pattern that is unknown in all of two or more watersheds',
    'no watershed', 'no pattern', 'a pattern with 20 conditions', 'a pattern that is not counted holds', 'the same condition twice in a pattern', 'the same pattern twice', 'a figure in two patterns', 'a figure that no pattern uses', 'a column that two figures use', 'a `total` of columns with different years', 'a `total` of 20 columns', '`years` of 20 columns', 'a `limit` of `years` above 10^14 or below -10^14', 'a `limit` of `years` of 10^16 or -10^16', 'a year of `years` exactly at `limit`', 'a year of `years` one below `limit`',
    'a row of four known years for `trend`', 'a row of five known years for `trend`', '`part` with a second number of 0', '`part` with no second number above 0', 'a number of 10^14 or -10^14', 'a known number of -10^12', 'a limit below 0', 'a limit that is not in lowest terms', 'a limit with a number of 10^300'] + [
    f'`{kind}`, at most a quarter of 20 or more years known, and it decides' for kind in ('mean', 'trend', 'part', 'total', 'years')] + ['`village`, at most a quarter of 8 or more villages known, and one holds', 'a village in several watersheds', 'a village with a value in no watershed', 'a list without a village', 'a list of 0 and `M` alone', 'a village twice in a list', 'a line for a watershed above `W`', 'two equal lines', 'two lines that differ', 'the lists absent', 'a layer of values absent', 'a layer of values without a line', 'a column without a layer', 'a column of names without a layer'] + [
    f'`{unrated}` with `{unknown}`, {text}' for unrated in ('blank', 'stressed') for unknown in ('open', 'fails') for text in ('not assessed', 'not accessed')] + ['a pattern of the tehsil', 'a pattern that holds nowhere and is unknown somewhere']


def places_of(q):
    """The names of all places that this question reaches."""
    W, table = q['W'], q['patterns']
    yield f"`{q['unknown']}`"
    if W == 0:
        yield 'no watershed'
    if not table:
        yield 'no pattern'
    grid = []
    named = [figure for _, conditions in table for figure in {f for f, _, _ in conditions}]
    if len(named) > len(set(named)):
        yield 'a figure in two patterns'
    if len(set(named)) < len(q['figures']):
        yield 'a figure that no pattern uses'
    if any(len(conditions) == 20 for _, conditions in table):
        yield 'a pattern with 20 conditions'
    if any(len({json.dumps(each) for each in conditions}) < len(conditions) for _, conditions in table):
        yield 'the same condition twice in a pattern'
    if len({json.dumps(each) for each in table}) < len(table):
        yield 'the same pattern twice'
    for _, conditions in table:
        for f, sign, (c, d) in conditions:
            yield f"`{q['figures'][f - 1]['kind']}` with {sign}"
            if c < 0:
                yield 'a limit below 0'
            if gcd(c, d) > 1:
                yield 'a limit that is not in lowest terms'
            if E300 in (abs(c), d):
                yield 'a limit with a number of 10^300'
    used = [c for figure in q['figures'] if figure['kind'] not in ('name', 'village') for c in set(figure['columns'])]
    if len(used) > len(set(used)):
        yield 'a column that two figures use'
    for figure in q['figures']:
        kind, columns = figure['kind'], figure['columns']
        if kind in ('name', 'village'):
            continue
        if kind == 'total' and len({q['columns'][c - 1]['years'] for c in columns}) > 1:
            yield 'a `total` of columns with different years'
        if len(columns) == 20:
            yield f'a `{kind}` of 20 columns' if kind == 'total' else f'`{kind}` of 20 columns'
        if kind == 'years':
            limit = figure['limit']
            if abs(limit) > E14:
                yield 'a `limit` of `years` above 10^14 or below -10^14'
            if abs(limit) == E16:
                yield 'a `limit` of `years` of 10^16 or -10^16'
        for w in range(W):
            rows = [q['columns'][c - 1]['rows'][w] for c in columns]
            numbers = [v for row in rows for v, _ in row if v is not M]
            if E14 in map(abs, numbers):
                yield 'a number of 10^14 or -10^14'
            if -10**12 in numbers:
                yield 'a known number of -10^12'
            if kind == 'trend' and len(numbers) in (4, 5) and (figure['gaps'] == 'skip' or len(rows[0]) == len(numbers)):
                yield f"a row of {('four', 'five')[len(numbers) - 4]} known years for `trend`"
            if kind == 'part':
                seconds = [y for (x, _), (y, _) in zip(*rows) if x is not M and y is not M]
                if 0 in seconds:
                    yield '`part` with a second number of 0' if max(seconds) > 0 else '`part` with no second number above 0'
            if kind == 'years':
                for year in zip(*rows):
                    if all(v is not M for v, _ in year):
                        above = sum(v for v, _ in year) - limit
                        if above in (0, -1):
                            yield 'a year of `years` ' + ('one below `limit`' if above else 'exactly at `limit`')
    for w in range(W):
        states = []
        for counted, conditions in table:
            states.append([])
            for f, sign, limit in conditions:
                kind, figure = q['figures'][f - 1]['kind'], figure_at(q, f - 1, w)
                state = state_at(figure, sign, limit, 'open')
                states[-1].append(state)
                if kind == 'name':
                    text = q['names'][q['figures'][f - 1]['columns'][0] - 1][w][0]
                    if text is not M and q['figures'][f - 1]['table'] == 'groundwater' and name(text, 'groundwater', 'stressed')[0] == 4:
                        yield f"`{q['unrated']}` with `{q['unknown']}`, {'not accessed' if 'acc' in text.lower() else 'not assessed'}"
                if state < 0:
                    yield f'`{kind}` missing, {WORDS[-state]}'
                    if q['unknown'] == 'fails':
                        yield 'a missing figure with `fails`'
                values = [(v, 1) for v, reason in figure if not reason] if isinstance(figure, list) else [figure[:2]] if isinstance(figure, tuple) and not figure[2] else []
                for a, b in values:
                    c, d = limit
                    side = (a * d - b * c) // (gcd(a, b) * gcd(c, d))
                    if abs(side) <= 1:
                        yield f'{sign}, the value {BESIDE[side]}'
                        yield f'`{kind}`, the value {BESIDE[side]}'
                if isinstance(figure, list) and len(figure) >= 8 and 4 * len(values) <= len(figure) and state == 1:
                    yield '`village`, at most a quarter of 8 or more villages known, and one holds'
                if isinstance(figure, tuple) and kind not in ('name', 'there') and state >= 0:
                    rows = [q['columns'][c - 1]['rows'][w] for c in q['figures'][f - 1]['columns']]
                    several = list(zip(*rows)) if len({len(row) for row in rows}) == 1 else []
                    if len(several) >= 20 and 4 * sum(all(v is not M for v, _ in year) for year in several) <= len(several):
                        yield f'`{kind}`, at most a quarter of 20 or more years known, and it decides'
            if q['unknown'] == 'open':
                found = pattern_at(states[-1])
                if found < 0:
                    yield f'a pattern unknown with `open`, {WORDS[-found]}'
                    if 1 in states[-1]:
                        yield 'a pattern that is unknown beside a condition that holds'
                if found == 0 and min(states[-1]) < 0:
                    yield 'a pattern that fails beside an unknown condition'
            if min(states[-1]) == 1 and not counted:
                yield 'a pattern that is not counted holds'
        grid.append([pattern_at([0 if state < 0 and q['unknown'] == 'fails' else state for state in each]) for each in states])
    for each in zip(*grid):
        if 1 in each:
            yield 'a pattern of the tehsil'
        elif min(each) < 0:
            yield 'a pattern that holds nowhere and is unknown somewhere'
    if W > 1:
        for each in zip(*grid):
            if set(each) == {1}:
                yield 'a pattern that holds in all of two or more watersheds'
            if set(each) == {0}:
                yield 'a pattern that fails in all of two or more watersheds'
            if max(each) < 0:
                yield 'a pattern that is unknown in all of two or more watersheds'
    for column in q['columns']:
        if W and all(reason == 1 for row in column['rows'] for _, reason in row):
            yield 'a column without a layer'
    for names in q['names']:
        if W and all(reason == 1 for _, reason in names):
            yield 'a column of names without a layer'
    if not q['values']:
        return
    lists = q['lists']
    if lists is None:
        yield 'the lists absent'
    lists = lists or []
    for layer in q['values']:
        if layer is None:
            yield 'a layer of values absent'
        elif not layer:
            yield 'a layer of values without a line'
        elif lists and {v for v, _ in layer} - {v for _, those in lists for v in those or []}:
            yield 'a village with a value in no watershed'
    for layer in [lists, *q['values']]:
        for key, count in Counter(key for key, _ in layer or []).items():
            if count > 1:
                yield 'two equal lines' if len({json.dumps(v) for own, v in layer if own == key}) == 1 else 'two lines that differ'
    held = Counter(v for key in {key for key, _ in lists if key <= W} for v in {v for own, those in lists if own == key for v in those or [] if v is not M and v > 0})
    if held and max(held.values()) > 1:
        yield 'a village in several watersheds'
    for key, those in lists:
        if key > W:
            yield 'a line for a watershed above `W`'
        elif those is not M:
            sound = [v for v in those if v is not M and v > 0]
            if not those:
                yield 'a list without a village'
            elif not sound:
                yield 'a list of 0 and `M` alone'
            if len(set(sound)) < len(sound):
                yield 'a village twice in a list'


# ================================================ questions with an answer

def some_gone(r, W, Y, how=None):
    """For each watershed and year a reason, or 0."""
    how = how or r.choice(['none', 'none', 'none', 'some', 'some', 'some', 'most', 'line', 'layer', 'half'])
    reason = lambda: r.choice([2, 3, 4, 4, 5])
    if how == 'layer':
        return [[1] * Y for _ in range(W)]
    share = {'none': 0, 'some': 0.25, 'half': 0.65, 'most': 0.85, 'line': 0.05}[how]
    gone = [[reason() if r.random() < share else 0 for _ in range(Y)] for _ in range(W)]
    if how == 'line':
        gone = [[2] * Y if r.random() < 0.5 else row for row in gone]
    if how == 'most':
        for row in gone:
            row[r.randrange(Y)] = 0
    return gone


def as_column(rows, gone):
    return {'years': len(rows[0]) if rows else 1, 'rows': [[[M, reason] if reason else [v, 0] for v, reason in zip(row, reasons)] for row, reasons in zip(rows, gone)]}


def some_numbers(r, kind, W, Y):
    how = r.random()
    if kind == 'trend':
        rows = []
        for _ in range(W):
            row = sorted(r.randint(0, r.choice([4, 9, 30])) for _ in range(Y))
            if r.random() < 0.5:
                row.reverse()
            for _ in range(r.choice([0, 0, 1, 1, 2, Y])):
                i, j = r.randrange(Y), r.randrange(Y)
                row[i], row[j] = row[j], row[i]
            if r.random() < 0.12:                           # as many pairs rise as fall
                row = row[:Y // 2] + row[:(Y + 1) // 2][::-1]
            rows.append(row)
        return rows
    low, high = (0, 6) if how < 0.4 else (-9, 9) if how < 0.6 else (0, 40) if how < 0.75 else (-10**9, 10**9) if how < 0.85 else (-E14, E14)
    rows = [[r.randint(low, high) for _ in range(Y)] for _ in range(W)]
    if high == E14 or r.random() < 0.05:
        for row in rows:
            row[r.randrange(Y)] = r.choice([E14, E14, -E14, -10**12, -10**12, E14 - 1])
    return rows


def beside(r, a, b):
    """The number a / b as a limit, or a fraction one unit beside it. Where these are too long, a whole number near it."""
    c, d = near(r, a, b)
    return [c, d] if abs(c) <= E300 and d <= E300 else [a // b + r.randint(0, 1), 1]


def near(r, a, b):
    g = gcd(a, b)
    a, b = a // g, b // g
    how = r.random()
    if how < 0.42:
        times = r.choice([1, 1, 1, 2, 10, 100, 7])
        return [a * times, b * times]
    if how < 0.86:
        side = r.choice([1, -1])
        if b == 1:
            under = r.choice([1, 1, 1, 2, 100, 10**9, 10**17])
            return [a * under + side, under]
        under = side * pow(a, -1, b) % b + b * r.choice([0, 1, 10**6, 10**17]) or b
        return [(a * under - side) // b, under]
    if how < 0.95:
        return [a // b + r.randint(-3, 3), r.choice([1, 1, 3])]
    return r.choice([[E300, 1], [-E300, 1], [1, E300], [-1, E300], [E300 - 1, E300]])


TEXTS = ['safe', 'semi critical', 'critical', 'over exploited', 'not assessed', 'not accessed', 'not accessed', 'no data', 'no data', 'no data', '', '', '', 'hard rock', 'alluvium', 'alluvial', 'saline', 'semi', 'very safe', 'é safe']


def some_text(r, table):
    text = r.choice([own for own, _ in NAMES[table]] * 2 + (['not assessed', 'not accessed'] * 8 if table == 'groundwater' else []) + TEXTS)
    how = r.random()
    if how < 0.5:
        text = r.choice([text.title(), text.upper(), text.capitalize()])
    if how > 0.35:
        text = ''.join(r.choice('-_- \t\n\r') if sign == ' ' else sign for sign in text)
    if r.random() < 0.15:
        text = text.replace(' ', '  ').replace('-', ' - ')
    if r.random() < 0.25:
        text = r.choice([' ', '', '_', '\n ']) + text + r.choice([' ', '-', '\t\t'])
    return text


def some_layer(r, keys, some_value):
    """Lines for most of these keys, some of them twice. Or the layer is absent."""
    if r.random() < 0.08:
        return None
    if r.random() < 0.09:
        return []
    lines = []
    for key in keys:
        if r.random() < 0.9:
            v = M if r.random() < 0.1 else some_value()
            lines.append([key, v])
            how = r.random()
            if how < 0.08:
                lines.append([key, v])
            elif how < 0.2:
                lines.append([key, r.choice([some_value(), M, v[::-1] if isinstance(v, list) else some_value(), v[::-1] if isinstance(v, list) else M, v + [0] if isinstance(v, list) else some_value()])])
    r.shuffle(lines)
    return lines


def some_villages(r):
    """The lists and one layer of values, and what they are made of."""
    pool = list(range(1, r.choice([4, 6, 9, 14])))
    many = r.random() < 0.2

    def some_list():
        how = r.random()
        if how < 0.07:
            return []
        if how < 0.14:
            return r.choice([[0], [M], [0, -3], [M, 0]])
        those = r.sample(pool, r.randint(1, len(pool))) if not many else r.sample(range(1, 21), r.randint(8, 16))
        for _ in range(r.choice([0, 0, 1, 2])):
            those.insert(r.randrange(len(those) + 1), r.choice([0, M, -1, those[0]]))
        return those

    if many:
        pool = list(range(1, 21))
    return some_list, pool, many


def some_values(r, pool, many):
    low, high = r.choice([(0, 9), (0, 40), (-5, 5), (0, 10**6)])
    keys = [v for v in pool if r.random() < (0.15 if many else 0.85)] + ([99] if r.random() < 0.3 else [])
    layer = some_layer(r, keys, lambda: r.randint(low, high))
    return layer if layer is None or not many else [each if r.random() < 0.8 else [each[0], M] for each in layer] + [[v, M] for v in pool if v not in keys and r.random() < 0.7]


def add_figure(r, q, kind):
    """A figure of this kind with the columns that it needs."""
    W, gaps = q['W'], r.choice(['strict', 'skip', 'skip'])
    figure = {'kind': kind, 'columns': [], 'gaps': gaps}
    long = r.random() < 0.2
    Y = 1 if kind == 'there' else r.randint(20, 40) if long else r.choice([4, 5, 5, 5, 6, 7, 8] if kind == 'trend' else [1, 2, 3, 4, 5, 6])
    how = 'most' if long and r.random() < 0.7 else None
    if kind == 'name':
        figure['table'] = r.choice(['groundwater', 'groundwater', 'aquifer'])
        gone = some_gone(r, W, 1, r.choice(['none', 'some', 'some', 'line', 'layer'])) if W else []
        q['names'].append([[M, reason] if reason else [some_text(r, figure['table']), 0] for reason, in gone])
        figure['columns'] = [len(q['names'])]
    elif kind == 'village':
        if q['made'] is None:
            q['made'] = some_villages(r)
            q['lists'] = some_layer(r, range(1, W + r.choice([1, 1, 2])), q['made'][0])
        if not q['values'] or r.random() < 0.6:
            q['values'].append(some_values(r, *q['made'][1:]))
        figure['columns'] = [r.randint(1, len(q['values']))]
    else:
        old = [c for c, column in enumerate(q['columns'], 1) if column['years'] >= (5 if kind == 'trend' else 1) and (kind != 'there' or column['years'] == 1)]
        if kind in ('mean', 'trend', 'there', 'total') and old and r.random() < 0.25:
            figure['columns'] = [r.choice(old)]
            return figure
        several = kind in ('total', 'part', 'years') and not long and r.random() < 0.3      # different reasons in each column
        count = {'part': 2, 'total': r.choice([1, 2, 2, 3, 3, 20 if r.random() < 0.35 else 2]), 'years': r.choice([1, 2, 2, 3, 20 if r.random() < 0.35 else 2])}.get(kind, 1)
        if several and kind == 'total':
            count, Y, figure['gaps'] = r.choice([2, 3]), max(Y, 3), 'strict'
        numbers = [some_numbers(r, kind, W, Y) for _ in range(count)]
        if kind == 'part':
            dry = r.choice([0, 0, 0.3, 1 if r.random() < 0.6 else 0])
            numbers[1] = [[0 if r.random() < dry else abs(v) or r.choice([0, 1]) for v in row] for row in numbers[1]]
        if count == 20 and r.random() < 0.7:
            numbers = [[[E14 - r.choice([0, 0, 1]) for _ in row] for row in each] for each in numbers]
        for i, each in enumerate(numbers):
            if kind == 'total' and i and not several and r.random() < 0.5:
                each = some_numbers(r, kind, W, r.randint(1, 5))
            gone = some_gone(r, W, len(each[0]) if each else 1, ('none' if r.random() < 0.8 else 'some') if count == 20 else how or (r.choice(['half', 'half', 'half', 'layer', 'none']) if kind == 'there' else 'half' if several else None) if i == 0 else 'half' if several else r.choice([None, 'none', how or 'none']))
            q['columns'].append(as_column(each, gone))
            figure['columns'].append(len(q['columns']))
        if kind == 'part' and long and how:                 # years in which both are known
            for one, other in zip(*(q['columns'][c - 1]['rows'] for c in figure['columns'])):
                other[:] = [[abs(b[0]), 0] if a[0] is not M and b[0] is not M else [r.randint(1, 9), 0] if a[0] is not M else [M, 4] for a, b in zip(one, other)]
        if kind == 'years':
            sums = [sum(v for v, _ in year) for w in range(W) for year in zip(*(q['columns'][c - 1]['rows'][w] for c in figure['columns'])) if all(v is not M for v, _ in year)]
            figure['limit'] = max(-E16, min(E16, r.choice(sums or [5]) + r.choice([0, 0, 0, 1, 1, -1]))) if r.random() < 0.95 else r.choice([E16, -E16, E14 + 1])
    return figure


def set_crit(r, q):
    """`crit` at the limit of one of the trends, or just below it, or that of the code."""
    q['crit'] = r.choice([384_145_882, 384_145_882, 384_145_882, 0, 10**9, 10**8])
    exact, found = [], []
    for figure in q['figures']:
        if figure['kind'] == 'trend':
            for row in q['columns'][figure['columns'][0] - 1]['rows']:
                used = [v for v, _ in row if v is not M]
                k = len(used)
                s = sum((b > a) - (b < a) for i, a in enumerate(used) for b in used[i + 1:])
                found.append((k, s))
                spread = k * (k - 1) * (2 * k + 5) - sum(t * (t - 1) * (2 * t + 5) for t in Counter(used).values())
                top = 18 * 10**8 * (abs(s) - 1)**2
                if k >= 5 and spread and top // spread <= 10**9:
                    exact += [top // spread] * (12 if top % spread == 0 else 1)
    flat = any(k >= 5 and s == 0 for k, s in found)
    if flat and r.random() < 0.6:
        q['crit'] = r.choice([0, 10**6, 5 * 10**6])
    elif exact and r.random() < 0.8:
        q['crit'] = max(0, r.choice(exact) - r.choice([0, 0, 1]))


def some_patterns(r, q):
    """Conditions whose limits lie at the figures, many of them so that a watershed meets the whole pattern."""
    figures = [[figure_at(q, f, w) for f in range(len(q['figures']))] for w in range(q['W'])]
    for _ in range(r.choice([2, 3, 4, 5, 6, 7])):
        if q['patterns'] and r.random() < 0.06:
            q['patterns'].append(json.loads(json.dumps(r.choice(q['patterns']))))
            continue
        w, aim, conditions = r.randrange(max(1, q['W'])), r.random() < 0.7, []
        for _ in range(20 if r.random() < 0.03 else r.choice([1, 1, 2, 2, 3])):
            if conditions and r.random() < 0.05:
                conditions.append(json.loads(json.dumps(r.choice(conditions))))
                continue
            f = r.randrange(len(q['figures']))
            for turn in range(6):
                values = []
                for u in [w] if r.random() < 0.8 else range(q['W']):
                    if u < q['W']:
                        figure = figures[u][f]
                        values += [(v, 1) for v, reason in figure if not reason] if isinstance(figure, list) else [figure[:2]] if isinstance(figure, tuple) and not figure[2] else []
                limit = beside(r, *r.choice(values)) if values else [r.randint(-1, 9), r.choice([1, 1, 2])]
                sign = r.choice(SIGNS)
                if not aim or not q['W'] or state_at(figures[w][f], sign, limit, 'open') != 0:
                    break
            conditions.append([f + 1, sign, limit])
        q['patterns'].append([r.choice([1, 1, 0]), conditions])


def some_question(r, W=None, kinds=None):
    W = W if W is not None else r.choice([0 if r.random() < 0.3 else 1, 1, 1, 2, 2, 2, 3, 3, 4, 5])
    q = {'question': 'patterns', 'W': W, 'unknown': r.choice(['open', 'open', 'open', 'fails', 'fails']), 'unrated': r.choice(['stressed', 'blank']), 'crit': 384_145_882, 'columns': [], 'names': [], 'lists': None, 'values': [], 'figures': [], 'patterns': [], 'made': None}
    for kind in kinds or r.sample(KINDS_OF_FIGURE, r.choice([3, 4, 5, 6])) + r.choices(KINDS_OF_FIGURE, k=r.choice([0, 1, 2])):
        q['figures'].append(add_figure(r, q, kind))
    set_crit(r, q)
    if r.random() > 0.015 or kinds:
        some_patterns(r, q)
    del q['made']
    return q


# ------------------------------------------------ the published table

HA = 10**8
PUBLISHED = [[1, [[1, '≠', [0, 1]], [2, '=', [-1, 1]]]], [1, [[3, '≥', [2, 1]], [4, '≥', [2, 1]]]], [1, [[5, '<', [30, 100]], [6, '=', [-1, 1]]]], [1, [[7, '>', [30 * HA, 1]], [8, '>', [30 * HA, 1]]]],
             [1, [[9, '>', [50 * HA, 1]]]], [1, [[10, '≥', [1, 1]]]], [0, [[11, '>', [17, 1]], [12, '>', [33, 1]]]], [0, [[13, '<', [100, 1]]]]]
TITLES = ['groundwater stress', 'drought', 'irrigation risk', 'low yield', 'forest loss', 'mining', 'castes and tribes', 'few works']


def some_published(r):
    W, Y = r.choice([1, 2, 3, 4]), r.choice([5, 5, 6, 8])
    q = {'question': 'patterns', 'W': W, 'unknown': r.choice(['open', 'open', 'open', 'fails', 'fails']), 'unrated': r.choice(['stressed', 'blank']), 'crit': 384_145_882, 'columns': [], 'names': [], 'lists': None, 'values': []}
    falling = lambda top: [sorted((r.randint(0, top) for _ in range(Y)), reverse=r.random() < 0.8) for _ in range(W)]
    close_to = lambda limit, unit: [[limit * unit + r.choice([-1, 0, 1, 1, unit])] for _ in range(W)]
    whole = [[1000 * v for v in row] for row in falling(9)]
    share = [[v * 3 // 10 + r.choice([0, 0, 0, -1, 1]) if v else 0 for v in row] for row in whole]
    half = close_to(15, HA)
    two = [[30 * HA - one + r.choice([-1, 0, 1, 1])] for one, in half]
    weeks = [[r.choice([0, 2, 3, 3, 4]) for _ in range(Y)] for _ in range(W)]
    for rows in (falling(20), weeks, [[r.choice([0, 1, 2, 3]) for _ in range(Y)] for _ in range(W)], [[r.choice([1, 2, 2, 3]) for _ in range(Y)] for _ in range(W)], share, whole, half, two, close_to(30, HA), close_to(50, HA), [[1]] * W):
        q['columns'].append(as_column(rows, some_gone(r, W, len(rows[0]), r.choice(['none', 'none', 'none', 'some', 'line', 'layer']))))
    works = [[r.randint(0, 9) for _ in range(12)] for _ in range(W)]
    for row in works:
        row[0] += max(0, 99 + r.choice([0, 0, 1, -40]) - sum(row))
    q['columns'].append(as_column(works, some_gone(r, W, 12, r.choice(['none', 'none', 'some', 'line']))))
    q['names'].append([[M, 2] if r.random() < 0.1 else [some_text(r, 'groundwater'), 0] for _ in range(W)])
    q['lists'] = some_layer(r, range(1, W + 1), lambda: r.sample(range(1, 9), r.randint(1, 5)))
    q['values'] = [some_layer(r, range(1, 9), lambda: r.choice([limit, limit, limit + 1, 5])) for limit in (17, 33)]
    of = lambda kind, *columns, gaps='skip', **more: {'kind': kind, 'columns': list(columns), 'gaps': gaps, **more}
    q['figures'] = [of('name', 1, table='groundwater'), of('trend', 1), of('years', 2, 3, limit=5), of('mean', 4), of('part', 5, 6), of('trend', 6), of('total', 7, 8, gaps='strict'), of('total', 9, gaps='strict'), of('total', 10, gaps='strict'), of('there', 11), of('village', 1), of('village', 2), of('total', 12)]
    return {**q, 'patterns': PUBLISHED}


def places_of_published(q):
    for state in ('holds', 'fails', 'is unknown'):
        for i, title in enumerate(TITLES):
            if any((state == 'is unknown') if v is M else state == ('fails', 'holds')[v] for v, _ in (line[0][i] for line in answer_of(q)['answer']['watersheds'])):
                yield f'{title} {state}'


# ================================================ refusals

def new_column(q, r, Y, v=1):
    q['columns'].append({'years': Y, 'rows': [[[v, 0] for _ in range(Y)] for _ in range(q['W'])]})
    return len(q['columns'])


def figure_with(**changes):
    """One more figure, sound but for the changes. `years` are those of its new columns, or `columns` are given."""
    def act(q, r):
        figure = {'kind': 'mean', 'gaps': 'skip', **{name: v for name, v in changes.items() if name not in ('years', 'columns')}}
        columns = changes.get('columns')
        figure['columns'] = columns(q, r) if columns else [new_column(q, r, Y) for Y in changes['years']]
        q['figures'].append(figure)
    return act


def put(name, v):
    def act(q, r):
        q[name] = v
    return act


def only_w(v):
    """A number of watersheds, and nothing else that can be read."""
    def act(q, r):
        for member in list(q):
            if member != 'question':
                q[member] = r.choice([M, 'x', [], [3]])
                if r.random() < 0.5:
                    del q[member]
        q['W'] = v
    return act


def condition_with(f=None, sign='=', limit=(1, 1)):
    """One more condition in one of the patterns. f says how far from the last figure its own is, or is None for the first."""
    def act(q, r):
        r.choice(q['patterns'][:100])[1].append([1 if f is None else 0 if f == 'none' else M if f == 'M' else len(q['figures']) + f, sign, list(limit)])
    return act


def counted_as(v):
    def act(q, r):
        r.choice(q['patterns'])[0] = v
    return act


def conditions_of(count):
    def act(q, r):
        q['patterns'].append([1, [[1, '≥', [0, 1]] for _ in range(count)]])
    return act


def a_cell(v, reason):
    def act(q, r):
        c = new_column(q, r, r.randint(1, 5))
        r.choice(q['columns'][c - 1]['rows'][r.randrange(q['W'])])[:] = [v, reason]
    return act


def a_name(text, reason):
    def act(q, r):
        q['names'].append([['safe', 0] for _ in range(q['W'])])
        r.choice(q['names'][-1])[:] = [text, reason]
    return act


def a_list(key, villages):
    def act(q, r):
        q['lists'] = q['lists'] or []
        q['lists'].insert(r.randint(0, len(q['lists'])), [q['W'] + 1 if key == 'above' else key, villages])
    return act


def an_amount(key, v):
    def act(q, r):
        q['values'].append([[1, 1], [key, v], [2, 5]])
    return act


def below_0(is_used, first=(3, 0)):
    """A second number of `part` below 0."""
    def act(q, r):
        one, other = new_column(q, r, 3), new_column(q, r, 3)
        w, y = r.randrange(q['W']), r.randrange(3)
        q['columns'][one - 1]['rows'][w][y] = list(first)
        q['columns'][other - 1]['rows'][w][y] = [-1, 0]
        q['figures'].append({'kind': 'part', 'columns': [one, other], 'gaps': 'skip'})
        if is_used:
            q['patterns'].append([1, [[len(q['figures']), '<', [1, 2]]]])
    return act


FAULTS = [('Argument', what, act) for what, act in (
    ('`W` of -1', put('W', -1)), ('`W` of 100,001', put('W', 100_001)), ('`W` that is `M`', put('W', M)), ('`W` of -1, and the rest cannot be read', only_w(-1)), ('`W` of 100,001, and the rest cannot be read', only_w(100_001)), ('another word for `unrated`', put('unrated', 'open')), ('`M` for `unknown`', put('unknown', M)), ('`M` for `unrated`', put('unrated', M)), ('`M` for `crit`', put('crit', M)), ('`M` for `gaps`', figure_with(gaps=M, years=[2])), ('`M` for a column', figure_with(columns=lambda q, r: [M])), ('`M` for `limit`', figure_with(kind='years', limit=M, years=[2])),
    ('`M` for the table of names', figure_with(kind='name', table=M, columns=lambda q, r: [a_name('safe', 0)(q, r), len(q['names'])][1:])), ('`M` for `kind`', figure_with(kind=M, years=[2])), ('`M` for `counted`', counted_as(M)), ('`M` for a figure', condition_with('M')), ('`M` for a sign', condition_with(sign=M)), ('a limit of `M`', condition_with(limit=(M, 1))), ('a limit over `M`', condition_with(limit=(1, M))),
    ('another word for `unknown`', put('unknown', 'fail')), ('`crit` of -1', put('crit', -1)), ('`crit` of 10^9 + 1', put('crit', 10**9 + 1)), ('another `kind`', figure_with(kind='median', years=[2])), ('another word for `gaps`', figure_with(gaps='all', years=[2])), ('another word for the `gaps` of `there`', figure_with(kind='there', gaps='', years=[1])),
    ('no column', figure_with(kind='total', years=[])), ('`mean` of two columns', figure_with(years=[2, 2])), ('`total` of 21 columns', figure_with(kind='total', years=[1] * 21)), ('`years` of 21 columns', figure_with(kind='years', limit=1, years=[1] * 21)), ('`part` of one column', figure_with(kind='part', years=[2])), ('`part` of three columns', figure_with(kind='part', years=[2] * 3)),
    ('column 0', figure_with(columns=lambda q, r: [0])), ('a column that is not there', figure_with(columns=lambda q, r: [len(q['columns']) + 1])), ('names that are not there', figure_with(kind='name', table='aquifer', columns=lambda q, r: [len(q['names']) + 1])), ('values that are not there', figure_with(kind='village', columns=lambda q, r: [len(q['values']) + 1])),
    ('a column twice in `total`', figure_with(kind='total', columns=lambda q, r: [new_column(q, r, 2)] * 2)), ('a column twice in `years`', figure_with(kind='years', limit=1, columns=lambda q, r: [new_column(q, r, 2)] * 2)), ('`part` with different years', figure_with(kind='part', years=[5, 1])), ('`years` with different years', figure_with(kind='years', limit=1, years=[2, 2, 3])),
    ('`there` with two cells', figure_with(kind='there', years=[2])), ('`limit` of 10^16 + 1', figure_with(kind='years', limit=E16 + 1, years=[2])), ('`limit` of -10^16 - 1', figure_with(kind='years', limit=-E16 - 1, years=[2])), ('another table of names', figure_with(kind='name', table='soil', columns=lambda q, r: [a_name('safe', 0)(q, r), len(q['names'])][1:])),
    ('`counted` of 2', counted_as(2)), ('`counted` of -1', counted_as(-1)), ('figure 0', condition_with('none')), ('a figure that is not there', condition_with(1)), ('another sign', condition_with(sign='~')), ('a limit above 10^300', condition_with(limit=(E300 + 1, 1))), ('a limit below -10^300', condition_with(limit=(-E300 - 1, 1))), ('a limit over 0', condition_with(limit=(1, 0))), ('a limit over 10^300 + 1', condition_with(limit=(1, E300 + 1))))] + [
    ('Size', what, act) for what, act in (
        ('1,001 figures', lambda q, r: q['figures'].extend([q['figures'][0]] * (1_001 - len(q['figures'])))), ('101 patterns', lambda q, r: q['patterns'].extend([[1, [[1, '=', [1, 1]]]] for _ in range(101 - len(q['patterns']))])), ('no condition', conditions_of(0)), ('21 conditions', conditions_of(21)), ('a row of 0 cells', lambda q, r: new_column(q, r, 0)), ('a row of 1,001 cells', lambda q, r: new_column(q, r, 1_001)),
        ('`there` with 0 cells', figure_with(kind='there', years=[0])), ('a list of 10,001 villages', a_list(1, list(range(1, 10_002)))), ('the same for a watershed above `W`', a_list('above', [0] * 10_001)), ('a name of 1,001 signs', a_name('x' * 1_001, 0)), ('a name of 1,001 spaces', a_name(' ' * 1_001, 0)))] + [
    ('Range', what, act) for what, act in (
        ('a number of 10^14 + 1', a_cell(E14 + 1, 0)), ('a number of -10^14 - 1', a_cell(-E14 - 1, 0)), ('reason 6', a_cell(M, 6)), ('reason -1', a_cell(M, -1)), ('`M` with reason 0', a_cell(M, 0)), ('a number with a reason', a_cell(7, 4)), ('reason 6 of a name', a_name(M, 6)), ('reason -1 of a name', a_name(M, -1)), ('a name `M` with reason 0', a_name(M, 0)), ('a name with a reason', a_name('safe', 2)),
        ('a sign of 1,114,112', a_name([115, 1_114_112], 0)), ('a sign of -1', a_name([-1], 0)), ('`M` for a reason', a_cell(M, M)), ('`M` for the reason of a number', a_cell(7, M)), ('`M` for the reason of a name', a_name('safe', M)), ('`M` for a sign of a name', a_name([115, M], 0)), ('a list with the key `M`', a_list(M, [1])), ('a value with the key `M`', an_amount(M, 5)), ('a list with the key 0', a_list(0, [1])), ('a value of village 0', an_amount(0, 5)), ('a value of village -1', an_amount(-1, M)), ('a value of 10^14 + 1', an_amount(3, E14 + 1)), ('a value of -10^14 - 1', an_amount(3, -E14 - 1)),
        ('a second number below 0', below_0(True)), ('the same in a figure that no pattern uses', below_0(False)), ('the same beside a missing first number', below_0(False, (M, 4))))]
FAULT_NAMES = [f'{name}, {what}' for name, what, _ in FAULTS]
PAIRS = [('Argument', 'Size'), ('Argument', 'Range'), ('Size', 'Range')]


def refused(r, faults):
    q = some_question(r, r.choice([1, 2, 3]))
    while not q['patterns']:
        q = some_question(r, 2)
    for _, _, act in sorted(faults, key=lambda each: (each[1].startswith('`W`'), each[0] == 'Argument')):    # the number of watersheds last
        act(q, r)
    return q


# ================================================ large ones

def large(W, kinds, patterns, conditions, seed, unknown='open'):
    r = random.Random(seed)
    q = {**some_question(r, W, kinds), 'unknown': unknown}
    signs = [[r.randint(1, len(kinds)), r.choice(SIGNS), [r.randint(-1, 9), r.choice([1, 2, 7])]] for _ in range(60)]
    q['patterns'] = [[r.choice([0, 1]), [r.choice(signs) for _ in range(conditions)]] for _ in range(patterns)]
    return q


def long_rows(years_of):
    r = random.Random(5)
    q = some_question(r, 2, ['mean'])
    q['columns'] = [{'years': years_of, 'rows': [[[r.randint(1, 10**6), 0] if r.random() < 0.2 else [M, 4] for _ in range(years_of)] for _ in range(2)]} for _ in range(20)]
    of = lambda kind, *columns, **more: {'kind': kind, 'columns': list(columns), 'gaps': 'skip', **more}
    q['figures'] = [of('mean', 1), of('trend', 2), of('part', 3, 4), of('total', *range(1, 21)), of('years', 5, 6, limit=10**6), of('part', 7, 7)]
    q['patterns'] = []
    q['patterns'] = [[1, [[f, sign, beside(r, *figure_at(q, f - 1, w)[:2])]]] for f in range(1, 7) for sign in ('<', '≥') for w in (0, 1)]
    return q


def long_list(count, last):
    return {'question': 'patterns', 'W': 3, 'unknown': 'open', 'unrated': 'blank', 'crit': 0, 'columns': [], 'names': [], 'lists': [[w, list(range(w, w + count))] for w in (1, 2, 3)], 'values': [[[v, last if v == count else M] for v in range(1, count + 1)]], 'figures': [{'kind': 'village', 'columns': [1], 'gaps': 'skip'}], 'patterns': [[1, [[1, '>', [17, 1]]]], [1, [[1, '<', [17, 1]]]]]}


def many_figures(count):
    q = some_question(random.Random(8), 3, KINDS_OF_FIGURE)
    q['figures'] = [q['figures'][i % 8] for i in range(count)]
    q['patterns'] = [[1, [[10 * p + 1 + i, '≥' if i % 2 else '≤', [1, 2]] for i in range(10)]] for p in range(100)]
    return q


LARGE = [('5,000 watersheds, 100 patterns of 20 conditions', lambda: large(5_000, KINDS_OF_FIGURE, 100, 20, 1), None), ('the same with `fails`', lambda: large(5_000, KINDS_OF_FIGURE, 100, 20, 2, 'fails'), None), ('100,000 watersheds, 2 patterns', lambda: large(100_000, ['mean', 'there'], 2, 2, 3), None), ('100,001 watersheds', lambda: {**large(3, ['mean'], 1, 1, 4), 'W': 100_001}, 'Argument'),
         ('rows of 1,000 years, a fifth known', lambda: long_rows(1_000), None), ('rows of 1,001 years', lambda: long_rows(1_001), 'Size'), ('lists of 10,000 villages, one known and above', lambda: long_list(10_000, 18), None), ('lists of 10,000 villages, one known and at the limit', lambda: long_list(10_000, 17), None), ('lists of 10,001 villages', lambda: long_list(10_001, 18), 'Size'),
         ('1,000 figures', lambda: many_figures(1_000), None), ('1,001 figures', lambda: many_figures(1_001), 'Size')]


# ================================================ all together

KINDS = ['patterns', 'published', 'refused', 'two faults', 'large']
SOME = {'patterns': some_question, 'published': some_published}
FEW = {'published': [f'{title} {state}' for state in ('holds', 'fails', 'is unknown') for title in TITLES if (title, state) != ('mining', 'is unknown')] + ['mining is unknown']}


def cases_of(kind):
    """All that has to be reached by at least 20 of 2,000 questions of this kind."""
    return {'patterns': SLIPS + PLACES, 'published': FEW['published'], 'refused': FAULT_NAMES, 'two faults': [f'{one} and {other}' for one, other in PAIRS] + [f'{name}, beside another' for name in FAULT_NAMES], 'large': [name for name, _, _ in LARGE]}[kind]


def made(seed=1, count=2000, kind='patterns'):
    """(question, cases, answer), all from this file."""
    both = [(i, j) for i, one in enumerate(FAULTS) for j, other in enumerate(FAULTS) if (one[0], other[0]) in PAIRS]
    random.Random(seed).shuffle(both)
    for turn in range(count):
        r = random.Random(f'{seed} {kind} {turn}')
        if kind == 'large':
            if turn < len(LARGE):
                name, question, refusal = LARGE[turn]
                question = question()
                yield question, [name], {'refused': refusal} if refusal else answer_of(question)
            continue
        if kind == 'refused':
            i = turn % len(FAULTS)
            yield json.loads(json.dumps(refused(r, [FAULTS[i]]))), [FAULT_NAMES[i]], {'refused': FAULTS[i][0]}
            continue
        if kind == 'two faults':
            i, j = both[turn % len(both)]
            yield json.loads(json.dumps(refused(r, [FAULTS[i], FAULTS[j]]))), [f'{FAULTS[i][0]} and {FAULTS[j][0]}', *(f'{FAULT_NAMES[k]}, beside another' for k in (i, j))], {'refused': FAULTS[i][0]}
            continue
        question = json.loads(json.dumps(SOME[kind](r)))
        ASKED.clear()
        answer = answer_of(question)
        if kind == 'published':
            yield question, list(places_of_published(question)), answer
            continue
        asked = set(ASKED)
        cases = list(places_of(question))
        for name in SLIPS:
            if name in asked:
                SLIP[0] = name
                try:
                    if answer_of(question) != answer:
                        cases.append(name)
                finally:
                    SLIP[0] = None
        yield question, cases, answer


def questions(seed, count, answer, kind='patterns'):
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
    import pattern_engine
    bad = 0
    for kind in kinds:
        seen, reached, different = Counter(), Counter(), 0
        for question, cases, answer in made(seed, count, kind):
            seen.update(set(cases))
            reached['refused' if 'refused' in answer else 'answered'] += 1
            got = pattern_engine.answer(question)
            if got != answer:
                different += 1
                if different < 3:
                    print('DIFFERENT', json.dumps(question)[:1500], str(got)[:600], str(answer)[:600])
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
