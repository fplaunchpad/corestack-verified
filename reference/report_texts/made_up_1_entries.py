"""Made-up questions for rule_1_entries.py, with counts of what they reach.

    made_up_1_entries.py [SEED [COUNT [KIND ...]]]
    made_up_1_entries.py SEED COUNT KIND ... --write

Makes COUNT (2,000) questions of each kind: `rows`, `names`, and `e298` to `e316` for the entries of
section 17. Prints how often each case occurs, and ends with an error when a case of the list occurs
less than 20 times in 2,000 questions. With --write it prints one line of JSON for each question
instead: the kind, the question, the answer and the names of its cases. A question depends only on
the seed, its kind and its number.

For another program:

    questions(kind, seed, count, answer)    gives (question, answer(question), names of cases)

`answer` is any function from a question to its answer. Without it that of rule_1_entries.py is
taken. The names of the cases come from rule_1_entries.py in any case, and an error of its inner
comparison stops this program.

Two of five questions are refused on purpose: Argument, Size and Range take turns with every two of
them and with all three, and so do the faults of each. That the first of the planned reasons is
given is looked at here.
"""
import copy
import json
import random
import sys
from collections import Counter
from fractions import Fraction
from math import ceil, floor, isqrt, log, sqrt

import rule_1_entries as own
from rule_1_entries import AMOUNT, AREA, CROPS, ENTRIES, GAPS, HOW, M, MILLION, ONLY_ONE, SHARES, TABLES

USUAL = 384_145_882
OLD = -10**12             # the mark of other rules, here a number like any other
MANY_BODIES = 128         # a share of 128 bodies can end in a half
REASONS = range(1, 6)


def within(value, limits):
    return max(limits[0], min(limits[1], value))


def near(r, value):
    return value + r.choice([-1, 0, 0, 1])


def holes(r):
    """How often a cell is missing in one question: never in two of five."""
    return r.choice([0, 0, 0.1, 0.25, 0.5])


def missing(r):
    return [M, r.choice(REASONS)]


# ================================================================ lists for a trend

def series(r, n):
    """Changes, with and without a trend and with and without equal values."""
    form = r.choice(['up', 'down', 'few values', 'few values', 'any', 'one pair', 'steps', 'sum 0', 'four the same'])
    size = r.choice([1, 1, 5, 1_000])
    if form in ('up', 'down', 'one pair'):
        those = sorted(r.sample(range(-n, 2 * n), n))
        if form == 'one pair' and n > 1:
            i = r.randrange(n - 1)
            those[i], those[i + 1] = those[i + 1], those[i]
    elif form == 'steps':
        those = sorted(r.randint(-2, 3) for _ in range(n))
    elif form == 'few values':
        those = [r.randint(-1, 1) for _ in range(n)]
    elif form == 'four the same':
        those = [r.randint(-1, 1)] * n
        those[r.choice([0, -1])] += r.choice([-1, 1])
    elif form == 'sum 0':
        those = [i - n // 2 for i in range(n)]
        those[-1] -= sum(those)
        if r.random() < 0.4:              # a large first value, and then a sum that goes back to 0
            those = [n - 1] + [-1] * (n - 1)
    else:
        those = [r.randint(-9, 9) for _ in range(n)]
    if form == 'down' or r.random() < 0.4:
        those = those[::-1] if r.random() < 0.6 else [-v for v in those]
    return [v * size for v in those]


def areas_of(r, n):
    """The same with no value below 0."""
    those = series(r, n)
    return [v - min(those) + r.choice([0, 0, 1]) for v in those] if min(those) < 0 or r.random() < 0.5 else those


def crit_for(r, values, usual=0.35):
    """A limit at the border between a trend and none for these values, or beside it."""
    if r.random() < usual or len(values) < 5:
        return r.choice([USUAL] * 4 + [0, 1, 10**9, r.randint(0, 10**9)])
    k = len(values)
    S = balance(values)
    V = k * (k - 1) * (2 * k + 5) - sum(n * (n - 1) * (2 * n + 5) for n in Counter(values).values())
    if S == 0:
        return USUAL
    border = Fraction(18 * (abs(S) - 1)**2 * 10**8, V)
    return within(r.choice([ceil(border), ceil(border), ceil(border) - 1, floor(border) + 1]), (0, 10**9))


def at_the_border(r, lines, name, level=False):
    """Five years for each line, and a limit at the border between a trend and none, or beside it.
    18 (|S| - 1)^2 10^8 / V is a whole number with four equal values, where V = 144 and S = 4 or -4,
    and without equal values, where V = 300. Some lines have S = 0, 1 or -1. Gives the limit."""
    form = r.choice(['four the same'] * 3 + ['no ties'] * 3 + ['S is small'])
    crit = 112_500_000 if form == 'four the same' else USUAL
    if form == 'no ties':
        order = r.sample(range(1, 6), 5)
        crit = 6_000_000 * (abs(balance(order)) - 1)**2 if balance(order) else USUAL
    for line in lines:
        v = r.randint(1, 9)
        those = [v] * 5
        those[r.choice([0, 4])] += r.choice([-1, 1])
        if form == 'no ties':
            those = [v * i for i in order]
        while form == 'S is small' and abs(balance(those)) > 1:
            those = [r.randint(0, 3) for _ in range(5)]
        line[name] = [b - a for a, b in zip([0, *those], those)] if level else those
    return within(crit + r.choice([-1, -1, 0, 0, 1]), (0, 10**9))


def balance(values):
    """S: the pairs that go up without those that go down."""
    return sum((b > a) - (b < a) for i, a in enumerate(values) for b in values[i + 1:])


def one_stressed(r, lines, name):
    """The first watershed gets worse and the others do not, and the areas of all are 2,000,000."""
    for i, line in enumerate(lines):
        line[name] = [5, 4, 3, 2, 1] if i == 0 else [1, 2, 3, 4, 5]
        line['area'] = 2 * r.randint(0, 400_000) + 1 if i == 0 else 0
    lines[-1]['area'] = 2 * MILLION - lines[0]['area']


def years_of(r, trend=True):
    return r.choice([1, 1, 2, 4, 5, 5, 5, 5, 5, 5, 6, 7, 10] if trend else [1, 1, 2, 3, 4, 6])


def sums(values):
    return [sum(values[:i + 1]) for i in range(len(values))]


# ================================================================ sections 15 and 16

def make_rows(r, how=None):
    how = how or r.choice([*HOW, 'trend', 'level'])
    c = 1 if how in ONLY_ONE else r.choice([1, 2, 2])
    rows = []
    for _ in range(r.choice([1, 3, 5, 7])):
        p = r.choice([0, 0.1, 0.1, 0.3, 0.5, 1])
        n = r.choice([0, 1, 2, 3, 4, 6]) if how not in ('trend', 'level') else r.choice([0, 1, 4, 5, 5, 5, 6, 10])
        xs = series(r, n) if n and how != 'frequent' else [r.randint(-2, 1) for _ in range(n)]
        if how == 'level' and n and r.random() < 0.7:          # the totals, and not the values, have the form
            xs = [b - a for a, b in zip([0, *xs], xs)]
        if how in HOW[:4] and r.random() < 0.6:
            xs = [-abs(x) for x in xs]
        if how in ('trend', 'level') and not rows and r.random() < 0.75:
            line, p = {}, 0
            border = at_the_border(r, [line], 'x', how == 'level')
            xs = line['x']
            n = 5
        elif not rows:
            border = None
        ys = r.choice([[r.randint(0, 4) for _ in range(n)], [r.randint(0, 2) for _ in range(n)], [0] * n, [r.randint(1, 9) for _ in range(n)], [r.choice([1, 2]) for _ in range(n)]])
        rows.append([[[v, 0] if r.random() >= p else missing(r) for v in entry] for entry in (zip(xs, ys) if c == 2 else zip(xs))])
    known = [cell[0][0] for cell in rows[0] if cell[0][1] == 0]
    crit = border if border is not None else crit_for(r, sums(known) if how == 'level' else known, 0.2)
    q = {'question': 'rows', 'c': c, 'how': how, 'gaps': r.choice(GAPS), 'scale': r.choice([1, 1, 1, 1, 1, 1, 100, 10_000, MILLION, r.randint(1, MILLION)]), 'crit': crit, 'rows': rows}
    if r.random() < 0.28 and how in ONLY_ONE + ('ratios',):    # the longest row
        rows[0] = [[[r.randint(0, 9), 0] for _ in range(c)] for _ in range(100 if how == 'ratios' else 1_000)]
    return q


SEPARATORS = {45: 'a hyphen', 95: 'an underscore', 9: 'a tab', 10: 'a line end', 13: 'a carriage return', 32: 'a space'}
ALIKE = {'k': '\u212a', 's': '\u017f', 'a': '\u00e5', 'e': '\u00e9', 'c': '\u0441', 'l': '1', 'd': 'dd', ' ': '\u00a0', 'i': '\u0131'}


def spelled(r, text):
    """Another spelling of the same name."""
    separators = list(SEPARATORS)
    found = []
    for c in text:
        if c == ' ':
            found += r.choices(separators, k=r.choice([1, 1, 2, 3]))
        else:
            found.append(ord(c.upper() if r.random() < 0.4 else c))
    return r.choices(separators, k=r.choice([0, 0, 1, 2])) + found + r.choices(separators, k=r.choice([0, 0, 1, 2]))


def make_name(r, table, tags):
    form = r.choice(['name'] * 5 + ['no data', 'nothing', 'nothing', 'absent', 'absent', 'other table', 'alike', 'part', 'numbers', 'long'])
    text = r.choice([*TABLES[table]])
    if form == 'name':
        name = spelled(r, text)
        tags.add(f'the name `{text}` in some spelling')
        tags.update(f'{words} in a name that is found' for c, words in SEPARATORS.items() if c in name)
    elif form == 'no data':
        name = spelled(r, 'no data')
        tags.add('`no data` in some spelling')
    elif form == 'nothing':
        name = r.choices(list(SEPARATORS), k=r.choice([0, 1, 3]))
        tags.add('an empty text' if not name else 'only signs that become spaces')
    elif form == 'absent':
        name = r.choice(REASONS)
        tags.add(f'absent, reason {name}')
    elif form == 'other table':
        name = spelled(r, r.choice([*TABLES['aquifer' if table == 'groundwater' else 'groundwater'], 'sand', 'no-one']))
        tags.add('a name that is not in this table')
    elif form == 'alike':
        i = r.choice([i for i, c in enumerate(text) if c in ALIKE])
        name = [ord(c) for c in text[:i] + ALIKE[text[i]] + text[i + 1:]]
        tags.add('a name with one sign that looks alike or is too many')
    elif form == 'part':
        name = [ord(c) for c in r.choice([text[:-1], text[1:], text.replace(' ', '') + ' x', text + ' ' + text])]
        tags.add('a part of a name, or more than a name')
    elif form == 'numbers':
        name = [r.choice([0, own.LARGEST_CHARACTER, 55_296, 64, 91, 96, 123, r.randint(0, own.LARGEST_CHARACTER)]) for _ in range(r.randint(1, 5))]
        tags.update(words for c, words in ((0, 'the character 0'), (own.LARGEST_CHARACTER, 'the character 1,114,111')) if c in name)
    else:
        name = spelled(r, text)
        name += r.choices([32, 45, 9], k=1_000 - len(name))
        tags.add('a name with 1,000 characters')
    return name


def make_names(r):
    table = r.choice([*TABLES])
    return {'question': 'names', 'table': table, 'names': [make_name(r, table, set()) for _ in range(r.choice([1, 1, 2, 3, 5]))]}


# ================================================================ section 17
# A maker gives the arguments and for each watershed its numbers, by the names of its cells. A list
# has one number for each year.

def some(r, *those):
    return r.choice(those)


def share_of(r, whole, share):
    """The part of `whole` with this share, or one beside it."""
    return max(0, floor(Fraction(whole) * share) + r.choice([-1, 0, 0, 1]))


def make_307(r, W):
    turn, Y = r.choice(own.TURN), years_of(r)
    lines = [{'change': series(r, Y)} for _ in range(W)]
    for line in lines:
        values = line['change']
        if turn == 'level' and r.random() < 0.6:
            line['change'] = [b - a for a, b in zip([0, *values], values)]
            if r.random() < 0.5:          # totals that move to 0
                line['change'][0] -= values[-1]
        if Y > 1 and turn == 'change' and r.random() < 0.15:     # each year better, and a loss in all
            line['change'] = [i - Y for i in range(Y)]
    first = lines[0]['change']
    crit = at_the_border(r, lines, 'change', turn == 'level') if Y == 5 and r.random() < 0.25 else crit_for(r, sums(first) if turn == 'level' else first)
    return {'turn': turn, 'crit': crit, 'zero': some(r, 'plus', 'own'), 'flat': some(r, 'falling', 'own')}, lines


def make_305(r, W):
    many = r.random() < 0.04
    Y = 5 if many else years_of(r)
    least = r.choice([5, 5, 0, 500_000_000, 10**14, r.randint(0, 10**14)])
    lines = [{'area': within(near(r, least), AREA), 'area of the year': areas_of(r, Y)} for _ in range(MANY_BODIES if many else W + r.choice([0, 0, 1, 3]))]
    if many:                              # an odd number of falling ones
        for i, line in enumerate(lines):
            line['area of the year'] = [5, 4, 3, 2, 1] if i % 9 == 0 else [1, 1, 2, 1, 1]
        return {'least': least, 'crit': USUAL}, lines
    return {'least': least, 'crit': at_the_border(r, lines, 'area of the year') if Y == 5 and r.random() < 0.35 else crit_for(r, lines[0]['area of the year'])}, lines


def weights(r, W):
    """Areas. Their sum is sometimes 0, and sometimes 2,000,000, so that a share can end in a half."""
    form = r.choice(['small', 'small', 'halves', 'halves', 'halves', 'none', 'any'])
    if form == 'none':
        return [0] * W
    if form == 'halves':
        those = [2 * r.randint(0, 900_000 // W) + 1 for _ in range(W - 1)]
        return those + [2 * MILLION - sum(those)]
    return [r.randint(0, 9) if form == 'small' else r.randint(0, 10**14) for _ in range(W)]


def make_311(r, W):
    turn, Y = r.choice(own.TURN), years_of(r)
    lines = [{'area': area, 'change': series(r, Y)} for area in weights(r, W)]
    for line in lines:
        if r.random() < 0.4:
            line['change'] = [Y - i for i in range(Y)] if turn == 'change' else [-1] * Y
    first = lines[0]['change']
    crit = at_the_border(r, lines, 'change', turn == 'level') if Y == 5 and r.random() < 0.6 else crit_for(r, sums(first) if turn == 'level' else first, 0.5)
    unknown = r.choice(own.UNKNOWN)
    if Y == 5 and W > 1 and turn == 'change' and r.random() < 0.4:
        one_stressed(r, lines, 'change')
        crit = USUAL
    return {'turn': turn, 'crit': crit, 'unknown': unknown, 'unrated': some(r, 'stressed', 'blank')}, lines


def make_316(r, W):
    d = r.choice([100, 100, 1, 3, 7, 1_000, r.randint(1, 1_000)])
    c = 30 if d == 100 else r.choice([0, d, r.randint(0, d), r.randint(0, d), r.randint(0, d)])
    Y, lines = years_of(r), []
    for area in weights(r, W):
        whole = areas_of(r, Y) if r.random() < 0.4 else [Y - i for i in range(Y)]
        scale = d * r.choice([1, 1_000, 10**6])
        whole = [v * scale for v in whole]
        rabi = [v * c // d for v in whole]             # the mean is c / d, but for a change of one year
        if r.random() < 0.6:
            i = r.randrange(Y)
            rabi[i] = max(0, rabi[i] + r.choice([-1, 1, -scale, scale]))
        if r.random() < 0.15:             # one year with a ratio that ends in a half
            whole = [2 * MILLION] + [0] * (Y - 1)
            rabi = [2 * r.randint(0, MILLION) + 1] + [0] * (Y - 1)
        if r.random() < 0.1:
            whole, rabi = [0] * Y, [r.randint(0, 1) for _ in range(Y)]
        lines.append({'area': area, 'rabi': rabi, 'whole': whole})
    crit = at_the_border(r, lines, 'whole') if Y == 5 and r.random() < 0.45 else crit_for(r, lines[0]['whole'], 0.4)
    if Y == 5 and W > 1 and c and r.random() < 0.3:
        one_stressed(r, lines, 'whole')
        lines[0]['rabi'] = [0] * 5
        crit = USUAL
    return {'crit': crit, 'unknown': r.choice(own.UNKNOWN), 'c': c, 'd': d}, lines


def two_weeks(r, weeks):
    """Weeks of moderate and severe drought at the limit, or beside it."""
    together = within(near(r, weeks) if r.random() < 0.8 else r.randint(0, 200), (0, 200))
    moderate = r.randint(max(0, together - 100), min(100, together))
    return moderate, together - moderate


def make_308(r, W):
    weeks, Y = r.choice([5, 5, 5, 0, 100, r.randint(0, 100)]), years_of(r, False)
    lines = []
    for _ in range(W):
        line = {name: [] for name in ENTRIES['e308'][2]}
        form = r.choice(['any', 'halves', 'small', 'dry', 'large'])
        for y in range(Y):
            moderate, severe = two_weeks(r, weeks)
            rain = {'any': r.randint(0, 2_000), 'halves': r.choice([2 * MILLION, 2 * MILLION, 0]), 'small': r.randint(-1, 2), 'dry': r.choice([0, 0, -3]), 'large': r.randint(-10**14, 10**14)}[form]
            runoff = r.choice([-1, 1]) * (2 * r.randint(0, 999_999) + 1) if form == 'halves' else r.randint(-1, 2) if form == 'small' else r.randint(0, 1_000)
            seasons = [r.choice([-1, 1]) * 10**14] * 3 if form == 'large' else [r.randint(-1, 1) if form in ('small', 'halves') else r.randint(-20, 20) for _ in range(3)]
            for name, value in zip(line, (moderate, severe, rain, runoff, *seasons)):
                line[name].append(value)
        lines.append(line)
    return {'weeks': weeks, 'edge': r.choice(own.EDGE), 'ratio': some(r, 'sums', 'years')}, lines


def weeks_for(r, weeks, edge, is_drought):
    """Weeks of a year in this group, most of them beside the limit. For some limits a group has none."""
    first = weeks + (edge == 'above')     # the fewest weeks of a drought year
    together = within(first + r.choice([0, 0, 1, 7]) if is_drought else first - r.choice([1, 1, 2, 5]), (0, 200))
    moderate = r.randint(max(0, together - 100), min(100, together))
    return moderate, together - moderate


FALLS = Fraction(1, 2), Fraction(1, 2), Fraction(2, 5), Fraction(1, 5), 0, 0, Fraction(-1, 5), Fraction(-1, 2)


def falling_water(r, Y, form):
    """For each year whether it is to be a drought year, the surface in kharif and that in rabi."""
    dry = [r.random() < 0.5 for _ in range(Y)]
    if form == 'small':
        none, same = r.choice([(True, None), (True, None), (False, None), (False, None), (None, True), (None, False), (None, None)])       # a group without water in kharif, or with a fall of 0
        kharif = [0 if is_dry == none else r.choice([0, 1, 2, 3]) for is_dry in dry]
        return dry, kharif, [a if is_dry == same else r.choice([0, 1, 2, 3]) for is_dry, a in zip(dry, kharif)]
    if form == 'halves':                  # of a share with one year in the group, of an area with two
        return [y == 0 for y in range(Y)] if r.random() < 0.7 else dry, [2 * MILLION] * Y, [2 * r.randint(0, 1_999_999) + 1 for _ in dry]
    first = r.randint(1, Y - 1) if Y > 1 and r.random() < 0.9 else r.randint(0, Y)
    dry = [y < first for y in range(Y)]
    kharif = [1_000 + 100 * y for y in range(Y)]          # it rises, so the drought years have less water
    if form == 'down':
        kharif, dry = kharif[::-1], dry if r.random() < 0.5 else dry[::-1]
    elif form == 'level':
        kharif = [r.choice([1_000, 2_000]) for _ in dry]
    if r.random() < 0.35:                 # each year loses the same area
        return dry, kharif, [a - 500 for a in kharif]
    in_drought, in_others = r.choice(FALLS), r.choice(FALLS)
    less = (form == 'down') != dry[0]     # the drought years have less water in kharif
    if r.random() < 0.9:                  # the same share, or a share and an area that give two words
        in_others = r.choice([v for v in FALLS if v > 0])
        in_drought = in_others + r.choice([0, 0, 0, 0, 1, 1, 1]) * Fraction(1 if less else -1, 20)
    return dry, kharif, [int(a * (1 - (in_drought if is_dry else in_others))) for is_dry, a in zip(dry, kharif)]


def words_for(dry, line):
    """The values of `on` to draw from: more often one under which the two groups are equal, or the
    trend when the shares and the areas give two words."""
    groups = [[(a, b) for is_dry, a, b in zip(dry, line['kharif'], line['rabi']) if is_dry == want] for want in (True, False)]
    if any(sum(a for a, _ in group) == 0 for group in groups):
        return ['percent', 'amount', 'trend']
    lost, all_of_it = [sum(a - b for a, b in group) for group in groups], [sum(a for a, _ in group) for group in groups]
    share = own.sign(lost[0] * all_of_it[1] - lost[1] * all_of_it[0])
    area = own.sign(lost[0] * len(groups[1]) - lost[1] * len(groups[0]))
    if share == area:
        return ['percent', 'amount', 'trend']
    return ['percent', 'percent', 'percent', 'trend', 'trend', 'trend', 'amount'] if share == 0 else ['amount', 'amount', 'trend', 'trend', 'percent'] if area == 0 else ['trend', 'trend', 'trend', 'percent', 'amount']


def make_306(r, W):
    Y, lines, planned = r.choice([1, 1, 2, 3, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7]), [], []
    weeks, edge = r.choice([5, 5, 5, 5, 0, 100, r.randint(1, 100)]), r.choice(own.EDGE)
    none = r.choice([0, 0, 1, 1, Y])      # years without water at the end
    for _ in range(W):
        form = r.choice(['any', 'halves', 'halves', 'small', 'small', 'small', 'up', 'up', 'up', 'up', 'down', 'down', 'down', 'down'])
        dry, kharif, rabi = falling_water(r, Y, 'level' if form == 'any' else form)
        line = {'area': {'halves': 2 * MILLION, 'small': r.choice([0, 0, 1, 3])}.get(form, r.randint(1, 10**6)), 'kharif': kharif, 'rabi': rabi}
        whole = [r.choice([2 * MILLION, 2 * r.randint(0, 999_999) + 1]) if form == 'halves' else max(1, a, b) + r.choice([0, 0, r.randint(0, 100)]) for a, b in zip(kharif, rabi)]
        line['zaid'] = [2 * r.randint(0, v // 2 - 1 if v > 1 else 0) + 1 if form == 'halves' else r.randint(0, v) for v in whole]
        line['whole'] = [0 if y >= Y - none or r.random() < 0.1 else v for y, v in enumerate(whole)]
        two = [weeks_for(r, weeks, edge, is_dry) for is_dry in dry]
        line['moderate'], line['severe'] = [m for m, _ in two], [s for _, s in two]
        lines.append(line)
        planned.append(dry)
    w = r.randint(1, W)
    crit = at_the_border(r, lines, 'kharif') if Y == 5 and r.random() < 0.6 else crit_for(r, lines[w - 1]['kharif'], 0.9)
    return {'w': w, 'filled': some(r, 'nonzero', 'known'), 'weeks': weeks, 'edge': edge, 'on': r.choice(words_for(planned[w - 1], lines[w - 1])), 'crit': crit}, lines


def make_304(r, W):
    Y = years_of(r, False)
    low, high = r.choice([(300_000, 600_000)] * 3 + [(0, MILLION), (600_000, 300_000), (500_000, 500_000), (MILLION, 0), (r.randint(0, MILLION), r.randint(0, MILLION))])
    d = r.choice([100, 100, 1, 2, 3, 1_000])
    c = 80 if d == 100 else r.randint(0, d)
    if r.random() < 0.4:                  # a quorum that a class can just reach
        d = W
        c = r.randint(0, W)
    lines = []
    sizes = r.choice([[100, 300], [0, 10], [2 * MILLION], [200_003, 10**6 + 1], [10**14, 1]])
    for _ in range(W):
        land = r.choice(sizes)
        two = share_of(r, land, Fraction(r.choice([low, high]), MILLION)) if r.random() < 0.8 else r.randint(0, land)
        two = [within(two, AREA)] * Y
        rest = max(0, land - two[0])
        lines.append({'land': land, 'one crop': [], 'two crops': two, 'three crops': []})
        for _ in range(Y):
            one_crop = r.choice([r.randint(0, rest), r.randint(0, rest), rest, within(rest + r.randint(0, 40), AREA)])
            lines[-1]['one crop'].append(one_crop)
            lines[-1]['three crops'].append(r.choice([0, r.randint(0, max(0, rest - one_crop))]))
    return {'low': low, 'high': high, 'c': c, 'd': d}, lines


def make_300(r, W):
    limits = {'trees': 150_000, 'shrubs': 100_000, 'farms': 150_000} if r.random() < 0.5 else {name: r.choice([0, MILLION, r.randint(0, MILLION)]) for name in ('trees', 'shrubs', 'farms')}
    single, lines = r.choice(['kharif', 'both']), []
    for _ in range(W):
        line = {name: within(near(r, limits[name]), (0, MILLION)) for name in ('trees', 'shrubs')}
        names = own.FARMLAND[r.choice(['kharif', 'both'])]        # those that come near the limit together
        together = max(0, near(r, limits['farms'])) if r.random() < 0.8 else r.randint(0, len(names) * MILLION)
        crops = dict.fromkeys(own.FARMLAND['both'], 0)
        while sum(crops.values()) < together:
            name, left = r.choice(names), together - sum(crops.values())
            crops[name] = min(MILLION, crops[name] + r.choice([left, r.randint(0, left)]))
        if len(names) == 3:
            crops['one crop outside kharif'] = r.choice([0, 1, r.randint(0, MILLION)])
        lines.append({**line, **crops, 'class': r.randint(0, 3)})
    return {**limits, 'single': single}, lines


def make_312(r, W):
    weeks, Y = r.choice([5, 5, 5, 0, 100, r.randint(0, 100)]), years_of(r, False)
    lines = []
    for _ in range(W):
        years = [two_weeks(r, weeks) for _ in range(Y)]
        lines.append({'mild': [r.randint(0, 9) for _ in years], 'moderate': [m for m, _ in years], 'severe': [s for _, s in years]})
    return {'weeks': weeks, 'edge': r.choice(own.EDGE)}, lines


def make_313(r, W):
    W += r.choice([0, 1, 3])
    size = r.choice([9, MILLION])
    lines = [{'code': r.choice([1, 2, 3, r.randint(0, 100)]), 'area': area, **{share: r.choice([0, r.randint(0, size), r.randint(0, size)]) for share in SHARES}} for area in weights(r, W)]
    return {'weigh': some(r, 'alike', 'area')}, lines


def divergence(first, second):
    """D in floating point, to find a limit beside it."""
    p, q = [v / sum(first) for v in first], [v / sum(second) for v in second]
    return sum(a * log(2 * a / (a + b)) for pair in zip(p, q) for a, b in (pair, pair[::-1]) if a) / 2


def make_298(r, W):
    size = r.choice([4, 100, MILLION, MILLION])
    lines = [{'area': area, **{share: r.choice([0, r.randint(0, size), r.randint(0, size)]) for share in SHARES}} for area in weights(r, W)]
    form, w = r.random(), r.randint(1, W)
    if form < 0.07:                        # everywhere the same
        lines = [{**line, **{share: lines[0][share] for share in SHARES}} for line in lines]
    elif form < 0.14:
        lines[w - 1].update(dict.fromkeys(SHARES, 0))
    elif form < 0.21:
        lines = [{**line, **dict.fromkeys(SHARES, 0)} for line in lines]
    on, limit = some(r, 'distance', 'divergence'), r.choice([100, 0, 1, 1_000, r.randint(0, 1_000)])
    area = sum(line['area'] for line in lines)
    if r.random() < 0.95 and area:
        mine = [lines[w - 1][share] for share in SHARES]
        means = [floor(Fraction(sum(line[share] * line['area'] for line in lines), area) + Fraction(1, 2)) for share in SHARES]
        if any(mine) and any(means):
            D = max(0, divergence(mine, means))
            limit = within(floor(1_000 * (sqrt(D) if on == 'distance' else D)) + r.randint(0, 1), (0, 1_000))
    return {'w': w, 'on': on, 'limit': limit}, lines


def make_297(r, W):
    Y = years_of(r, False)
    limits = r.choice([[740, 960, 1_200, 1_620], [74_000, 96_000, 120_000, 162_000], [5, 5, 0, 10], [r.randint(1, 30) for _ in range(4)], [r.randint(0, 10**14) for _ in range(4)]])[:]
    if r.random() < 0.3:
        r.shuffle(limits)
    if r.random() < 0.2:                  # two that are equal
        limits[r.randrange(4)] = r.choice(limits)
    if r.random() < 0.35:
        limits[r.randrange(4)] = r.choice(AREA)
    lines = []
    for _ in range(W):
        total = Y * r.choice(limits) + r.choice([-1, -1, 0, 0, 1, 1, -Y // 2, -(Y // 2)])      # beside a limit
        if r.random() < 0.15:
            total = r.randint(-9 * Y, 9 * Y)
        rain = [total // Y + (y < total % Y) for y in range(Y)]
        for _ in range(Y // 2):           # the same total from years that differ
            i, j = r.sample(range(Y), 2)
            more = min(r.randint(0, 500), AMOUNT[1] - rain[i], rain[j] - AMOUNT[0])
            rain[i], rain[j] = rain[i] + more, rain[j] - more
        r.shuffle(rain)
        lines.append({'rain': [within(v, AMOUNT) for v in rain]})
    return dict(zip(own.LIMITS, limits)), lines


MAKERS = {name.replace('make_', 'e'): function for name, function in list(globals().items()) if name.startswith('make_3') or name in ('make_298', 'make_297')}


def layout(kind, Y):
    """The names of the cells of a watershed in their order."""
    _, once, yearly = ENTRIES[kind]
    return [*once, *list(yearly) * Y]


def aimed_holes(r, q, lines):
    """A few places (watershed, name, year) of missing cells, or none. All other cells are known."""
    if q['question'] == 'e300':
        i = r.randrange(len(lines))
        return r.choice([[(i, 'class', 0)], [(i, 'one crop outside kharif', 0)], []])
    w, Y = q['w'] - 1, q['Y']
    form = r.choice(['none', 'none', 'none', 'none', 'w', 'w', 'w', 'w', 'w', 'w', 'others'])
    area = [(r.randrange(len(lines)), 'area', 0)] if r.random() < 0.3 else []
    if form == 'others':
        return area + [(i, r.choice(['moderate', 'severe']), r.randrange(Y)) for i in range(len(lines)) if i != w]
    return area + [(w, r.choice(['kharif', 'kharif', 'rabi', 'rabi', 'rabi', 'whole', 'moderate', 'severe']), r.randrange(Y)) for _ in range(r.choice([1, 2, 2]) if form == 'w' else 0)]


def make_entry(kind, r):
    arguments, lines = MAKERS[kind](r, r.choice([1, 1, 2, 2, 3, 4]))
    _, once, yearly = ENTRIES[kind]
    Y = len(lines[0][next(iter(yearly))]) if yearly else 0
    if 'gaps' in ENTRIES[kind][0]:
        arguments['gaps'] = r.choice(GAPS)
    q = {'question': kind, 'Y': Y, **arguments}
    p = holes(r) if len(lines) < MANY_BODIES else 0
    aimed = aimed_holes(r, q, lines) if kind in ('e300', 'e306') and r.random() < (0.5 if kind == 'e300' else 0.75) else None
    if aimed is not None:
        p = 0
    every = aimed is None and r.random() < (0.07 if kind not in ('e300', 'e306') else 0.2)             # every cell is missing
    same = r.choice([None, r.choice(REASONS)])
    q['cells'] = [[(missing(r) if same is None or not every else [M, same]) if every or r.random() < p else [v, 0]
                   for v in [*(line[name] for name in once), *(line[name][y] for y in range(Y) for name in yearly)]] for line in lines]
    for i, name, y in aimed or []:
        q['cells'][i][[j for j, other in enumerate(layout(kind, Y)) if other == name][y]] = missing(r)
    if kind == 'e306' and r.random() < 0.06:
        for line in q['cells']:
            line[4::6] = [[M, 1]] * Y       # no layer for the whole surface
    if kind == 'e311':
        q['names'] = [[make_name(r, table, set()) if r.random() < 0.5 else spelled(r, r.choice([*TABLES[table]])) for table in TABLES] for _ in lines]
    return q


def at_an_end(r, q, number):
    """Puts the least or largest value into a cell: the names of the cells take turns."""
    kind = q['question']
    if kind == 'names':
        return
    if kind == 'rows':
        those = [(entry, i, AMOUNT if i == 0 else AREA) for row in q['rows'] for entry in row for i in range(q['c'])]
        if those:
            entry, i, limits = r.choice(those)
            entry[i] = [r.choice([*limits, OLD if i == 0 else 0]), 0]
        return
    limits = {**ENTRIES[kind][1], **ENTRIES[kind][2]}
    name = [*limits][number % len(limits)]
    places = [i for i, other in enumerate(layout(kind, q['Y'])) if other == name]
    line = r.choice(q['cells'])
    ends = [*limits[name], OLD] if limits[name] == AMOUNT else limits[name]
    line[r.choice(places)] = [ends[number // len(limits) % len(ends)], 0]


# ================================================================ what a question reaches

def words_of(kind):
    """The arguments that are words."""
    if kind == 'rows':
        return {'c': (1, 2), 'how': HOW, 'gaps': GAPS}
    if kind == 'names':
        return {'table': [*TABLES]}
    return {name: allowed for name, allowed in ENTRIES[kind][0].items() if allowed and isinstance(allowed[0], str)}


def numbers_of(kind):
    """The arguments that are numbers, with their range for this question."""
    if kind == 'rows':
        return {'scale': (1, MILLION), 'crit': (0, 10**9)}
    return {} if kind == 'names' else {name: None for name in ENTRIES[kind][0] if name not in words_of(kind)}


def limits_of(kind, name, q):
    return numbers_of(kind)[name] or own.range_of(kind, name, q)


def where(i, n):
    return [words for words, holds in (('first', i == 0), ('middle', 0 < i < n - 1), ('last', i == n - 1)) if holds]


def look(q, got):
    """The names of what an accepted question reaches."""
    kind = q['question']
    tags = set(own.seen)
    tags.update(f'`{name}` = `{q[name]}`' for name in words_of(kind))
    for name in numbers_of(kind):
        low, high = limits_of(kind, name, q)
        tags.update(f'`{name}` is its {words} value' for words, end in (('least', low), ('largest', high)) if q[name] == end)
    gaps = f', {q["gaps"]}' if 'gaps' in q else ''
    if kind == 'names':
        tags.update({'one name'} if len(q['names']) == 1 else ())
        tags.update(f'code {code}, {q["table"]}' if not reason else f'code missing, reason {reason}' for code, reason, *_ in got)
        return tags
    if kind == 'rows':
        how = q['how']
        tags.add(f'`{how}` with `c` = {q["c"]}')
        tags.update({'one row'} if len(q['rows']) == 1 else ())
        for row, (value, reason, *_, k) in zip(q['rows'], got):
            for i, entry in enumerate(row):
                for name, (_, why) in zip('xy', entry):
                    tags.update(f'missing: {name}, reason {why}, {place} entry{gaps}' for place in where(i, len(row)) if why)
            tags.update({f'no entry, `{how}`'} if not row else {f'`{how}`, no entry is used'} if not k else {f'`{how}`, some entries are used{gaps}'} if k < len(row) else {f'`{how}`, all entries are used'})
            tags.update({f'`{how}`, y are all 0'} if how in ('mean', 'ratio', 'ratios') and q['c'] == 2 and k and reason == 5 else ())
            tags.update({f'the longest row of `{how}`'} if len(row) == {'ratios': 100, 'frequent': 1_000, 'trend': 1_000, 'level': 1_000}.get(how) else ())
            tags.update({f'x is {OLD:,}'} if [OLD, 0] in [entry[0] for entry in row] else ())
            tags.update({'k = 4 and no answer'} if how in ('trend', 'level') and k == 4 and reason == 5 else ())
        return tags
    W, names = len(q['cells']), layout(kind, q['Y'])
    limits = {**ENTRIES[kind][1], **ENTRIES[kind][2]}
    for i, line in enumerate(q['cells'], 1):
        whose = ('' if 'w' not in q else ' of `w`' if i == q['w'] else ' of another watershed')
        for name, (value, reason) in zip(names, line):
            if reason:
                tags.add(f'missing: {name}, reason {reason}{gaps}')
                tags.update({f'missing: {name}{whose}'} if whose else ())
            else:
                tags.update(f'{name}: its {words} value' for words, end in zip(('least', 'largest'), limits[name]) if value == end)
                tags.update({f'{name}: {OLD:,}'} if value == OLD else ())
    reasons = [reason for line in q['cells'] for _, reason in line]
    tags.update(words for words, holds in (('no cell is missing', not any(reasons)), ('every cell is missing', all(reasons)), ('one watershed', W == 1), ('one year', q['Y'] == 1),
                                           ('one watershed and one year', W == q['Y'] == 1), ('no year', q['Y'] == 0)) if holds)
    if kind == 'e306':
        mine = q['cells'][q['w'] - 1]
        others = [line for line in q['cells'] if line is not mine]
        weeks = [i for i, name in enumerate(names) if name in ('moderate', 'severe')]
        if q['gaps'] == 'strict' and not any(mine[i][1] for i in weeks) and any(line[i][1] for line in others for i in weeks):
            tags.add('weeks of another watershed are missing, those of `w` are not, strict')
        tags.update({f'another watershed has other falls, {q["on"]}'} if any(own.answer({**q, 'w': i}, check=False)['final'][5:] != got['final'][5:] for i in range(1, W + 1)) else ())
        for name in ('weeks', 'edge'):    # the groups are others with one week more, or the other edge
            other = {**q, 'weeks': q['weeks'] + 1} if name == 'weeks' else {**q, 'edge': next(word for word in own.EDGE if word != q['edge'])}
            if other['weeks'] <= 100 and own.answer(other, check=False)['final'][5:] != got['final'][5:]:
                tags.add(f'the other `edge` gives other falls, {q["edge"]}' if name == 'edge' else '`weeks` one higher gives other falls')
    if kind == 'e311':
        for two in q['names']:
            for table, name in zip(TABLES, two):
                code, reason = own.code_of(table, name)
                tags.add(f'{table}: code {code}' if not reason else f'{table}: no code, reason {reason}')
    if kind == 'e298' and got['final'][0][1] == 0 and q['limit']:
        # one more or one less in the limit changes the answer
        for other in (-1, 1):
            if 0 <= q['limit'] + other <= 1_000 and own.answer({**q, 'limit': q['limit'] + other}, check=False)['final'] != got['final']:
                tags.add(f'`limit` {"one higher" if other > 0 else "one lower"} gives another answer, {q["on"]}')
    return tags


# ================================================================ faults

CELL_FAULTS = {'`M` with reason 0': [M, 0], 'a known value with a reason': None, '`M` with reason 6': [M, 6], '`M` with reason -1': [M, -1], 'a known value with reason 6': [1, 6]}
NAME_FAULTS = {'the character -1': [97, -1], 'the character 1,114,112': [1_114_112], 'an absent name with reason 0': 0, 'an absent name with reason 6': 6}


def argument_faults(kind):
    found = [f'`{name}` is not one of its words' for name in words_of(kind)]
    found += [f'`{name}` is one {beyond}' for name in numbers_of(kind) for beyond in ('below', 'above')]
    if kind == 'rows':
        found += ['`c` = 2 with a `how` for 1', 'a y of -1', 'a y of -1 beside a missing x', 'a y of -1 with a reason']
    return found


def size_faults(kind):
    if kind == 'rows':
        return ['no row', *[f'one entry too many for `{how}`' for how in ('ratios', *ONLY_ONE)]]
    if kind == 'names':
        return ['no name', 'a name with 1,001 characters']
    yearly = ENTRIES[kind][2]
    found = ['no watershed', *(['no year', '101 years'] if yearly else ['a year'])]
    return found + (['an aquifer with 1,001 characters', 'a class with 1,001 characters'] if kind == 'e311' else [])


def range_faults(kind):
    if kind == 'names':
        return [*NAME_FAULTS]
    columns = ['x'] if kind == 'rows' else [*ENTRIES[kind][1], *ENTRIES[kind][2]]
    found = [f'{name} is one {beyond}' for name in columns for beyond in ('below', 'above')] + (['y is one above'] if kind == 'rows' else [])
    return found + [*CELL_FAULTS] + ([*NAME_FAULTS] if kind == 'e311' else [])


def spoil_argument(r, q, fault):
    kind = q['question']
    if fault == '`c` = 2 with a `how` for 1':
        q['how'], q['c'] = r.choice(ONLY_ONE), 2
        q['rows'] = [[[entry[0], [1, 0]] for entry in row] for row in q['rows']]
        return True
    if fault.startswith('a y of -1'):
        entries = [entry for row in q['rows'] for entry in row]
        if q['c'] != 2 or not entries:
            return False
        entry = r.choice(entries)
        entry[1] = [-1, r.choice(REASONS) if 'reason' in fault else 0]
        if 'missing' in fault:
            entry[0] = missing(r)
        return True
    name = fault.split('`')[1]
    if 'words' in fault:
        words = words_of(kind)[name]
        q[name] = r.choice([0, 3]) if name == 'c' else r.choice(['', 'other', words[0].upper(), words[1] + ' '])
        return True
    low, high = limits_of(kind, name, q)
    q[name] = low - 1 if 'below' in fault else high + 1
    return True


def spoil_size(r, q, fault):
    kind = q['question']
    if fault == 'no row':
        q['rows'] = []
    elif fault == 'no name':
        q['names'] = []
    elif 'one entry too many' in fault:
        how = fault.split('`')[1]
        if q['how'] != how:
            return False
        q['rows'][0] = (q['rows'][0] or [[[1, 0]] * q['c']]) * 1_001
        q['rows'][0] = copy.deepcopy(q['rows'][0][:101 if how == 'ratios' else 1_001])
    elif 'characters' in fault:
        long = r.choices([97, 32, 45], k=1_001)
        if kind == 'names':
            q['names'][r.randrange(len(q['names']))] = long
        else:
            r.choice(q['names'])['class' in fault] = long
    elif fault == 'no watershed':
        q['cells'] = []
        if kind == 'e311':
            q['names'] = []
    elif fault == 'a year':
        q['Y'] = r.choice([1, 2, 101])
    else:
        once, yearly = (len(ENTRIES[kind][i]) for i in (1, 2))
        q['Y'] = Y = 0 if fault == 'no year' else 101
        q['cells'] = [copy.deepcopy((line[:once] + line[once:] * 101)[:once + Y * yearly]) for line in q['cells']]
    return True


def cells_of(q):
    """Every cell as (list, place, name, range)."""
    if q['question'] == 'rows':
        return [(entry, i, 'xy'[i], AMOUNT) for row in q['rows'] for entry in row for i in range(len(entry))]
    limits = {**ENTRIES[q['question']][1], **ENTRIES[q['question']][2]}
    return [(line, i, name, limits[name]) for line in q['cells'] for i, name in enumerate(layout(q['question'], q['Y']))]


def spoil_range(r, q, fault, without_effect=False):
    kind = q['question']
    if fault in NAME_FAULTS:
        if not q['names']:
            return False
        fault = copy.deepcopy(NAME_FAULTS[fault])
        if kind == 'names':
            q['names'][r.randrange(len(q['names']))] = fault
        else:
            r.choice(q['names'])[r.randrange(2)] = fault
        return True
    those = cells_of(q)
    if ' is one ' in fault:
        those = [place for place in those if place[2] == fault.split(' is one ')[0]]
    if without_effect:
        r.shuffle(those)
        those = [place for place in those[:8] if has_no_effect(q, place)]
    if not those:
        return False
    line, i, _, (low, high) = r.choice(those)
    line[i] = [low - 1, 0] if 'one below' in fault else [high + 1, 0] if 'one above' in fault else copy.copy(CELL_FAULTS[fault]) or [r.randint(max(low, 0), high), r.choice(REASONS)]
    return True


def has_no_effect(q, place):
    """Whether the answer is the same with another cell in this place, known or missing."""
    line, i, name, (low, high) = place
    before, answers = line[i], []
    for other in ([M, 1], [M, 3], [0, 0], [high, 0], [max(low, 0) + 1, 0]):
        line[i] = other
        answers.append(own.answer(q, check=False))
        if answers[-1] != answers[0]:
            break
    line[i] = before
    return all(other == answers[0] for other in answers)


PLANS = [('Argument',), ('Range',), ('Argument', 'Size'), ('Size',), ('Argument', 'Range'), ('Range',), ('Size', 'Range'), ('Argument', 'Size', 'Range'), ('Size',), ('Range',)]
SPOIL = {'Argument': spoil_argument, 'Size': spoil_size, 'Range': spoil_range}
FAULTS = {'Argument': argument_faults, 'Size': size_faults, 'Range': range_faults}


def turn_of(reason, number):
    """How many refused questions before this one have a fault of this reason."""
    has = [reason in plan for plan in PLANS]
    return number // len(PLANS) * sum(has) + sum(has[:number % len(PLANS)])


def refused_question(kind, r, number):
    plan = PLANS[number % len(PLANS)]
    for attempt in range(1_000):
        tags, turn = set(), number // len(PLANS)
        q = MADE[kind](r)
        if kind == 'e305' and len(q['cells']) == MANY_BODIES:
            continue
        faults = {}
        for reason in plan:
            those = FAULTS[reason](kind)
            faults[reason] = those[turn_of(reason, number) % len(those)]
        if 'Size' in plan and 'Range' in plan and faults['Size'] in ('no watershed', 'no year', 'no row', 'no name') and (faults['Size'] != 'no year' or not ENTRIES[kind][1]):
            faults['Size'] = r.choice([fault for fault in size_faults(kind) if fault not in ('no watershed', 'no year', 'no row', 'no name')] or size_faults(kind)[1:])
        no_w = faults.get('Size') == 'no watershed' and 'w' in q
        if no_w and plan == ('Size',):
            faults['Size'] = r.choice(size_faults(kind)[1:])
        elif no_w:
            faults['Argument'] = '`w` with no watershed'
        if kind == 'rows' and 'Argument' in plan and faults['Argument'].startswith('a y') and 'Size' in plan:
            faults['Size'] = 'one entry too many for `ratios`'
        if kind == 'rows' and 'Size' in plan and faults.get('Range', '').startswith('y'):
            faults['Size'] = 'one entry too many for `ratios`'
            if 'Argument' in plan and 'how' in faults['Argument']:
                faults['Argument'] = '`scale` is one below'
        if kind == 'rows' and len(plan) == 1:      # each `how` in turn, as far as the fault can have it
            those = HOW
            if plan == ('Size',):
                faults['Size'] = 'no row' if number % len(PLANS) == 3 else f'one entry too many for `{HOW[3 + turn % 4]}`'
                those = HOW[:3] if faults['Size'] == 'no row' else [HOW[3 + turn % 4]]
            elif faults[plan[0]].startswith(('y', 'a y')):
                those = HOW[:4]
            q = make_rows(r, those[turn % len(those)] if attempt == 0 else r.choice(those))
        elif kind == 'rows' and 'Argument' in plan and not faults['Argument'].startswith('a y'):
            how = r.choice([*HOW, *ONLY_ONE, *ONLY_ONE])
            if 'Size' in plan:
                faults['Size'] = 'no row' if how in HOW[:3] else f'one entry too many for `{how}`'
                if 'Range' in plan and how in HOW[:3]:
                    faults['Size'] = f'one entry too many for `{(how := r.choice(HOW[3:]))}`'
            q = make_rows(r, how)
        silent = kind not in ('e307', 'e297') and plan in (('Range',), ('Argument', 'Range')) and faults['Range'] not in NAME_FAULTS and number % 2 == 0 and attempt < 40
        done = True
        for reason in reversed(plan):     # an argument is spoiled last, so that the others know the question
            if faults[reason] == '`w` with no watershed':
                continue
            done = done and (spoil_range(r, q, faults[reason], True) if reason == 'Range' and silent else SPOIL[reason](r, q, faults[reason]))
        if not done or own.answer(q) != {'refused': plan[0]}:
            continue
        spoiled = faults.get('Argument', '')
        for reason in plan:
            tags.add(f'refused, {reason}: {faults[reason]}')
        for name in words_of(kind):
            if f'`{name}`' not in spoiled:
                tags.add(f'refused, {plan[0]}, with `{name}` = `{q[name]}`')
        tags.add('refused, ' + ' and '.join(plan) + (' alone' if len(plan) == 1 else ''))
        if silent:
            tags.add('refused, Range: a cell without effect')
        return q, tags
    raise RuntimeError(f'no {kind} with {plan} for {faults}')


# ================================================================ the questions

MADE = {'rows': make_rows, 'names': make_names, **{kind: (lambda r, kind=kind: make_entry(kind, r)) for kind in sorted(MAKERS)}}
KINDS = [*MADE]


def questions(kind, seed, count, answer=None):
    """Each question with the answer of the function `answer` and the names of its cases."""
    refused = accepted = 0
    for number in range(count):
        r = random.Random(f'{seed} {kind} {number}')
        if number % 5 in (1, 3):
            q, tags = refused_question(kind, r, refused)
            refused += 1
            got = {'refused': next(reason for reason in SPOIL if any(tag.startswith(f'refused, {reason}: ') for tag in tags))}
        else:
            q = MADE[kind](r)
            if accepted % 2 == 0:
                at_an_end(r, q, accepted // 2)
            accepted += 1
            tags = set()
            if kind == 'names':           # the same names once more, to know how they were made
                again = random.Random(f'{seed} {kind} {number} names')
                q['names'] = [make_name(again, q['table'], tags) for _ in q['names']]
            got = own.answer(q)
            if isinstance(got, dict) and 'refused' in got:
                raise RuntimeError(f'{kind} {number}: {q} is refused, {got}')
            tags |= look(q, got)
        yield q, got if answer is None else answer(q), tags


# ---------------------------------------------------------------- the names of the cases

TRENDS = ['trend: is -1', 'trend: is 0', 'trend: is 1', 'trend: S = 0', 'trend: S = 1 or -1', 'trend: four values', 'trend: five values',
          *[f'trend: {words}, {ties}' for ties in ('with ties', 'without ties') for words in ('equal at `crit`', '0, and not with `crit` one lower', 'not 0, but with `crit` one higher')]]
BOTH = 'half', 'half below 0'
WEEKS_AT = [f'weeks: {words} the limit, {edge}' for edge in own.EDGE for words in ('one below', 'at', 'one above')]
OF_ITS_OWN = {
    'rows': [*TRENDS, 'a half: figure', 'a half below 0: figure', 'ratios: some y are 0 and some are not', 'frequent: a tie', 'frequent: a tie, and the smallest is not the first', 'one row', 'k = 4 and no answer', f'x is {OLD:,}',
             *[f'`{how}` with `c` = {c}' for how in HOW for c in (1, 2) if c == 1 or how not in ONLY_ONE],
             *[f'missing: {name}, reason {reason}, {place} entry, {gaps}' for name in 'xy' for reason in REASONS for place in ('first', 'middle', 'last') for gaps in GAPS],
             *[words for how in HOW for words in (f'no entry, `{how}`', f'`{how}`, no entry is used', f'`{how}`, some entries are used, strict', f'`{how}`, some entries are used, skip', f'`{how}`, all entries are used')],
             *[f'`{how}`, y are all 0' for how in ('mean', 'ratio', 'ratios')], *[f'the longest row of `{how}`' for how in ('ratios', *ONLY_ONE)]],
    'names': [*[f'the name `{name}` in some spelling' for table in TABLES.values() for name in table], *[f'{words} in a name that is found' for words in SEPARATORS.values()], '`no data` in some spelling', 'an empty text',
              'only signs that become spaces', *[f'absent, reason {reason}' for reason in REASONS], 'a name that is not in this table', 'a name with one sign that looks alike or is too many', 'a part of a name, or more than a name',
              'the character 0', 'the character 1,114,111', 'a name with 1,000 characters', 'one name', *[f'code {code}, {table}' for table, those in TABLES.items() for code in sorted(set(those.values()))], *[f'code missing, reason {reason}' for reason in REASONS]],
    'e307': [*TRENDS, *[f'balance {b} and trend {t}' for b in (-1, 0, 1) for t in (-1, 0, 1, M)], 'a half: mean change', 'a half below 0: mean change'],
    'e305': [*TRENDS, 'a half: share', 'a trend is missing and another is known'],
    'e311': [*TRENDS, 'a half: share', 'the sum of the used areas is 0', *[f'class {s} and trend {t}' for s in (0, 1, 2, 3, 4, M) for t in (-1, 0, M)], *[f'aquifer {a} and class {s}' for a in (0, 1, M) for s in (0, 1, 2, 3, 4, M)],
             *[f'{table}: no code, reason {reason}' for table in TABLES for reason in REASONS]],
    'e316': [*TRENDS, 'a half: share', 'a half: mean of the ratios', 'the sum of the used areas is 0', 'the mean is c / d', 'the mean is just below c / d', 'the mean is just above c / d', 'the mean is below c / d, and rounded it is not',
             'no year with water, and none is missing', 'ratios: some y are 0 and some are not', 'state 0', 'state 1', f'state {M}'],
    'e308': [*WEEKS_AT, *[f'a {half}: mean change' for half in BOTH], 'a year in no group', 'no year in a group', 'sign -1', 'sign 0', 'sign 1', 'the mean change is rounded to 0 and is not 0', 'a change is beyond the range of an amount',
             'part: no rain in the used years', 'part: rain of 0 or below in a used year beside another', *[f'a {half}: {name}' for half in BOTH for name in ('mean rain', 'part, sums', 'part, years')]],
    'e306': ['a half: share of the area', 'a half: share of rabi', 'a half: share of zaid', 'a half: yearly share', 'no year', 'no year, as all have no layer', 'the latest year is not the last one', 'the figure of `w` in the latest year is missing',
             'the figure of `w` in the latest year is 0', 'the area of `w` is 0', 'the whole of a year is 0', *TRENDS, *WEEKS_AT, *[f'a {half}: fall as {what}' for half in BOTH for what in ('a share', 'an area')],
             *[f'{name} years: {what}' for name in ('drought', 'other') for what in ('there is none', 'some, and none is used, strict', 'some, and none is used, skip', 'the fall is 0', 'more water in rabi than in kharif',
               'no water in kharif, and a fall as an area', *[f'{season} is missing in some, {gaps}' for season in ('kharif', 'rabi') for gaps in GAPS])],
             *[f'`harder` is {word}, {on}' for on in ('percent', 'amount', 'trend') for word in (1, 0, -1, M)], *[f'`harder` by the trend {trend}' for trend in (1, 0, -1, M)],
             *[f'the shares and the areas give two words, {on}' for on in ('percent', 'amount', 'trend 1', 'trend 0', 'trend -1', f'trend {M}')], 'the weeks of a year are missing in part',
             'weeks of another watershed are missing, those of `w` are not, strict', *[f'another watershed has other falls, {on}' for on in ('percent', 'amount', 'trend')],
             *[f'the other `edge` gives other falls, {edge}' for edge in own.EDGE], '`weeks` one higher gives other falls'],
    'e304': ['a half: yearly share', 'a half: share of the rest', 'a year with some of the watersheds', 'more crops than land', 'exactly as many crops as land', 'the land of a year is 0', 'a class without an answer',
             *[f'the mean is {beside}`{name}`' for name in ('low', 'high') for beside in ('', 'just below ', 'just above ')], 'the rounded mean would give another class', 'exactly the quorum', 'two classes are enough',
             'a class is missing and another is known', *[f'the group is in class {number}' for number in (0, 1, 2, 3, M)]],
    'e300': [*[f'{name}: {words} the limit' for name in ('trees', 'shrubs', 'farms') for words in ('one below', 'at', 'one above')], 'the crops are above 100 percent', 'no year',
             *[f'class {code}, the farmland is {amount}' for code in (0, 1, 2, 3, M) for amount in ('below its limit', 'at its limit', 'above its limit', 'missing')], 'two crops are missing with two reasons',
             'the class and the farmland are missing with two reasons', *[f'one crop outside kharif is missing alone, {single}' for single in ('kharif', 'both')],
             'one crop outside kharif is missing and a later crop too, with two reasons', *[f'the other `single` gives other advice, {single}' for single in ('kharif', 'both')]],
    'e312': [*WEEKS_AT, 'only the mild weeks are missing'],
    'e313': ['a half: mean of a share', 'the sum of the used areas is 0', 'all codes are missing', 'frequent: a tie', 'frequent: a tie, and the smallest is not the first', 'no year'],
    'e298': ['a half: mean of a share', 'the sum of the used areas is 0', 'the shares of `w` are all 0', 'the means are all 0', *[f'differ is {yes}, {on}' for on in ('distance', 'divergence') for yes in (0, 1)],
             *[f'`limit` {beside} gives another answer, {on}' for on in ('distance', 'divergence') for beside in ('one higher', 'one lower')], *[f'two or more are the largest, {name}' for name in ('watershed', 'tehsil')], 'no year'],
    'e297': [*[f'{words} `{name}`' for name in own.LIMITS for words in ('the mean is just below', 'the mean is', 'the mean is just above', 'only rounding brings the mean to')], *[f'class {code}' for code in (0, 1, 2, 3, 4, M)],
             'the limits are out of order', 'two limits are equal', 'a limit is reached and one before it is not', 'two equal limits are reached', *[f'{words}, {gaps}' for words in ('some years are missing', 'no year is used') for gaps in GAPS],
             'the class is missing, and the years have two reasons', 'the mean is below 0', 'a half: mean rain', 'a half below 0: mean rain'],
}


def cases(kind):
    """The names of the cases that the words tell apart."""
    found = [f'`{name}` = `{word}`' for name, words in words_of(kind).items() for word in words]
    found += [f'`{name}` is its {end} value' for name in numbers_of(kind) for end in ('least', 'largest')]
    found += OF_ITS_OWN[kind]
    if kind in ENTRIES:
        arguments, once, yearly = ENTRIES[kind]
        limits = {**once, **yearly}
        found += ['no cell is missing', 'every cell is missing', 'one watershed', *(['one year', 'one watershed and one year'] if yearly else [])]
        found += [f'missing: {name}, reason {reason}{gaps}' for name in limits for reason in REASONS for gaps in ([f', {words}' for words in GAPS] if 'gaps' in arguments else [''])]
        found += [f'missing: {name}{whose}' for name in limits for whose in (' of `w`', ' of another watershed') if 'w' in arguments]
        found += [f'{name}: its {end} value' for name in limits for end in ('least', 'largest')] + [f'{name}: {OLD:,}' for name in limits if limits[name] == AMOUNT]
    found += [f'refused, {reason}: {fault}' for reason in FAULTS for fault in FAULTS[reason](kind) if not (fault == 'no watershed' and kind in ('e306', 'e298'))]
    found += ['refused, Argument: `w` with no watershed'] if kind in ('e306', 'e298') else []
    found += ['refused, ' + ' and '.join(plan) + (' alone' if len(plan) == 1 else '') for plan in dict.fromkeys(PLANS)]
    if kind not in ('names', 'e307', 'e297'):                # in 307 and 297 each cell counts in k
        found += ['refused, Range: a cell without effect']
    return found + [f'refused, {reason}, with `{name}` = `{word}`' for reason in FAULTS if (kind, reason) != ('names', 'Argument') for name, words in words_of(kind).items() for word in words]


def main():
    write = '--write' in sys.argv
    arguments = [a for a in sys.argv[1:] if a != '--write']
    seed = arguments[0] if arguments else '1'
    count = int(arguments[1]) if len(arguments) > 1 else 2_000
    few = []
    for kind in arguments[2:] or KINDS:
        reached = Counter()
        for q, got, tags in questions(kind, seed, count):
            if write:
                print(json.dumps({'kind': kind, 'question': q, 'answer': got, 'cases': sorted(tags)}, ensure_ascii=False))
            reached.update(tags)
        if write:
            continue
        print(f'\n{kind}, {count:,} questions')
        names = cases(kind)
        for name in names + sorted(set(reached) - set(names)):
            low = name in names and reached[name] * 2_000 < 20 * count
            print(f'{reached[name]:6}  {name}' + ('  TOO FEW' if low else '' if name in names else '  (not in the list)'))
            if low:
                few.append((kind, name))
    if few:
        sys.exit(f'{len(few)} cases occur too seldom')


if __name__ == '__main__':
    main()
