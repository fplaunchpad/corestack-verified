"""Rows of figures, names of classes, and the figures of an entry from its data: a plain program for
the sections 15, 16 and 17 of experiments/coverage/report_texts/rule_1.md.

    answer(question)                  the answer, or {'refused': reason}
    answer(question, check=False)     without the comparison of the two ways

README_1.md gives the form of the questions and answers. A cell is [value, reason] as in rule_1.py,
whose functions work out the steps of sections 3, 7, 8, 9, 10 and 11.

The final figures of each entry of section 17 are worked out twice: by the steps of the words
(`steps_...`), and from the data in one formula (`direct_...`). The two share only the marks and
`Different` is raised when they differ.

`seen` has names of what the last question reached, such as a half that was rounded. It is there for
made_up_1_entries.py and changes no answer.
"""
from bisect import bisect_left, bisect_right, insort
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from math import floor, prod

import rule_1 as one
from rule_1 import AMOUNT, AREA, BLANK, KNOWN, M, MILLION, NO_ANSWER, NO_LAYER, SHARE, WEEKS, Refused, first_missing, is_wrong, outside, sign

seen = set()


class Different(Exception):
    """The two ways to the final figures give two answers."""


def note(name, holds=True):
    if holds:
        seen.add(name)


def rounded(a, b, what):
    """R(a, b). `what` is the name of the figure, for `seen`."""
    x = Fraction(a) / b
    if x.denominator == 2:
        note(f'a half: {what}')
        note(f'a half below 0: {what}', x < 0)
    return one.nearest(x)


# ---------------------------------------------------------------- section 15

CRIT = (0, 10**9)
GAPS = ('strict', 'skip')
HOW = ('total', 'mean', 'ratio', 'ratios', 'frequent', 'trend', 'level')
ONLY_ONE = ('frequent', 'trend', 'level')


def mann_kendall(values, crit):
    """-1, 0 or 1 for the values in their order, and None when there are fewer than five."""
    k = len(values)
    note('trend: four values', k == 4)
    note('trend: five values', k == 5)
    if k < 5:
        return None
    S, before = 0, []                     # the values before this one, sorted
    for value in values:
        S += bisect_left(before, value) - (len(before) - bisect_right(before, value))
        insort(before, value)
    same = Counter(values)
    V = k * (k - 1) * (2 * k + 5) - sum((same[value] - 1) * (2 * same[value] + 5) for value in values)
    left, right = 18 * (abs(S) - 1)**2 * 10**8, crit * V
    ties = 'with ties' if len(same) < k else 'without ties'
    note('trend: S = 0', S == 0)
    note('trend: S = 1 or -1', abs(S) == 1)
    if S:
        note(f'trend: equal at `crit`, {ties}', left == right > 0)
        note(f'trend: 0, and not with `crit` one lower, {ties}', right - V < left <= right)
        note(f'trend: not 0, but with `crit` one higher, {ties}', right < left <= right + V)
    if S == 0 or left <= right:
        note('trend: is 0')
        return 0
    note(f'trend: is {sign(S)}')
    return sign(S)


class Row:
    """The figure A / B of a row, its reason, and the number k of the entries that are used."""
    def __init__(self, how, entries, gaps, crit=0):
        pairs = [(entry[0], entry[1] if len(entry) == 2 else [1, KNOWN]) for entry in entries]
        used = [(x[0], y[0]) for x, y in pairs if x[1] == KNOWN and y[1] == KNOWN]
        self.k = len(used)
        self.A = self.B = M
        self.reason = first_missing([cell for pair in pairs for cell in pair])
        if self.reason and used and gaps == 'skip' and how != 'level':
            self.reason = KNOWN
        if self.reason == KNOWN:
            result = self.fraction(how, used, crit) if used else None
            if result is None:
                self.reason = NO_ANSWER
            else:
                self.A, self.B = result

    @staticmethod
    def fraction(how, used, crit):
        """A and B, or None for no answer."""
        weight = sum(y for _, y in used)
        if how == 'total':
            return sum(x * y for x, y in used), 1
        if how == 'mean':
            return (sum(x * y for x, y in used), weight) if weight else None
        if how == 'ratio':
            return (sum(x for x, _ in used), weight) if weight else None
        if how == 'ratios':
            above = [(x, y) for x, y in used if y > 0]
            note('ratios: some y are 0 and some are not', 0 < len(above) < len(used))
            product = prod(y for _, y in above)
            return (sum(x * (product // y) for x, y in above), len(above) * product) if above else None
        values = [x for x, _ in used]
        if how == 'frequent':
            count = Counter(values)
            most = [value for value in count if count[value] == max(count.values())]
            note('frequent: a tie', len(most) > 1)
            note('frequent: a tie, and the smallest is not the first', len(most) > 1 and most[0] != min(most))
            return min(most), 1
        if how == 'level':
            values = [sum(values[:i + 1]) for i in range(len(values))] if len(values) < 100 else running(values)
        result = mann_kendall(values, crit)
        return None if result is None else (result, 1)

    def exact(self):
        return [M if self.reason else Fraction(self.A, self.B), self.reason]

    def figure(self, scale=1, what='figure'):
        return [M if self.reason else rounded(scale * self.A, self.B, what), self.reason]


def running(values):
    totals = [0]
    for value in values:
        totals.append(totals[-1] + value)
    return totals[1:]


def columns(*those):
    """Entries from columns of cells."""
    return [list(entry) for entry in zip(*those)]


def answer_rows(q):
    c, how, gaps, scale, crit, rows = (q[name] for name in ('c', 'how', 'gaps', 'scale', 'crit', 'rows'))
    if c in (1, 2) and any(len(entry) != c for row in rows for entry in row):
        raise ValueError('an entry has `c` cells')
    most = 100 if how == 'ratios' else 1_000 if how in ONLY_ONE else 1_000_000
    one.refuse_first(
        ('Argument', lambda: c not in (1, 2) or how not in HOW or (c == 2 and how in ONLY_ONE) or gaps not in GAPS
         or outside(scale, (1, MILLION)) or outside(crit, CRIT)
         or c == 2 and any(y[0] != M and y[0] < 0 for row in rows for _, y in row)),
        ('Size', lambda: outside(len(rows), (1, 1_000_000)) or any(len(row) > most for row in rows)),
        ('Range', lambda: any(is_wrong(cell, AMOUNT) for row in rows for entry in row for cell in entry)))
    figures = [Row(how, row, gaps, crit) for row in rows]
    return [[*row.figure(scale), row.A, row.B, row.reason, row.k] for row in figures]


# ---------------------------------------------------------------- section 16

TABLES = {
    'aquifer': {'hard rock': 0, 'alluvium': 1, 'alluvial': 1},
    'groundwater': {'safe': 0, 'semi critical': 1, 'critical': 2, 'over exploited': 3, 'not assessed': 4, 'not accessed': 4},
}
LARGEST_CHARACTER = 1_114_111
MOST_CHARACTERS = 1_000


def plain_text(characters):
    """The words of a text, with one space between them."""
    small = [c + 32 if 65 <= c <= 90 else 32 if c in (45, 95, 9, 10, 13) else c for c in characters]
    words, word = [], []
    for c in [*small, 32]:
        if c != 32:
            word.append(chr(c))
        elif word:
            words.append(''.join(word))
            word = []
    return ' '.join(words)


def code_of(table, name):
    """`name` is a list of characters, or the reason for which it is absent."""
    if isinstance(name, int):
        return [M, name]
    text = plain_text(name)
    if text in ('', 'no data'):
        return [M, BLANK]
    return [TABLES[table][text], KNOWN] if text in TABLES[table] else [M, NO_ANSWER]


def is_long(name):
    return not isinstance(name, int) and len(name) > MOST_CHARACTERS


def is_wrong_name(name):
    return outside(name, (1, 5)) if isinstance(name, int) else any(outside(c, (0, LARGEST_CHARACTER)) for c in name)


def answer_names(q):
    table, names = q['table'], q['names']
    one.refuse_first(
        ('Argument', lambda: table not in TABLES),
        ('Size', lambda: outside(len(names), (1, 100_000)) or any(map(is_long, names))),
        ('Range', lambda: any(map(is_wrong_name, names))))
    codes = [code_of(table, name) for name in names]
    return [[code, reason, code, M if reason else 1, reason] for code, reason in codes]


# ---------------------------------------------------------------- section 17: the inputs

TURN = ('change', 'level')
UNKNOWN = ('open', 'fails')
EDGE = ('at_least', 'above')
SHARES = ('plains', 'ridges', 'slopes', 'valleys', 'hill slopes')

LIMITS = ('first', 'second', 'third', 'fourth')

# For each entry the arguments with their words or their range, the cells that a watershed has once,
# and those that it has each year. The range of `c` is from 0 to d, and that of `w` from 1 to W.
ENTRIES = {
    'e307': ({'turn': TURN, 'gaps': GAPS, 'crit': CRIT, 'zero': ('plus', 'own'), 'flat': ('falling', 'own')},
             {}, {'change': AMOUNT}),
    'e305': ({'least': AREA, 'gaps': GAPS, 'crit': CRIT},
             {'area': AREA}, {'area of the year': AREA}),
    'e311': ({'turn': TURN, 'gaps': GAPS, 'crit': CRIT, 'unknown': UNKNOWN, 'unrated': ('stressed', 'blank')},
             {'area': AREA}, {'change': AMOUNT}),
    'e316': ({'gaps': GAPS, 'crit': CRIT, 'unknown': UNKNOWN, 'c': None, 'd': (1, 1_000)},
             {'area': AREA}, {'rabi': AREA, 'whole': AREA}),
    'e308': ({'weeks': WEEKS, 'edge': EDGE, 'gaps': GAPS, 'ratio': ('sums', 'years')},
             {}, {'moderate': WEEKS, 'severe': WEEKS, 'rain': AMOUNT, 'runoff': AMOUNT, 'change, kharif': AMOUNT, 'change, rabi': AMOUNT, 'change, zaid': AMOUNT}),
    'e306': ({'w': None, 'filled': ('nonzero', 'known'), 'gaps': GAPS, 'weeks': WEEKS, 'edge': EDGE, 'on': ('percent', 'amount', 'trend'), 'crit': CRIT},
             {'area': AREA}, {'kharif': AREA, 'rabi': AREA, 'zaid': AREA, 'whole': AREA, 'moderate': WEEKS, 'severe': WEEKS}),
    'e304': ({'gaps': GAPS, 'low': SHARE, 'high': SHARE, 'c': None, 'd': (1, 1_000)},
             {'land': AREA}, {'one crop': AREA, 'two crops': AREA, 'three crops': AREA}),
    'e300': ({'trees': SHARE, 'shrubs': SHARE, 'farms': SHARE, 'single': ('kharif', 'both')},
             {'trees': SHARE, 'shrubs': SHARE, 'one crop in kharif': SHARE, 'one crop outside kharif': SHARE, 'two crops': SHARE, 'three crops': SHARE, 'class': (0, 3)}, {}),
    'e312': ({'weeks': WEEKS, 'edge': EDGE},
             {}, {'mild': WEEKS, 'moderate': WEEKS, 'severe': WEEKS}),
    'e313': ({'gaps': GAPS, 'weigh': ('alike', 'area')},
             {'code': (0, 100), 'area': AREA, **{share: SHARE for share in SHARES}}, {}),
    'e298': ({'w': None, 'on': ('distance', 'divergence'), 'limit': (0, 1_000), 'gaps': GAPS},
             {'area': AREA, **{share: SHARE for share in SHARES}}, {}),
    'e297': ({'gaps': GAPS, **{name: AREA for name in LIMITS}},      # the range is that of an area, the unit that of the rain
             {}, {'rain': AMOUNT}),
}


def range_of(entry, name, q):
    """The range of a number or the words of an argument."""
    if name == 'c':
        return 0, q['d']
    if name == 'w':
        return 1, len(q['cells'])
    return ENTRIES[entry][0][name]


def is_wrong_argument(entry, name, q):
    allowed = range_of(entry, name, q)
    return q[name] not in allowed if isinstance(allowed[0], str) else outside(q[name], allowed)


def refuse_entry(q):
    entry = q['question']
    arguments, once, yearly = ENTRIES[entry]
    names = {'question', 'Y', 'cells', *arguments} | ({'names'} if entry == 'e311' else set())
    if set(q) != names:
        raise ValueError(f'{entry} has {sorted(names)}')
    Y, cells = q['Y'], q['cells']
    if Y < 0 or any(len(line) != len(once) + Y * len(yearly) for line in cells):
        raise ValueError('a watershed has all its cells')
    its_names = q.get('names', [])
    if entry == 'e311' and (len(its_names) != len(cells) or any(len(two) != 2 for two in its_names)):
        raise ValueError('a watershed has two names')
    its_names = [name for two in its_names for name in two]
    limits = [*once.values(), *list(yearly.values()) * Y]
    one.refuse_first(
        ('Argument', lambda: any(is_wrong_argument(entry, name, q) for name in arguments)),
        ('Size', lambda: outside(len(cells), (1, 100_000)) or outside(Y, (1, 100) if yearly else (0, 0)) or any(map(is_long, its_names))),
        ('Range', lambda: any(map(is_wrong_name, its_names)) or any(is_wrong(cell, limit) for line in cells for cell, limit in zip(line, limits))))


class Data:
    """The cells of a watershed by name: one cell, or a list of one cell for each year."""
    def __init__(self, q, line):
        _, once, yearly = ENTRIES[q['question']]
        self.cells = dict(zip(once, line))
        for i, name in enumerate(yearly, len(once)):
            self.cells[name] = line[i::len(yearly)]

    def __getitem__(self, name):
        return self.cells[name]


# ---------------------------------------------------------------- section 17: by the steps

def pattern(conditions, unknown):
    """The state of a pattern of section 12 with conditions on one cell each: (cell, op, limit)."""
    first = None
    fails = False
    for (value, reason), op, limit in conditions:
        if reason:
            fails |= unknown == 'fails'
            first = first or reason
        else:
            fails |= not one.COMPARE[op](value, limit)
    return [0, KNOWN] if fails else [M, first] if first else [1, KNOWN]


def trend_of(cells, q):
    how = 'level' if q.get('turn') == 'level' else 'trend'
    return Row(how, columns(cells), q['gaps'], q['crit']).figure()


def steps_307(q, all_data):
    final, then = [], []
    for data in all_data:
        total = Row('total', columns(data['change']), q['gaps'])
        trend = trend_of(data['change'], q)
        # A state depends on the sign of the balance alone, and the sign has no range to leave.
        balance = [M if total.reason else sign(total.A), total.reason]
        final.append(one.groundwater(balance, trend, [M, BLANK], [M, BLANK], q['zero'], q['flat'])['state'])
        note(f'balance {balance[0]} and trend {trend[0]}')
        then.append([total.figure(), [M if total.reason else rounded(total.A, total.k, 'mean change'), total.reason], trend, total.k])
    return final, then


def steps_305(q, all_data):
    trends = [trend_of(data['area of the year'], q) for data in all_data]
    large = one.group_share([data['area'] for data in all_data], '>', q['least'], (0, 1), 'at_least', q['gaps'])
    falling = one.group_share(trends, '=', -1, (0, 1), 'at_least', q['gaps'])
    h, k = falling['h'][0], falling['k'][0]
    if falling['share'][1] == KNOWN:
        rounded(MILLION * h, k, 'share')
    note('a trend is missing and another is known', 0 < k < len(trends))
    return [large['h'][0], falling['share']], [large['k'][0], h, k, trends]


def total_and_share(states, areas, gaps):
    """Of the areas in which a pattern holds."""
    note('the sum of the used areas is 0', Row('mean', columns(states, areas), gaps).reason == NO_ANSWER)
    return [Row('total', columns(states, areas), gaps).figure(), Row('mean', columns(states, areas), gaps).figure(MILLION, 'share')]


def steps_311(q, all_data):
    states, then = [], []
    for data, (aquifer, stage) in zip(all_data, q['names']):
        a, s = code_of('aquifer', aquifer), code_of('groundwater', stage)
        trend = trend_of(data['change'], q)
        in_pattern = [M, BLANK] if q['unrated'] == 'blank' and s == [4, KNOWN] else s
        state = pattern([(in_pattern, '≠', 0), (trend, '=', -1)], q['unknown'])
        states.append(state)
        note(f'class {s[0]} and trend {trend[0]}')
        note(f'aquifer {a[0]} and class {s[0]}')
        then.append([state, one.groundwater([M, BLANK], [M, BLANK], a, s, 'own', 'own')['extraction'], s, trend])
    return total_and_share(states, [data['area'] for data in all_data], q['gaps']), then


def steps_316(q, all_data):
    states, then = [], []
    limit = Fraction(q['c'], q['d'])
    for data in all_data:
        mean = Row('ratios', columns(data['rabi'], data['whole']), q['gaps'])
        trend = trend_of(data['whole'], q)
        x, reason = mean.exact()
        if reason == KNOWN:
            note('the mean is c / d', x == limit)
            note('the mean is just below c / d', 0 < limit - x < Fraction(1, 1_000))
            note('the mean is just above c / d', 0 < x - limit < Fraction(1, 1_000))
            note('the mean is below c / d, and rounded it is not', x < limit and one.nearest(MILLION * x) >= limit * MILLION)
        else:
            note('no year with water, and none is missing', reason == NO_ANSWER)
        states.append(pattern([([x, reason], '<', limit), (trend, '=', -1)], q['unknown']))
        note(f'state {states[-1][0]}')
        then.append([states[-1], mean.figure(MILLION, 'mean of the ratios'), trend])
    return total_and_share(states, [data['area'] for data in all_data], q['gaps']), then


def drought_or_other(moderate, severe, q):
    """The group of a year, or None."""
    if moderate[1] or severe[1]:
        return None
    together = moderate[0] + severe[0]
    note(f'weeks: one below the limit, {q["edge"]}', together == q['weeks'] - 1)
    note(f'weeks: at the limit, {q["edge"]}', together == q['weeks'])
    note(f'weeks: one above the limit, {q["edge"]}', together == q['weeks'] + 1)
    return int(together >= q['weeks'] if q['edge'] == 'at_least' else together > q['weeks'])


def steps_308(q, all_data):
    final, then = [], []
    for data in all_data:
        weeks = columns(data['moderate'], data['severe'])
        seasons = columns(data['change, kharif'], data['change, rabi'], data['change, zaid'])
        changes = [Row('total', columns(three), 'strict').figure() for three in seasons]
        got = one.drought_years([[*two, a, b] for two, a, b in zip(weeks, data['rain'], data['runoff'])], q['weeks'], q['edge'], q['gaps'], 0, q['ratio'], 'percent')
        no_weeks = first_missing([cell for two in weeks for cell in two]) if q['gaps'] == 'strict' else KNOWN
        groups = [drought_or_other(*two, q) for two in weeks]
        note('a year in no group', None in groups)
        lines = []
        for name, is_drought in (('drought', 1), ('other', 0)):
            # Three seasons can go beyond the range of `a` in section 9, so this mean is a row.
            its = [change for change, group in zip(changes, groups) if group == is_drought]
            mean = Row('mean', columns(its), q['gaps'])
            if no_weeks:
                mean.reason = no_weeks
            change = mean.figure(1, 'mean change')
            sign_of = [M if mean.reason else sign(mean.A), mean.reason]
            note(f'sign {sign_of[0]}')
            note('the mean change is rounded to 0 and is not 0', change[0] == 0 != sign_of[0])
            note('no year in a group', not its)
            note('a change is beyond the range of an amount', any(reason == KNOWN and outside(value, AMOUNT) for value, reason in its))
            group = got[name]
            rains = [a[0] for a, g in zip(data['rain'], groups) if g == is_drought and not a[1]]
            if group['mean_a'][1] == KNOWN:
                rounded(sum(rains), len(rains), 'mean rain')
            both = [(a[0], b[0]) for a, b, g in zip(data['rain'], data['runoff'], groups) if g == is_drought and not a[1] and not b[1]]
            note('part: no rain in the used years', group['part'][1] == NO_ANSWER and both)
            if group['part'][1] == KNOWN:
                wet = [Fraction(b, a) for a, b in both if a > 0]
                rounded(MILLION * sum(wet), len(wet), 'part, years') if q['ratio'] == 'years' else rounded(MILLION * sum(b for _, b in both), sum(a for a, _ in both), 'part, sums')
            note('part: rain of 0 or below in a used year beside another', group['part'][1] == KNOWN and min(a for a, _ in both) <= 0)
            lines.append([group['years'], group['mean_a'], [*change, mean.k], [*sign_of, mean.k], group['part']])
        final.append(lines)
        then.append(got['apart'])
    return final, then


def falls(mine, q, trend):
    """For the drought years and then the other years [fall as a share, used years, fall as an area];
    the word; and the numbers of drought years, other years and years in no group."""
    weeks = columns(mine['moderate'], mine['severe'])
    surfaces = columns(mine['kharif'], mine['rabi'])
    got = {on: one.drought_years([[*two, *pair] for two, pair in zip(weeks, surfaces)], q['weeks'], q['edge'], q['gaps'], 0, 'sums', on) for on in ('percent', 'amount')}
    shares = got['percent']
    no_weeks = first_missing([cell for two in weeks for cell in two]) if q['gaps'] == 'strict' else KNOWN
    note('the weeks of a year are missing in part', any(bool(a[1]) != bool(b[1]) for a, b in weeks))
    groups = [drought_or_other(*two, q) for two in weeks]
    figures = []
    for name, is_drought in (('drought', 1), ('other', 0)):
        its = [pair for pair, group in zip(surfaces, groups) if group == is_drought]
        used = [(a[0], b[0]) for a, b in its if not a[1] and not b[1]]
        *share, k = shares[name]['drop']
        reason = no_weeks or Row('total', its, q['gaps']).reason
        lost, all_of_it = sum(a - b for a, b in used), sum(a for a, _ in used)
        area = [M if reason else rounded(lost, k, 'fall as an area'), reason]
        if share[1] == KNOWN:
            rounded(MILLION * lost, all_of_it, 'fall as a share')
        figures.append([share, k, area])
        note(f'{name} years: there is none', not its)
        note(f'{name} years: some, and none is used, {q["gaps"]}', its and not used)
        note(f'{name} years: the fall is 0', share == [0, KNOWN])
        note(f'{name} years: more water in rabi than in kharif', area[1] == KNOWN and lost < 0)
        note(f'{name} years: no water in kharif, and a fall as an area', share[1] == NO_ANSWER and area[1] == KNOWN)
        for i, season in enumerate(('kharif', 'rabi')):
            note(f'{name} years: {season} is missing in some, {q["gaps"]}', used and any(pair[i][1] and not pair[1 - i][1] for pair in its))
    if q['on'] == 'trend':
        value, reason = trend
        word = [M, reason] if reason else got['amount' if value == 1 else 'percent']['harder']
        note(f'`harder` by the trend {value}')
    else:
        value, word = None, got[q['on']]['harder']
    note(f'`harder` is {word[0]}, {q["on"]}')
    two_words = [got[on]['harder'] for on in ('percent', 'amount')]
    if first_missing(two_words) == KNOWN and two_words[0] != two_words[1]:
        note(f'the shares and the areas give two words, {q["on"]}' + (f' {value}' if q['on'] == 'trend' else ''))
    return figures, word, [shares['drought']['years'], shares['other']['years'], shares['apart']]


def steps_306(q, all_data):
    w = q['w']
    latest = one.latest_year([[data['whole']] for data in all_data], w, q['filled'], 'own', [])
    year, surface = latest['years'][0], latest['figures'][0]
    mine = all_data[w - 1]
    note('no year', year == 0)
    note('no year, as all have no layer', year == 0 and surface[1] == NO_LAYER)
    note('the latest year is not the last one', 0 < year < q['Y'])
    note('the figure of `w` in the latest year is missing', year and surface[1])
    note('the figure of `w` in the latest year is 0', year and surface[0] == 0)
    note('the area of `w` is 0', mine['area'] == [0, KNOWN])
    final = [year, surface, Row('ratio', [[surface, mine['area']]], q['gaps']).figure(MILLION, 'share of the area')]
    for season in ('rabi', 'zaid'):
        final.append(Row('ratio', columns(mine[season], [mine['area']] * q['Y']), q['gaps']).figure(MILLION, f'share of {season}'))
    trend = trend_of(mine['kharif'], q)
    two_groups, word, numbers = falls(mine, q, trend)
    final += [*two_groups, word]
    years = []
    for y in range(q['Y']):
        shares = [Row('ratio', [[data[season][y], data['whole'][y]] for data in all_data], q['gaps']) for season in ('kharif', 'rabi', 'zaid')]
        note('the whole of a year is 0', any(row.reason == NO_ANSWER for row in shares))
        years.append([row.figure(MILLION, 'yearly share') for row in shares])
    return final, [trend, *numbers, years]


CROPS = ('one crop', 'two crops', 'three crops')


def steps_304(q, all_data):
    years = []
    for y in range(q['Y']):
        lines = [[*(data[crop][y] for crop in CROPS), data['land']] for data in all_data]
        used = [line for line in lines if not first_missing(line)]
        reason = first_missing([cell for line in lines for cell in line])
        note('a year with some of the watersheds', reason and used)
        if reason and (q['gaps'] == 'strict' or not used):
            years.append([[M, reason]] * 4)
            continue
        shares = [Row('ratio', [[line[i], line[3]] for line in used], q['gaps']).figure(MILLION, 'yearly share') for i in range(3)]
        # Sums of areas can go beyond the range of an area, so section 8 gets them divided by the number of watersheds.
        *parts, land = [[Fraction(sum(line[i][0] for line in used), len(used)), KNOWN] for i in range(4)]
        got = one.parts_and_rest(parts, land, '>', 0)
        note('more crops than land', got['over'][0] == 1)
        note('exactly as many crops as land', sum(part[0] for part in parts) == land[0] > 0)
        note('the land of a year is 0', land[0] == 0)
        if land[0]:
            rounded(MILLION * got['rest'][0], land[0], 'share of the rest')
        years.append([*shares, got['share_of_rest']])
    low, high = (Fraction(q[name], MILLION) for name in ('low', 'high'))
    classes = []
    for data in all_data:
        share, reason = Row('ratio', columns(data['two crops'], [data['land']] * q['Y']), q['gaps']).exact()
        if reason:
            classes.append([M, reason])
            note('a class without an answer', reason == NO_ANSWER)
            continue
        for name, limit in (('low', low), ('high', high)):
            note(f'the mean is `{name}`', share == limit)
            note(f'the mean is just below `{name}`', 0 < limit - share <= Fraction(1, 10_000))
            note(f'the mean is just above `{name}`', 0 < share - limit <= Fraction(1, 10_000))
        near = Fraction(one.nearest(MILLION * share), MILLION)
        note('the rounded mean would give another class', (share <= low, share >= high) != (near <= low, near >= high))
        classes.append([1 if share <= low else 3 if share >= high else 2, KNOWN])
    groups = [one.group_share(classes, '=', number, (q['c'], q['d']), 'at_least', q['gaps']) for number in (1, 2, 3)]
    for got in groups:
        note('exactly the quorum', got['h'][0] and got['h'][0] * q['d'] == q['c'] * got['k'][0])
    enough = [got['enough'] for got in groups]
    reason = first_missing(enough)
    note('two classes are enough', enough.count([1, KNOWN]) > 1)
    note('a class is missing and another is known', first_missing(classes) and groups[0]['k'][0])
    group = [M, reason] if reason else [next((number for number, (yes, _) in enumerate(enough, 1) if yes), 0), KNOWN]
    note(f'the group is in class {group[0]}')
    return [group], [*(got['h'][0] for got in groups), years, classes]


FARMLAND = {'kharif': ('one crop in kharif', 'two crops', 'three crops'),
            'both': ('one crop in kharif', 'one crop outside kharif', 'two crops', 'three crops')}


def steps_300(q, all_data):
    final, then = [], []
    for data in all_data:
        crops = [data[crop] for crop in FARMLAND[q['single']]]
        farms = Row('total', columns(crops), 'strict').figure()
        shares = [('trees', data['trees']), ('shrubs', data['shrubs']), ('farms', farms)]
        trees, shrubs, above = (pattern([(cell, '>', q[name])], 'open') for name, cell in shares)
        advice = pattern([(data['class'], '≠', 0), (data['class'], '≠', 2), (farms, '>', q['farms'])], 'open')
        for name, cell in shares:
            if cell[1] == KNOWN:
                for beyond, words in ((-1, 'one below'), (0, 'at'), (1, 'one above')):
                    note(f'{name}: {words} the limit', cell[0] == q[name] + beyond)
        amount = 'missing' if farms[1] else 'above its limit' if above[0] else 'at its limit' if farms[0] == q['farms'] else 'below its limit'
        note(f'class {data["class"][0]}, the farmland is {amount}')
        reasons = [reason for _, reason in crops if reason]
        note('two crops are missing with two reasons', len(set(reasons)) > 1)
        note('the class and the farmland are missing with two reasons', data['class'][1] and farms[1] and data['class'][1] != farms[1])
        outside_kharif = data['one crop outside kharif'][1]
        note(f'one crop outside kharif is missing alone, {q["single"]}', outside_kharif and not first_missing([data[crop] for crop in FARMLAND['kharif']]))
        note('one crop outside kharif is missing and a later crop too, with two reasons', q['single'] == 'both' and outside_kharif and farms[1] == outside_kharif != first_missing(crops[2:]) != KNOWN)
        if not first_missing([data[crop] for crop in FARMLAND['both']]):
            two = [sum(data[crop][0] for crop in names) > q['farms'] for names in FARMLAND.values()]
            note(f'the other `single` gives other advice, {q["single"]}', two[0] != two[1] and data['class'][0] in (1, 3))
        note('the crops are above 100 percent', farms[1] == KNOWN and farms[0] > MILLION)
        final.append([trees, shrubs, advice])
        then.append([farms, above])
    return final, then


def steps_312(q, all_data):
    final = []
    for data in all_data:
        lines = []
        for mild, moderate, severe in columns(data['mild'], data['moderate'], data['severe']):
            weeks = Row('mean', [[mild, [1, KNOWN]], [moderate, [2, KNOWN]], [severe, [3, KNOWN]]], 'strict').figure(10_000, 'weeks')
            is_drought = drought_or_other(moderate, severe, q)
            note('only the mild weeks are missing', weeks[0] == M and is_drought is not None)
            lines.append([weeks, one.figure([moderate, severe], lambda: is_drought)])
        final.append(lines)
    return final, []


def share_means(all_data, gaps, by_area):
    """The five means over all watersheds."""
    figures = []
    for share in SHARES:
        its = [data[share] for data in all_data]
        row = Row('mean', columns(its, [data['area'] for data in all_data]) if by_area else columns(its), gaps)
        note('the sum of the used areas is 0', row.reason == NO_ANSWER)
        figures.append(row.figure(1, 'mean of a share'))
    return figures


def steps_313(q, all_data):
    codes = [data['code'] for data in all_data]
    code = Row('frequent', columns(codes), q['gaps'])
    count = codes.count([code.A, KNOWN]) if code.reason == KNOWN else 0
    note('all codes are missing', not code.k)
    return [code.figure(), *share_means(all_data, q['gaps'], q['weigh'] == 'area')], [count, code.k]


def steps_298(q, all_data):
    means = share_means(all_data, q['gaps'], True)
    mine = all_data[q['w'] - 1]
    got = one.landforms([mine[share] for share in SHARES], means, q['on'], q['limit'])
    note('the shares of `w` are all 0', all(mine[share] == [0, KNOWN] for share in SHARES))
    note('the means are all 0', all(mean == [0, KNOWN] for mean in means))
    note(f'differ is {got["differ"][0]}, {q["on"]}', got['differ'][0] != M)
    for name in ('watershed', 'tehsil'):
        note(f'two or more are the largest, {name}', got[name]['equal'][1] == KNOWN and got[name]['equal'][0] > 1)
    return [got['differ']], [*(got[name][which] for name in ('watershed', 'tehsil') for which in ('largest', 'second', 'equal')), *means]


def steps_297(q, all_data):
    limits = [q[name] for name in LIMITS]
    note('the limits are out of order', limits != sorted(limits))
    note('two limits are equal', len(set(limits)) < 4)
    final, then = [], []
    for data in all_data:
        rain = Row('mean', columns(data['rain']), q['gaps'])
        mean = rain.exact()
        states = [pattern([(mean, '≥', limit)], 'open') for limit in limits]
        reason = first_missing(states)
        final.append([M if reason else sum(state for state, _ in states), reason])
        then.append([rain.figure(1, 'mean rain'), rain.k])
        note(f'class {final[-1][0]}')
        reasons = [why for _, why in data['rain'] if why]
        note(f'some years are missing, {q["gaps"]}', reasons and rain.k)
        note(f'no year is used, {q["gaps"]}', not rain.k)
        note('the class is missing, and the years have two reasons', reason and len(set(reasons)) > 1)
        if reason:
            continue
        for name, limit in zip(LIMITS, limits):
            beyond = rain.A - limit * rain.B                  # in units of the sum of the rain
            note(f'the mean is just below `{name}`', beyond == -1)
            note(f'the mean is `{name}`', beyond == 0)
            note(f'the mean is just above `{name}`', beyond == 1)
            note(f'only rounding brings the mean to `{name}`', beyond < 0 and then[-1][0][0] == limit)
        passed = [state for state, _ in states]
        note('a limit is reached and one before it is not', passed != sorted(passed, reverse=True))
        note('two equal limits are reached', len({limit for limit in limits if limit <= mean[0]}) < sum(passed))
        note('the mean is below 0', mean[0] < 0)
    return final, then


# ---------------------------------------------------------------- section 17: directly from the data

def over(places, gaps, formula):
    """A figure over places, each a list of cells. `formula` gets the values of the places without a
    missing cell, and gives None for no answer."""
    whole = [[v for v, _ in place] for place in places if not any(reason for _, reason in place)]
    if len(whole) < len(places) and (gaps == 'strict' or not whole):
        return [M, next(reason for place in places for _, reason in place if reason)]
    value = formula(whole) if whole else None
    return [M, NO_ANSWER] if value is None else [value, KNOWN]


def half_up(x):
    return floor(x + Fraction(1, 2))


def is_trend(values, crit):
    """The sign of S when z^2 = (|S| - 1)^2 / variance is above crit / 10^8. The variance is that of
    S under groups of t equal values: (k (k-1) (2k+5) - sum of t (t-1) (2t+5) over the groups) / 18."""
    if len(values) < 5:
        return None
    S = sum((b > a) - (b < a) for j, b in enumerate(values) for a in values[:j])
    if abs(S) < 2:
        return 0
    def term(t):
        return t * (t - 1) * (2 * t + 5)
    variance = Fraction(term(len(values)) - sum(term(values.count(v)) for v in set(values)), 18)
    return (1 if S > 0 else -1) if (abs(S) - 1)**2 / variance > Fraction(crit, 10**8) else 0


def its_trend(cells, q):
    places = [[cell] for cell in cells]
    if q.get('turn') == 'level':
        return over(places, 'strict', lambda those: is_trend([sum(v for v, in those[:i]) for i in range(1, len(those) + 1)], q['crit']))
    return over(places, q['gaps'], lambda those: is_trend([v for v, in those], q['crit']))


def direct_307(q, all_data):
    final = []
    for data in all_data:
        total = over([[cell] for cell in data['change']], q['gaps'], lambda those: sum(v for v, in those))
        trend = its_trend(data['change'], q)
        if total[1] or trend[1]:
            final.append([M, total[1] or trend[1]])
            continue
        up, turn = total[0], trend[0]
        third = 0 if up > 0 or (up == 0 and q['zero'] == 'plus') else 1 if up == 0 else 2
        place = 1 if turn == 1 else 3 if turn == -1 or q['flat'] == 'falling' else 2
        final.append([3 * third + place, KNOWN])
    return final


def direct_305(q, all_data):
    falls = over([[its_trend(data['area of the year'], q)] for data in all_data], q['gaps'],
                 lambda those: half_up(Fraction(MILLION * sum(v == -1 for v, in those), len(those))))
    return [sum(reason == KNOWN and v > q['least'] for v, reason in (data['area'] for data in all_data)), falls]


def area_and_share(flags, areas, gaps):
    places = [[flag, area] for flag, area in zip(flags, areas)]
    return [over(places, gaps, lambda those: sum(area for flag, area in those if flag)),
            over(places, gaps, lambda those: half_up(Fraction(MILLION * sum(area for flag, area in those if flag), sum(area for _, area in those))) if any(area for _, area in those) else None)]


def both_hold(first, second, unknown):
    """Of two conditions, each True, False or a reason."""
    if unknown == 'fails':
        return [int(first is True and second is True), KNOWN]
    if first is False or second is False:
        return [0, KNOWN]
    return [1, KNOWN] if first is second is True else [M, first if first is not True else second]


STRESSED = {'safe': False, 'semi critical': True, 'critical': True, 'over exploited': True, 'no data': BLANK, '': BLANK}


def direct_311(q, all_data):
    flags = []
    for data, (_, stage) in zip(all_data, q['names']):
        if isinstance(stage, int):
            unsafe = stage
        else:
            text = ' '.join(''.join(chr(c) for c in stage).translate({**{c: c + 32 for c in range(65, 91)}, **dict.fromkeys((45, 95, 9, 10, 13), ' ')}).split(' '))
            text = ' '.join(word for word in text.split(' ') if word)
            unsafe = (True if q['unrated'] == 'stressed' else BLANK) if text in ('not assessed', 'not accessed') else STRESSED.get(text, NO_ANSWER)
        trend, reason = its_trend(data['change'], q)
        flags.append(both_hold(unsafe, reason or trend == -1, q['unknown']))
    return area_and_share(flags, [data['area'] for data in all_data], q['gaps'])


def direct_316(q, all_data):
    flags = []
    for data in all_data:
        def mean_is_low(those):
            parts = [Fraction(x, y) for x, y in those if y]
            return sum(parts) * q['d'] < q['c'] * len(parts) if parts else None
        low, reason = over([[x, y] for x, y in zip(data['rabi'], data['whole'])], q['gaps'], mean_is_low)
        trend, no_trend = its_trend(data['whole'], q)
        flags.append(both_hold(reason or low, no_trend or trend == -1, q['unknown']))
    return area_and_share(flags, [data['area'] for data in all_data], q['gaps'])


def direct_308(q, all_data):
    final = []
    least = q['weeks'] + (q['edge'] == 'above')
    for data in all_data:
        years = [dict(zip(ENTRIES['e308'][2], cells)) for cells in zip(*(data[name] for name in ENTRIES['e308'][2]))]
        weeks = [cell for year in years for cell in (year['moderate'], year['severe'])]
        gone = next((reason for _, reason in weeks if reason), 0) if q['gaps'] == 'strict' else 0
        known = [year for year in years if not year['moderate'][1] and not year['severe'][1]]
        lines = []
        for want in (True, False):
            its = [year for year in known if (year['moderate'][0] + year['severe'][0] >= least) == want]
            seasons = ('change, kharif', 'change, rabi', 'change, zaid')

            def figure(names, formula):
                places = [[year[name] for name in names] for year in its]
                value = [M, gone] if gone else over(places, q['gaps'], formula)
                return [*value, sum(not any(reason for _, reason in place) for place in places)]

            def part(those):
                if q['ratio'] == 'sums':
                    rain = sum(a for a, _ in those)
                    return half_up(Fraction(MILLION * sum(b for _, b in those), rain)) if rain > 0 else None
                wet = [Fraction(MILLION * b, a) for a, b in those if a > 0]
                return half_up(sum(wet) / len(wet)) if wet else None

            def total(those):
                return sum(map(sum, those))

            lines.append([len(its),
                          figure(['rain'], lambda those: half_up(Fraction(total(those), len(those)))),
                          figure(seasons, lambda those: half_up(Fraction(total(those), len(those)))),
                          figure(seasons, lambda those: (total(those) > 0) - (total(those) < 0)),
                          figure(['rain', 'runoff'], part)])
        final.append(lines)
    return final


def direct_306(q, all_data):
    mine = all_data[q['w'] - 1]
    area = mine['area']
    year = 0
    for y in range(q['Y']):
        for data in all_data:
            v, reason = data['whole'][y]
            if not reason and (v or q['filled'] == 'known'):
                year = y + 1
    if year:
        surface = mine['whole'][year - 1]
    else:
        surface = [M, NO_LAYER if {reason for data in all_data for _, reason in data['whole']} == {NO_LAYER} else NO_ANSWER]

    def in_area(cells):
        return over([[cell, area] for cell in cells], q['gaps'], lambda those: half_up(Fraction(MILLION * sum(x for x, _ in those), len(those) * area[0])) if area[0] else None)

    # Each figure of a group with the missing weeks before it, then the word from the same fractions.
    years = list(zip(mine['moderate'], mine['severe'], mine['kharif'], mine['rabi']))
    gone = next((reason for year_ in years for _, reason in year_[:2] if reason), 0) if q['gaps'] == 'strict' else 0
    least = q['weeks'] + (q['edge'] == 'above')

    def fall(want, formula):
        its = [[a, b] for m, s, a, b in years if not m[1] and not s[1] and (m[0] + s[0] >= least) == want]
        return ([M, gone] if gone else over(its, q['gaps'], formula)), sum(not a[1] and not b[1] for a, b in its)

    def of_kharif(those):
        kharif = sum(a for a, _ in those)
        return 1 - Fraction(sum(b for _, b in those), kharif) if kharif else None

    def of_a_year(those):
        return Fraction(sum(a for a, _ in those) - sum(b for _, b in those), len(those))

    groups, by_share, by_area = [], [], []
    for want in (True, False):
        (share, k), (lost, _) = fall(want, of_kharif), fall(want, of_a_year)
        by_share.append(share)
        by_area.append(lost)
        groups.append([[M if share[1] else half_up(MILLION * share[0]), share[1]], k, [M if lost[1] else half_up(lost[0]), lost[1]]])
    trend, no_trend = its_trend(mine['kharif'], q) if q['on'] == 'trend' else (None, 0)
    (first, why), (second, why_too) = by_area if q['on'] == 'amount' or trend == 1 else by_share
    missing = no_trend or why or why_too
    word = [M, missing] if missing else [(first > second) - (first < second), KNOWN]
    return [year, surface, in_area([surface]), in_area(mine['rabi']), in_area(mine['zaid']), *groups, word]


def direct_304(q, all_data):
    classes = []
    for data in all_data:
        def its_class(those):
            crops, land = sum(x for x, _ in those), sum(y for _, y in those)
            if land == 0:
                return None
            return 1 if MILLION * crops <= q['low'] * land else 3 if MILLION * crops >= q['high'] * land else 2
        classes.append([over([[cell, data['land']] for cell in data['two crops']], q['gaps'], its_class)])

    def group(those):
        for number in (1, 2, 3):
            if those.count([number]) * q['d'] >= q['c'] * len(those):
                return number
        return 0
    return [over(classes, q['gaps'], group)]


def direct_300(q, all_data):
    final = []
    for data in all_data:
        trees, shrubs = ([M, reason] if reason else [int(v > q[name]), KNOWN] for name in ('trees', 'shrubs') for v, reason in [data[name]])
        landform, no_landform = data['class']
        crops = [cell for name, cell in data.cells.items() if 'crop' in name and (q['single'] == 'both' or 'outside' not in name)]
        no_crop = next((reason for _, reason in crops if reason), 0)
        if landform in (0, 2) or not no_crop and sum(v for v, _ in crops) <= q['farms']:
            advice = [0, KNOWN]
        else:
            advice = [M, no_landform or no_crop] if no_landform or no_crop else [1, KNOWN]
        final.append([trees, shrubs, advice])
    return final


def direct_312(q, all_data):
    least = q['weeks'] + (q['edge'] == 'above')
    return [[[over([list(year)], 'strict', lambda those: half_up(Fraction(10_000 * (those[0][0] + 2 * those[0][1] + 3 * those[0][2]), 6))),
              over([list(year[1:])], 'strict', lambda those: int(sum(those[0]) >= least))]
             for year in zip(data['mild'], data['moderate'], data['severe'])] for data in all_data]


def weighted(share, all_data, gaps, by_area):
    def mean(those):
        weights = [area for _, area in those] if by_area else [1] * len(those)
        return half_up(Fraction(sum(those[i][0] * weight for i, weight in enumerate(weights)), sum(weights))) if any(weights) else None
    return over([[data[share], data['area']] if by_area else [data[share]] for data in all_data], gaps, mean)


def direct_313(q, all_data):
    code = over([[data['code']] for data in all_data], q['gaps'], lambda those: min((-those.count([v]), v) for v, in those)[1])
    return [code, *(weighted(share, all_data, q['gaps'], q['weigh'] == 'area') for share in SHARES)]


def direct_298(q, all_data):
    first = [all_data[q['w'] - 1][share] for share in SHARES]
    second = [weighted(share, all_data, q['gaps'], True) for share in SHARES]

    def differ(those):
        p, q_ = those[0][:5], those[0][5:]
        if not any(p) or not any(q_):
            return None
        p, q_ = [Fraction(v, sum(p)) for v in p], [Fraction(v, sum(q_)) for v in q_]
        if q['limit'] == 0:
            return int(p != q_)
        with localcontext() as context:
            context.prec = 60

            def number(x):
                return Decimal(x.numerator) / x.denominator
            D = sum(number(a) * number(2 * a / (a + b)).ln() for pair in zip(p, q_) for a, b in (pair, pair[::-1]) if a) / 2
            limit = Decimal(q['limit']) / 1_000
            distance = D - (limit**2 if q['on'] == 'distance' else limit)
            if abs(distance) < Decimal(10)**-50:
                raise ArithmeticError('60 digits do not decide')
            return int(distance > 0)
    return [over([first + second], 'strict', differ)]


# ---------------------------------------------------------------- all questions

def direct_297(q, all_data):
    """The limits are whole, so the mean and its whole part reach the same ones."""
    limits = sorted(q[name] for name in LIMITS)
    return [over([[cell] for cell in data['rain']], q['gaps'], lambda those: bisect_right(limits, sum(v for v, in those) // len(those))) for data in all_data]


STEPS = {'e' + name[6:]: function for name, function in list(globals().items()) if name.startswith('steps_')}
DIRECT = {'e' + name[7:]: function for name, function in list(globals().items()) if name.startswith('direct_')}


def answer_entry(q, check):
    refuse_entry(q)
    entry = q['question']
    all_data = [Data(q, line) for line in q['cells']]
    final, then = STEPS[entry](q, all_data)
    if check:
        other = DIRECT[entry](q, all_data)
        if final != other:
            raise Different(f'{entry}: by the steps {final}, from the data {other}, for {q}')
    return {'final': final, 'then': then}


def answer(question, check=True):
    seen.clear()
    kind = question['question']
    try:
        if kind == 'rows':
            return answer_rows(question)
        if kind == 'names':
            return answer_names(question)
        if kind not in ENTRIES:
            raise ValueError(f'no question {kind}')
        return answer_entry(question, check)
    except Refused as refused:
        return {'refused': refused.reason}
