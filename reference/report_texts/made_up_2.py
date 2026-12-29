"""Made-up inputs for rule_2.py, with counts of what they reach.

    made_up_2.py SEED [COUNT] [FILE]

COUNT is the number of cases of each kind. FILE gets one line of JSON for each case: the kind, the
arguments by name, and the answer or {"refused": reason}. A missing number is -10^12, a missing text
or date null, and a fraction a text, "a/b". The same seed gives the same cases.

Every fourth case is refused on purpose: the reasons of the section, one by one and all together in
every combination, take turns. Such a case is made again until all its reasons hold. An argument
`most_...` is a limit of size that is lower than that of the words, and is given only where it is
lowered. All names are made up.
"""
import json
import random
import re
import sys
from collections import Counter
from datetime import date, timedelta
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import rule_2 as two

M, ABSENT = two.M, two.ABSENT
HALF = Fraction(1, 2)
tags = Counter()          # what the makers themselves count
named = set()             # every name that `tag` can count, also those that are not reached


def tag(name, reached=True):
    named.add(name)
    tags[name] += bool(reached)


def sometimes(r, chance, value, other):
    return value if r.random() < chance else other


def near(r, v, low, high):
    """v, or one beside it, within the range."""
    return min(high, max(low, v + r.choice([-1, 0, 0, 1])))


def numbers_in(r, those, share=0.1):
    """The list with some entries replaced by M."""
    return [sometimes(r, share, M, v) for v in those]


# ================================================================ texts

LOOKALIKES = {'k': '\u212a', 's': '\u017f', 'i': '\u0130', 'a': '\u00e5', 'n': '\u00f1', 'e': '\u00e9', 'h': '\uff28', ' ': '\u00a0\u2013\u2014'}


def written(r, text):
    """Another spelling of a text that is the same once cleaned."""
    letters = ''.join(c.upper() if r.random() < 0.4 else c for c in text)
    blanks = [' ', ' ', '-', '_', '\t', '\n', '\r', '  ', ' - ']
    ends = ['', '', '', ' ', '  ', '-', '_', '\t', '\r\n']
    return r.choice(ends) + ''.join(r.choice(blanks) if c == ' ' else c for c in letters) + r.choice(ends)


def lookalike(r, text):
    """The text with one character that only looks like the one it replaces."""
    places = [i for i, c in enumerate(text) if c in LOOKALIKES]
    if not places:
        return text + '\u00a0'
    i = r.choice(places)
    return text[:i] + r.choice(LOOKALIKES[text[i]]) + text[i + 1:]


def spelled(r, those, what):
    """One of the texts in some form, or a text that is none of them, or nothing."""
    form = r.choice(['as it is', 'written in another way', 'written in another way', 'written in another way', 'lookalike', 'one sign less',
                     'without its blanks', 'with a word more', 'capitals', 'missing', 'empty', 'only blanks'])
    tag(f'{what}: {form}')
    text = r.choice(those)
    if form == 'written in another way':
        return written(r, text)
    if form == 'lookalike':
        return lookalike(r, text)
    if form == 'one sign less':
        i = r.randrange(len(text))
        return text[:i] + text[i + 1:]
    return {'as it is': text, 'without its blanks': re.sub(r'\s', '', text), 'with a word more': text + ' x', 'capitals': text.upper(),
            'missing': None, 'empty': '', 'only blanks': r.choice([' ', '\t', '-', ' _ \n', '   '])}[form]


# ================================================================ 3

YEARS = 1900, 1901, 1904, 1996, 1999, 2000, 2000, 2004, 2019, 2020, 2069, 2099, 2100, 2199, 2200
BAD_YEARS = 0, 19, 1000, 1899, 2201, 2300, 9999
NAMES_OF_MONTHS = 'jan feb mar apr may jun jul aug sep oct nov dec'.split()


def day_of(r, day, month, year, form):
    """A stamp up to its clock. `form` is a-, a/, b, c, b2 or c2."""
    d = r.choice([str(day), f'{day:02}'])
    m = r.choice([str(month), f'{month:02}'])
    if form[0] == 'c':
        name = NAMES_OF_MONTHS[(month - 1) % 12]
        m = r.choice([name, name.title(), name.upper(), name[:2] + name[2].upper()])
    if form[0] == 'a':
        return form[1].join([f'{year:04}', m, d])
    return '-'.join([d, m, f'{year % 100:02}' if form.endswith('2') else f'{year:04}'])


MISSES = {
    'two signs between': lambda r, s: re.sub(r'(\D)(\d+)$', r'\1\1\2', s),
    'a sign of the other kind': lambda r, s: re.sub(r'[-/](?=\w+$)', lambda m: {'-': '/', '/': '-'}[m[0]], s),
    'dots': lambda r, s: re.sub('[-/]', '.', s),
    'a digit more at the end': lambda r, s: s + r.choice('0123456789'),
    'a letter behind': lambda r, s: s + r.choice(['t10:00', 'Z', 'x', ',']),
    'a tab behind': lambda r, s: s + r.choice(['\t', '\n', '\t10:00', '\n10:00', '\u00a010:00']),
    'a T behind': lambda r, s: s + 'T10:00',
    'a tab before': lambda r, s: r.choice(['\t', '\n', '\u00a0', "'"]) + s,
    'a sign before': lambda r, s: r.choice(['-', '+', '0', '1']) + s,
    'digits of another script': lambda r, s: re.sub(r'\d', lambda m: chr(r.choice([0x966, 0xff10]) + int(m[0])), s, count=1),
    'only the end lacks': lambda r, s: s[:-1],
    'only the beginning lacks': lambda r, s: s[1:],
    'a blank within': lambda r, s: re.sub('[-/]', lambda m: m[0] + ' ', s, count=1),
    'a month in full': lambda r, s: s.replace('-', '-july-', 1),
    'a month that is none': lambda r, s: re.sub('[A-Za-z]{3}', lambda m: r.choice(['juk', 'mai', 'okt', 'xxx', '\u017fep', '\u0430pr']), s),
}


def some_stamp(r):
    what = r.random()
    if what < 0.12:
        form = r.choice([None, '', ' ', '   '])
        tag('3 stamp missing' if form is None else '3 stamp of nothing' if not form else '3 stamp of spaces')
        return form
    form = r.choice(['a-', 'a/', 'b', 'c', 'b2', 'c2'])
    day, month, year = r.choice([(r.randint(1, 28), r.randint(1, 12), r.choice(YEARS)), (29, 2, r.choice(YEARS)), (30, r.choice([2, 4, 6, 9, 11]), 2019),
                                 (31, r.randint(1, 12), 2019), (r.choice([0, 28, 30, 31, 32, 99]), r.choice([1, 2, 12]), 2020),
                                 (5, r.choice([0, 1, 12, 13]), 2019), (r.choice([1, 31]), r.choice([1, 12]), r.choice(YEARS + BAD_YEARS))])
    stamp = day_of(r, day, month, year, form)
    if what < 0.4:
        miss = r.choice(list(MISSES))
        tag(f'3 near miss: {miss}')
        return MISSES[miss](r, stamp)
    if form[-1] == '2':
        year = 2000 + year % 100
    month = (month - 1) % 12 + 1 if form[0] == 'c' else month
    good = 1900 <= year <= 2200 and 1 <= month <= 12 and 1 <= day <= two.days_in(year, month)
    tag(f'3 form {form}, ' + ('a date' if good else 'no date'))
    if (day, month) == (29, 2):
        tag('3 29 February in ' + ('a leap year' if good else 'another year'))
    tag('3 year 2000 by two digits', good and form[-1] == '2' and year == 2000)
    for limit in (1899, 1900, 2200, 2201):
        tag(f'3 year {limit}', year == limit)
    behind = r.choice(['', '', ' ', ' 10:48', ' 99:99', ' x', '  T']) if form[0] != 'a' else r.choice(['', '', ' ', ' 10:48:10.5', 'T10:48', 'T', 'Txyz'])
    tag('3 T behind form a', behind[:1] == 'T')
    return r.choice(['', '', ' ', '   ']) + stamp + behind


def make_works(r):
    return {'works': [(some_stamp(r), spelled(r, list(two.KINDS_OF_WORK) + ['un identified'], '3 kind')) for _ in range(r.randint(0, 5))]}


# ================================================================ 4

def some_periods(r, from_, to):
    borders = [(m, d) for m, d in ((7, 1), (11, 1), (3, 1), (3, 1))]
    y = r.randint(from_, to)
    m, d = r.choice(borders)
    day = date(y + (m == 3), m, d) + timedelta(r.randint(-32, 3))
    day = max(day, date(1900, 1, 1))
    if r.random() < 0.3:                  # one period over each end of a season
        periods = []
        ends = r.choice([((y, 7, 1), (y, 11, 1)), ((y, 11, 1), (y + 1, 3, 1)), ((y + 1, 3, 1), (y + 1, 7, 1))])
        for end in ends:
            day, before, behind = date(*end), r.randint(1, 4), r.randint(1, 4)
            day -= timedelta(before)
            periods.append(((day.year, day.month, day.day), before + behind, sometimes(r, 0.1, M, r.randint(-5, 9))))
        tag('4 a period over each end of a season')
        return periods
    periods = []
    for _ in range(r.choice([0, 1, 2, 3, 5, 8])):
        length = r.choice([1, 2, 2, 2, 2, 3, 4, 14, 14, 16, 28, 30, 31, r.randint(1, 31)])
        v = r.choice([M, M, 0, r.randint(-3, 3), r.randint(-40, 40), r.randint(-40, 40), r.randint(0, 100_000), 10**9 - r.randint(0, 9)])
        if day > date(2201, 12, 31):
            break
        periods.append(((day.year, day.month, day.day), length, v))
        gap = r.choice([0, 0, 0, 1, 10, 45, 120])
        tag('4 a gap between two periods', gap and len(periods) > 1)
        tag('4 a period that begins on the day after the one before', not gap and len(periods) > 1)
        day += timedelta(length + gap)
    return periods


def make_seasons(r):
    from_ = r.choice([1900, 1900, 1903, 1904, 1999, 2019, 2019, 2020, 2099, 2199, 2200, r.randint(1900, 2200)])
    to = min(2200, from_ + r.choice([0, 0, 0, 1, 2]))
    return {'periods': some_periods(r, from_, to), 'from_': from_, 'to': to, 'put': r.choice(['start', 'days']), 'take': r.choice(['sum', 'sum', 'last']), 'gaps': r.choice(['strict', 'skip'])}


# ================================================================ 5

def make_census(r):
    la, lb = r.choice([(1_700, 3_300), (1_700, 3_300), (0, 0), (10_000, 0), (3_300, 1_700), (r.randint(0, 10_000), r.randint(0, 10_000)), (5_000, 5_000)])

    def village():
        p = r.choice([0, 1, 7, 90, 100, 1_000, 1_000, 10_000, 10**8, r.randint(1, 5_000)])
        a, b = (near(r, r.choice([limit * p // 10_000, limit * p // 10_000, p // 2, 0, p]), 0, 10**8) for limit in (la, lb))
        if p and r.random() < 0.3:
            b = near(r, p - a, 0, 10**8)
        return numbers_in(r, [p, a, b], 0.06)

    census = []
    for key in range(1, r.choice([1, 3, 5, 7, 7, 7])):
        fields = village()
        census.append((key, *fields))
        if r.random() < 0.25:             # a second line
            second = list(fields)
            if r.random() < 0.5:
                i = r.randrange(3)
                second[i] = r.choice([M, 0, near(r, second[i] if second[i] != M else 5, 0, 10**8)])
            census.append((key, *second))
    r.shuffle(census)
    rows = [r.choice([1, 2, 3, 4, 5, 6, 1, 2, 3, 4, 5, 6, 0, -1, M, 10**9]) for _ in range(r.choice([0, 1, 2, 4, 7]))]
    return {'census': sometimes(r, 0.06, ABSENT, census), 'rows': rows, 'la': la, 'lb': lb, 'need': r.choice(['both', 'one']), 'gaps': r.choice(['skip', 'skip', 'strict'])}


# ================================================================ 6

def make_marked(r):
    W = r.randint(1, 6)
    lists, marks = [], []
    for key in range(1, W + 3):
        if r.random() < 0.85:
            entries = [r.choice([11, 12, 13, 14, 15, 11, 12, 13, 0, -4, M, 99]) for _ in range(r.randint(0, 5))]
            lists.append((key, sometimes(r, 0.1, M, entries)))
            if r.random() < 0.2:
                second = r.choice([list(entries), entries[::-1], entries + [0], M, entries[:-1]])
                tag('6 two lists with the same villages in another order', second not in (M, entries) and sorted(second) == sorted(entries))
                tag('6 two lists that differ by a 0', second == entries + [0])
                lists.append((key, second))
        if r.random() < 0.8:
            marks.append((key, r.choice([0, 0, 1, M])))
            if r.random() < 0.15:
                marks.append((key, r.choice([0, 1, M])))
    r.shuffle(lists)
    r.shuffle(marks)
    villages = r.sample([11, 12, 13, 14, 15, 16, 10**9], r.randint(0, 6))
    return {'W': W, 'lists': sometimes(r, 0.05, ABSENT, lists), 'marks': sometimes(r, 0.05, ABSENT, marks), 'villages': villages, 'gaps': r.choice(['strict', 'skip'])}


# ================================================================ 7, 8, 9

def make_fish(r):
    l = r.choice([300_000, 300_000, 0, 1_000_000, r.randint(0, 1_000_000)])
    r_, z = numbers_in(r, [r.choice([near(r, l, 0, 1_000_000), near(r, l, 0, 1_000_000), 0, 1_000_000, r.randint(0, 1_000_000)]) for _ in range(2)], 0.12)
    return {'r': r_, 'z': z, 't': r.choice([-1, 0, 1, 0, 1, -1, M]), 'l': l}


def make_classes(r):
    low, high = r.choice([(330_000, 660_000), (100, 300), (5, 5), (0, 0), (0, 10**9), tuple(sorted((r.randint(0, 50), r.randint(0, 50))))])
    lines = []
    for _ in range(r.randint(0, 5)):
        name = r.choice([None, None, spelled(r, ['high', 'medium', 'low', 'no data', 'high', 'medium', 'low', 'na', 'very high'], '8 name')])
        v = r.choice([M, 0, 10**9, near(r, low, 0, 10**9), near(r, high, 0, 10**9), (low + high) // 2])
        lines.append((name, v))
    return {'lines': lines, 'use': r.choice(['name', 'number', 'either', 'either']), 'low': low, 'high': high, 'top': r.choice(['in', 'out'])}


def make_school(r):
    F = two.FARTHEST
    le, lh = r.choice([(2_000, 8_000), (2_000, 8_000), (0, 0), (F, F), (r.randint(0, 9_000), r.randint(0, 9_000))])
    e, h = (r.choice([M, near(r, limit, 0, F), near(r, limit, 0, F), near(r, limit, 0, F), 0, F, 999_000, r.randint(0, 20_000)]) for limit in (le, lh))
    return {'e': e, 'h': h, 'le': le, 'lh': lh}


# ================================================================ 10

SETTLEMENTS = ['asha', 'asha', 'asha nagar', 'asha1', 'ashab', 'aba', 'aba pura', 'zz', 'na', 'n/a', 'no data', 'nab', '10', '9',
               '\u00e5sha', '\u0906\u0936\u093e', '\uff21', '\U0001f33e', '\U0001f33e x', 'n a']


def make_records(r):
    wells = r.random() < 0.3
    records = [(spelled(r, SETTLEMENTS, '10 name'), None if wells else spelled(r, ['pond', 'pond', 'check dam', 'na', 'no data'], '10 type')) for _ in range(r.choice([0, 1, 3, 5, 8]))]
    if len(records) > 1 and r.random() < 0.6:
        settlement, kind = records[0]
        records.insert(r.randint(1, len(records)), (written(r, two.clean(settlement or '')), sometimes(r, 0.6, kind, 'pond')))
    return {'records': records}


# ================================================================ 11

def make_shares(r):
    least = r.choice([5_000, 5_000, 0, 1_000_000, 50, r.randint(0, 20_000)])
    pool = [r.choice([0, 50, 150, 200_000, 249_950, 250_000, 333_333, r.randint(0, 400_000)]) for _ in range(r.randint(1, 3))]
    shares = [r.choice(pool) for _ in range(r.choice([0, 1, 1, 2, 3, 4, 6]))]
    if shares and r.random() < 0.7:       # the last one brings the rest near a limit
        rest = r.choice([least, -least, 0, least + 50, -least - 50, 50, -50, -150]) + r.choice([-1, 0, 0, 1])
        shares[-1] = min(1_000_000, max(0, 1_000_000 - sum(shares[:-1]) - rest))
        r.shuffle(shares)
    if r.random() < 0.15:
        shares = numbers_in(r, shares, 0.4)
    return {'shares': shares, 'least': least}


# ================================================================ 12, 13, 14, 15

def make_patterns(r):
    W = r.randint(1, 6)
    lines = [(r.choice([5, 7, 9, 5, 1, 10**9]), r.choice([1, 1, 0]), [r.randint(1, W) for _ in range(r.choice([0, 1, 2, 2, 4]))]) for _ in range(r.randint(0, 6))]
    return {'W': W, 'patterns': sometimes(r, 0.06, ABSENT, lines)}


def make_households(r):
    def four():
        form = r.choice(['any', 'any', 'one', 'none', 'gaps', 'one and gaps'])
        them = {'any': [r.choice([0, 0, 1, 5, 10**7, M]) for _ in range(4)], 'one': [r.choice([1, 40]), 0, 0, 0], 'none': [0] * 4,
                'gaps': [M, r.choice([0, M]), r.choice([0, M]), 0], 'one and gaps': [1, M, r.choice([0, M]), r.choice([0, 1, 10**7])]}[form]
        r.shuffle(them)
        return them
    return {'settlements': [four() for _ in range(r.randint(0, 5))]}


ACRE = 158_080_329                        # an area just beside a half in acres comes again after so many m²
BESIDE_A_HALF = 1_935_160, 156_145_169


def make_areas(r):
    areas = []
    for _ in range(r.randint(0, 5)):
        form = r.choice(['small', 'near a half in km²', 'beside a half in acres', 'beside a half in acres', 'a field', 'any', 'missing'])
        tag(f'14 {form}')
        areas.append({'small': r.randint(0, 5), 'near a half in km²': 10_000 * r.randint(0, 10**6) + 5_000 + r.choice([-1, 0, 0, 1]), 'missing': M,
                      'beside a half in acres': r.choice(BESIDE_A_HALF) + ACRE * r.randint(0, 630), 'a field': r.randint(1, 50) * 1_000,
                      'any': r.randint(0, 10**11)}[form])
    return {'areas': areas}


def make_statuses(r):
    return {'records': [(r.choice([1, 1, 2]), r.choice([1, 2, 3, 4, 5, M]), r.choice([0, 0, 0, 1])) for _ in range(r.choice([0, 1, 3, 6, 12]))], 'with_': r.choice(['alone', 'approved', 'later'])}


# ================================================================ limits, and inputs that are refused

class Way:
    """Values of one number of the input. `put(r, case, v)` puts it in its place and may raise
    IndexError when there is none. `good` and `bad` have the values by name."""
    def __init__(self, reason, label, put, good, bad):
        self.reason, self.label, self.put, self.good, self.bad = reason, label, put, good, bad


def number(reason, label, put, low, high, missing=False):
    bad = {'one below': low - 1, 'not whole': low + HALF}
    good = {'the least': low}
    if high is not None:
        bad['one above'], good['the largest'] = high + 1, high
    (good if missing else bad)['missing'] = M
    return Way(reason, label, put, good, bad)


def argument(name, low, high):
    return number('Argument', name, lambda r, case, v: case.update({name: v}), low, high)


def word(name):
    return Way('Argument', name, lambda r, case, v: case.update({name: v}), {}, {'another word': 'other', 'capitals': 'SUM', 'empty': ''})


def in_line(name, field, low, high, missing=False, label=None):
    """A field of a random line of the list or layer `name`."""
    def put(r, case, v):
        lines = case[name]
        if lines == ABSENT or not lines:
            raise IndexError
        i = r.randrange(len(lines))
        line = list(lines[i])
        line[field] = v
        lines[i] = tuple(line)
    return number('Range', label or f'{name}, field {field + 1}', put, low, high, missing)


def watershed_key(name):
    """The key of a line of a layer by watershed, which has no largest value."""
    way = in_line(name, 0, 1, None)
    return Way('Range', f'{name}, key', way.put, {'the least': 1, '100,001': 100_001, '10^12': 10**12}, {'0': 0, 'not whole': 1 + HALF, 'missing': M})


def in_list(name, low, high, missing=False):
    def put(r, case, v):
        case[name][r.randrange(len(case[name]))] = v
    return number('Range', name, put, low, high, missing)


def in_entries(name, field, low, high_of, label):
    """An entry of the list in a field."""
    def put(r, case, v):
        lines = [line for line in lines_with_entries(case[name], field)]
        entries = r.choice(lines)[field]
        entries[r.randrange(len(entries))] = high_of(case) + 1 if v == 'above' else v
    return Way('Range', label, put, {}, {'one below': 0, 'above W': 'above', 'not whole': 1 + HALF, 'missing': M} if low else {'not whole': 11 + HALF})


def lines_with_entries(lines, field):
    return [] if lines == ABSENT else [line for line in lines if line[field] != M and line[field]]


def size(name, limit='most_lines'):
    """The limit is lowered to the size of the list, or to one less."""
    def put(r, case, v):
        n = 0 if case[name] == ABSENT else len(case[name])
        others = [len(other) for key, other in case.items() if key != name and isinstance(other, list)]
        if n == 0 or (others and max(others) > n + v):
            raise IndexError
        case[limit] = n + v
    return Way('Size', f'{name}, limit lowered', put, {'just enough': 0}, {'one too many': -1})


def text_size(name, field):
    """A text of 1,000 characters or one more."""
    def put(r, case, v):
        i = r.randrange(len(case[name]))
        line = list(case[name][i])
        filler = r.choice([' ', '-', 'x', '\u0906', '\U0001f33e'])
        line[field] = (line[field] or '')[:9] + filler * v
        line[field] = line[field][:v]
        case[name][i] = tuple(line)
    return Way('Size', f'{name}, characters of text {field + 1}', put, {'1,000': 1_000}, {'1,001': 1_001})


def entries_size(name, field, label):
    """The limit of the entries of a list in a field is lowered to its size, or to one less."""
    def put(r, case, v):
        case['most_entries'] = max(len(line[field]) for line in lines_with_entries(case[name], field)) + v
    return Way('Size', label, put, {'just enough': 0}, {'one too many': -1})


def pair(names, bad, label):
    """Two arguments at once."""
    return Way('Argument', label, lambda r, case, v: case.update(zip(names, v)), {}, bad)


def put_years(r, case, v):
    case.update(from_=v[0], to=v[1])


def put_first_day(r, case, v):
    """The first period or the last one gets a first day. The others go."""
    if not case['periods']:
        raise IndexError
    case['periods'] = [(v, *case['periods'][0][1:])]


def put_begin(r, case, v):
    """A period begins on the day after the end of the one before, plus v."""
    i = r.randrange(1, len(case['periods']))
    (y, m, d), length, _ = case['periods'][i - 1]
    day = date(y, m, d) + timedelta(length + (v if v != 'same' else -length))
    case['periods'][i] = ((day.year, day.month, day.day), 1, 0)
    case['periods'] = case['periods'][:i + 1]


def put_shares(r, case, v):
    case['shares'] = (case['shares'] * 1_001)[:v]
    if len(case['shares']) < v:
        raise IndexError


def put_twice(r, case, v):
    case['villages'].append(r.choice(case['villages']))


def put_long_periods(r, case, v):
    days = [date(1950, 1, 1) + timedelta(n) for n in range(v)]
    case['periods'] = [((day.year, day.month, day.day), 1, 1) for day in days]


F = two.FARTHEST
GOOD_DAYS = {'1 January 1900': (1900, 1, 1), '31 December 2201': (2201, 12, 31), '29 February': (2020, 2, 29)}
BAD_DAYS = {'31 December 1899': (1899, 12, 31), '1 January 2202': (2202, 1, 1), '30 February': (2020, 2, 30), '29 February': (2019, 2, 29),
            '29 February 1900': (1900, 2, 29), 'day 0': (2020, 1, 0), 'month 0': (2020, 0, 1), 'month 13': (2020, 13, 1), 'missing': None}

KINDS = [
    ('3 year and kind', make_works, two.work_years, [
        size('works'), text_size('works', 0), text_size('works', 1)]),
    ('4 season', make_seasons, two.season_sums, [
        argument('from_', 1900, 2200), argument('to', 1900, 2200), word('put'), word('take'), word('gaps'),
        Way('Argument', 'years', put_years, {'100 years': (1950, 2049), 'one year': (2200, 2200)}, {'101 years': (1950, 2050), 'from after to': (2020, 2019)}),
        size('periods', 'most_periods'), Way('Size', 'periods, 10,000', put_long_periods, {}, {'10,001': 10_001}),
        in_line('periods', 1, 1, 31, label='length'), in_line('periods', 2, -10**9, 10**9, True, label='value of a period'),
        *[Way('Range', 'first day', put_first_day, GOOD_DAYS, BAD_DAYS)] * 2,
        Way('Range', 'begin of the next period', put_begin, {'on the day after': 0}, {'on the last day': -1, 'on the same day': 'same'})]),
    ('5 two groups', make_census, two.many_of_two_groups, [
        argument('la', 0, 10_000), argument('lb', 0, 10_000), word('need'), word('gaps'), size('census'), size('rows'),
        in_line('census', 0, 1, 10**9), in_line('census', 1, 0, 10**8, True), in_line('census', 2, 0, 10**8, True), in_line('census', 3, 0, 10**8, True),
        in_list('rows', -10**9, 10**9, True)]),
    ('6 marked', make_marked, two.villages_of_marked, [
        argument('W', 1, 100_000), word('gaps'), size('lists'), size('marks'), size('villages'),
        Way('Size', 'villages, twice', put_twice, {}, {'twice': 0}), entries_size('lists', 1, 'entries of a list'),
        watershed_key('lists'), watershed_key('marks'), in_line('marks', 1, 0, 1, True), in_list('villages', 1, 10**9),
        in_entries('lists', 1, None, None, 'an entry of a list')]),
    ('7 fish', make_fish, two.good_for_fish, [
        argument('l', 0, 10**6), *[number('Range', name, lambda r, case, v, name=name: case.update({name: v}), low, high, True)
                                  for name, low, high in (('r', 0, 10**6), ('z', 0, 10**6), ('t', -1, 1))]]),
    ('8 class', make_classes, two.class_and_score, [
        word('use'), word('top'), argument('low', 0, 10**9), argument('high', 0, 10**9), pair(('low', 'high'), {'low above high': (5, 4)}, 'low and high'),
        size('lines'), text_size('lines', 0), in_line('lines', 1, 0, 10**9, True, label='v')]),
    ('9 schools', make_school, two.school_class, [
        argument('le', 0, F), argument('lh', 0, F), *[number('Range', name, lambda r, case, v, name=name: case.update({name: v}), 0, F, True) for name in 'eh']]),
    ('10 settlements', make_records, two.settlement_groups, [
        size('records'), text_size('records', 0), text_size('records', 1)]),
    ('11 shares', make_shares, two.shares_and_rest, [
        argument('least', 0, 10**6), size('shares', 'most_shares'), Way('Size', 'shares, as many as in the words', put_shares, {'1,000': 1_000}, {'1,001': 1_001}),
        in_list('shares', 0, 10**6, True)]),
    ('12 stresses', make_patterns, two.stress_patterns, [
        argument('W', 1, 100_000), size('patterns'), entries_size('patterns', 2, 'entries of a list'),
        in_line('patterns', 0, 1, 10**9), in_line('patterns', 1, 0, 1), in_entries('patterns', 2, 1, lambda case: two.R(case['W'], 1) if case['W'] > 0 else 0, 'an entry of a list')]),
    ('13 mixed', make_households, two.one_group_or_several, [
        size('settlements'), *[in_line('settlements', i, 0, 10**7, True) for i in range(4)]]),
    ('14 areas', make_areas, two.acres_and_km2, [size('areas'), in_list('areas', 0, 10**11, True)]),
    ('15 status', make_statuses, two.works_by_status, [
        word('with_'), size('records'), in_line('records', 0, 1, 2, label='side'), in_line('records', 1, 1, 5, True, label='status'), in_line('records', 2, 0, 1, label='out')]),
]
RARE = {'periods, 10,000': 0.05, ('W', 'the largest'): 0.3}      # large inputs, which are not often taken


def reasons_of(kind, ways):
    return [reason for reason in ('Argument', 'Size', 'Range') if any(way.reason == reason for way in ways)]


def reasons_in(answer, case):
    """All the reasons to refuse a case."""
    two.list_all = True
    try:
        answer(**case)
    except two.Refused as e:
        return e.args[0]
    finally:
        two.list_all = False


def plans_of(kind, ways):
    """Each reason, each pair, and all three."""
    reasons = reasons_of(kind, ways)
    return [plan for n in (1, 2, 3) for plan in combinations(reasons, n)]


def spoiled(r, kind, make, answer, ways, plan):
    """A case for which all the reasons of the plan hold, and with one reason no other."""
    for _ in range(400):
        case, labels = make(r), []
        chosen = [r.choice([way for way in ways if way.reason == reason and r.random() < RARE.get(way.label, 1)] or [ways[0]]) for reason in plan]
        r.shuffle(chosen)
        try:
            for way in chosen:
                name = r.choice(list(way.bad))
                way.put(r, case, way.bad[name])
                labels.append(f'{kind}: {way.label}, {name}')
        except (IndexError, ValueError, OverflowError, TypeError):
            continue
        holds = reasons_in(answer, case)
        if holds == list(plan):
            for label in labels:
                tag(label)
            return case
    raise AssertionError(f'{kind}: no case with {plan}')


def at_a_limit(r, kind, make, answer, ways):
    """A case that is often at a limit, and is not refused for it."""
    if r.random() < 0.35:
        way = r.choice([way for way in ways if way.good] or ways)
        name = r.choice(list(way.good))
        if r.random() < RARE.get((way.label, name), 1):
            for _ in range(20):
                case = make(r)
                try:
                    way.put(r, case, way.good[name])
                except (IndexError, ValueError, OverflowError):
                    continue
                if not reasons_in(answer, case):
                    tag(f'{kind}: {way.label}, {name}')
                    return case
    return make(r)


def with_plans(seed, count):
    """Gives (kind, case, answer, reasons that were planned)."""
    for number_ in range(count):
        for i, (kind, make, answer, ways) in enumerate(KINDS):
            r = random.Random(f'{seed} {number_} {i}')                 # no kind changes another
            plan = ()
            if number_ % 4 == 3:
                plans = plans_of(kind, ways)
                plan = plans[number_ // 4 % len(plans)]
                case = spoiled(r, kind, make, answer, ways, plan)
            else:
                case = at_a_limit(r, kind, make, answer, ways)
            try:
                got = answer(**case)
            except two.Refused as e:
                got = {'refused': str(e)}
            yield kind, case, got, plan


def cases(seed, count):
    """Gives (kind, case, answer), the same ones for the same seed."""
    for kind, case, got, _ in with_plans(seed, count):
        yield kind, case, got


def is_refused(got):
    return isinstance(got, dict) and 'refused' in got


WORDS = {'put': ('start', 'days'), 'take': ('sum', 'last'), 'gaps': ('strict', 'skip'), 'need': ('both', 'one'), 'use': ('name', 'number', 'either'),
         'top': ('in', 'out'), 'with_': ('alone', 'approved', 'later')}
SHOWN_REASONS = {two.NO_LAYER: 'no layer', two.NO_LINE: 'no line', two.DIFFER: 'differ', two.BLANK: 'blank', two.NO_ANSWER: 'no answer', two.NO_NAME: 'not in the list'}


def reasons_given(got):
    """The reasons of all missing figures in an answer."""
    if isinstance(got, dict):
        got = list(got.values())
    if isinstance(got, tuple) and len(got) == 2 and got[0] == M and got[1] in SHOWN_REASONS:
        return {got[1]}
    return set().union(*map(reasons_given, got)) if isinstance(got, (list, tuple)) else set()


POSSIBLE = {'3': (4, 6), '4': (4, 5), '5': (1, 2, 3, 4, 5), '6': (1, 2, 3, 4, 5), '7': (4,), '8': (4, 6), '9': (4,), '11': (4, 5), '12': (1,), '13': (4, 5)}


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 1200
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    answers = {kind: answer for kind, _, answer, _ in KINDS}
    answered, planned, matters, values, missing = Counter(), Counter(), Counter(), Counter(), Counter()
    kept = {kind: [] for kind in answers}
    for kind, case, got, plan in with_plans(seed, count):
        if out:
            out.write(json.dumps({'kind': kind, 'case': case, 'answer': got}, default=str) + '\n')
        planned[kind, plan] += 1
        assert is_refused(got) == bool(plan), (kind, case, got, plan)
        if plan:
            assert got['refused'] == plan[0]
            continue
        answered[kind] += 1
        values.update(f'{kind}, {name} = {case[name]}' for name in case if name in WORDS)
        missing.update(f'{kind}: {SHOWN_REASONS[reason]}' for reason in reasons_given(got))
        if len(kept[kind]) < 200:
            kept[kind].append((case, got))
    if out:
        out.close()
    seen = two.seen.copy()                # what follows runs the program again and is not counted
    arguments = []
    for kind, those in kept.items():
        for name in [name for name in those[0][0] if not name.startswith('most_')]:
            arguments.append(f'{kind}, {name}')
            for n, (case, got) in enumerate(those[:120]):
                plain = {key: v for key, v in case.items() if not key.startswith('most_')}
                for other in WORDS.get(name) or [other[name] for other, _ in those[n + 1:n + 6]]:
                    try:
                        if answers[kind](**{**plain, name: other}) != got:
                            matters[arguments[-1]] += 1
                            break
                    except two.Refused:
                        pass
    never = 0

    def show(title, names, table):
        nonlocal never
        print(title)
        for name in names:
            never += not table[name]
            print(f"{table[name]:9}  {name if isinstance(name, str) else name[0] + ': ' + ' and '.join(name[1])}" + ('' if table[name] else '   NOT REACHED'))
    for kind, _, _, ways in KINDS:        # the names that the ways can give
        for way in ways:
            named.update(f'{kind}: {way.label}, {name}' for name in [*way.good, *way.bad])
    text = (Path(__file__).resolve().parent / 'rule_2.py').read_text()
    show('Branches, ties and halves', dict.fromkeys(re.findall(r"'(\d+ [a-z4][^']+)'", text)), seen)
    show('Special inputs and limits', sorted(named, key=lambda name: (int(re.match(r'\d+', name)[0]), name)), tags)
    show('Answered', list(answers), answered)
    show('Missing figures, by reason', [f'{kind}: {SHOWN_REASONS[reason]}' for kind in answers for reason in POSSIBLE.get(kind.split()[0], ())], missing)
    show('Refused, by the reasons that hold in one input', [(kind, plan) for kind, _, _, ways in KINDS for plan in plans_of(kind, ways)], planned)
    show('Arguments with a word', [f'{kind}, {name} = {v}' for kind, those in kept.items() for name in those[0][0] if name in WORDS for v in WORDS[name]], values)
    show('Another value of the argument gives another answer, among 120 cases', arguments, matters)
    print(f'{never} names of these lists are not reached')


if __name__ == '__main__':
    main()
