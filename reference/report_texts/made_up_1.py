"""Made-up inputs for rule_1.py, with counts of what they reach.

    made_up_1.py SEED [COUNT] [FILE]

COUNT is the number of cases of each kind, one kind for each of the sections 3 to 12. FILE gets one
line of JSON for each case: the kind, the arguments by name, and the answer or {"refused": reason}.
A cell is [value, reason], in section 12 with the value [a, b] for a / b, or "M" when it is
missing. An absent list is "absent". The same seed gives the same cases.

Every fourth case is refused on purpose: the reasons of the section, one by one and in every pair,
take turns. A case of a pair is made again until both reasons hold. An argument `most_...` is a
limit of size that is lower than that of the words, and is given only where it is lowered.
"""
import copy
import json
import random
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt

import rule_1 as one

M, ABSENT = one.M, one.ABSENT
OLD = -10**12             # the mark of other rules, here a number like any other
OLD_NAME = '-1,000,000,000,000'
OPS = tuple(one.COMPARE)
GAPS, EDGES = ('strict', 'skip'), ('at_least', 'above')
tags = Counter()          # what the cases reach
named = set()             # every name that `tag` can count, also those that are not reached


def tag(name, reached=True):
    named.add(name)
    tags[name] += bool(reached)


# ================================================================ cells

def holes(r):
    """How often a cell is missing in one case: never in half of them."""
    return r.choice([0, 0, 0, 0.1, 0.3, 0.9])


def cell(r, value, p=0):
    return [M, r.randint(1, 5)] if r.random() < p else [value, 0]


def near(r, *values):
    """One of the values, one below or one above."""
    return r.choice(values) + r.choice([-1, 0, 0, 1])


def within(value, limits):
    return max(limits[0], min(limits[1], value))


# ================================================================ ways to change a case
# A way has a reason, and `set` changes a case. With `good` the case stays accepted, or else the
# reason holds. `set` gives False when it cannot.

class Range:
    """A number at its least or largest value, or one beyond."""
    def __init__(self, reason, label, limits, put):
        self.reason, self.label, self.limits, self.put = reason, label, limits, put
        self.good, self.bad = ['the least', 'the largest'], ['one below', 'one above']

    def set(self, r, case, name):
        low, high = self.limits
        return self.put(r, case, {'the least': low, 'the largest': high, 'one below': low - 1, 'one above': high + 1}[name])


class Cells:
    """A cell at the limits of its value, or one with a fault. `where` gives all lists of cells and
    the places in them that this is about."""
    def __init__(self, label, limits, where):
        self.reason, self.label, self.limits, self.where = 'Range', label, limits, where
        self.good = ['the least', 'the largest', *(f'missing, reason {n}' for n in range(1, 6)), *([OLD_NAME] if limits == one.AMOUNT else [])]
        self.bad = ['one below', 'one above', *([f'{OLD_NAME} with a reason'] if limits == one.AMOUNT else []), 'M with reason 0', 'known with a reason', 'M with reason 6', 'M with reason -1', 'known with reason 6']

    def set(self, r, case, name):
        places = [(those, i) for those, i in self.where(case) if isinstance(those, list)]
        if not places:
            return False
        those, i = r.choice(places)
        low, high = self.limits
        some = r.randint(low, high)
        those[i] = {'the least': [low, 0], 'the largest': [high, 0], 'one below': [low - 1, 0], 'one above': [high + 1, 0],
                    OLD_NAME: [OLD, 0], f'{OLD_NAME} with a reason': [OLD, r.randint(1, 5)],
                    'M with reason 0': [M, 0], 'known with a reason': [some, r.randint(1, 5)], 'M with reason 6': [M, 6],
                    'M with reason -1': [M, -1], 'known with reason 6': [some, 6]}.get(name) or [M, int(name[-1])]


class Name:
    """A name that is not one of those that the words give."""
    reason, good = 'Argument', []

    def __init__(self, name, *wrong):
        self.label, self.name, self.bad = name, name, [f'{w!r}' for w in wrong or ('', 'other')]
        self.wrong = dict(zip(self.bad, wrong or ('', 'other')))

    def set(self, r, case, name):
        case[self.name] = self.wrong[name]


class Size:
    """A list with the least or largest length, or one beyond. With `lowered` the limit is brought to
    the length of the list."""
    reason = 'Size'

    def __init__(self, label, lengths, resize=None, length=None, lowered=None):
        self.label, self.lengths, self.resize, self.length, self.lowered = label, lengths, resize, length, lowered
        self.good, self.bad = (['just enough'], ['one too many']) if lowered else (['the fewest', 'the most'] if lengths[0] < lengths[1] else [], ['one too few', 'one too many'] if lengths[0] else ['one too many'])

    def set(self, r, case, name):
        if self.lowered:
            n = self.length(case)
            if n is None or (name == 'one too many' and n == 0):
                return False
            case[self.lowered] = n if name == 'just enough' else n - 1
        else:
            low, high = self.lengths
            return self.resize(r, case, {'the fewest': low, 'the most': high, 'one too few': low - 1, 'one too many': high + 1}[name])


class Other:
    """Anything else, by a function that changes the case and gives False when it cannot."""
    good = []

    def __init__(self, reason, label, change):
        self.reason, self.label, self.change, self.bad = reason, label, change, ['']

    def set(self, r, case, name):
        return self.change(r, case)


def put(name):
    def set_it(r, case, value):
        case[name] = value
    return set_it


def fit(those, n, another):
    """Makes a list n long. `another` gives another entry."""
    while len(those) < n:
        those.append(another())
    del those[max(n, 0):]


def in_list(name):
    return lambda case: [(case[name], i) for i in range(len(case[name]))] if case[name] != ABSENT else []


def alone(*names):
    """Cells that are arguments by themselves."""
    return lambda case: [(Argument(case, name), 0) for name in names]


class Argument(list):
    """An argument of a case, seen as a list of one cell."""
    def __init__(self, case, name):
        super().__init__([case[name]])
        self.case, self.name = case, name

    def __setitem__(self, i, value):
        self.case[self.name] = value


# ================================================================ section 3

def make_group(r):
    limit = r.choice([5, 5, 0, -1, 1, 10**14, -10**14, OLD, r.randint(*one.AMOUNT)])
    p = holes(r)
    n = 128 if r.random() < 0.05 else r.choice([0, 1, 2, 3, 4, 5, 6, 8])
    members = [cell(r, within(near(r, limit) if r.random() < 0.8 else r.randint(-9, 9), one.AMOUNT), p) for _ in range(n)]
    case = {'members': members, 'op': r.choice(OPS), 'limit': limit, 'quorum': [1, 1], 'edge': r.choice(EDGES), 'gaps': r.choice(GAPS)}
    known = [v for v, reason in members if reason == 0]
    h, k = sum(one.COMPARE[case['op']](x, limit) for x in known), len(known)
    c, d = r.choice([(1, 2), (2, 5), (4, 5), (0, 1), (1, 1), (0, 1_000)])
    if k and r.random() < 0.7:            # the very share of the group, or beside it
        f = r.choice([1, 2, 3, 1_000 // k])
        c, d = within(near(r, h * f), (0, k * f)), k * f
    case['quorum'] = [c, d]
    if r.random() < 0.08:
        case['members'] = ABSENT
    return case


def look_group(case, got):
    if case['members'] == ABSENT:
        tag('3: absent')
        return
    n, k, h = (got[name][0] for name in 'nkh')
    c, d = case['quorum']
    tag('3: empty', n == 0)
    tag('3: nothing is known', n and not k)
    tag('3: some are known', 0 < k < n)
    tag('3: a share that is a half', k and (2_000_000 * h) % k == 0 and (2_000_000 * h // k) % 2)
    for edge in EDGES:
        tag(f'3: exactly the quorum, {edge}', k and h * d == c * k and case['edge'] == edge)
    tag('3: just not the quorum', k and h * d < c * k <= (h + 1) * d)
    tag('3: a quorum of 0', c == 0)
    for op in OPS:
        for way in (-1, 0, 1):
            tag(f'3: a member {("at", "one above", "one below")[way]} the limit, {op}', case['op'] == op and [case['limit'] + way, 0] in case['members'])
    tag(f'3: `limit` = {OLD_NAME}', case['limit'] == OLD)
    tag(f'3: a member and `limit` are {OLD_NAME}', case['limit'] == OLD and [OLD, 0] in case['members'])


# ================================================================ section 4

PI = one.pi_bounds(32)[0]


def make_compactness(r):
    A = r.choice([0, 1, 10**10, 10**14, r.randint(1, 10**r.randint(1, 14)), r.randint(1, 10**14), r.randint(1, 10**14)])
    k = r.choice([1, 2, 100, 113, r.randint(1, 1_000), r.randint(1, 300)])
    P = r.choice([0, isqrt(int((2 * k - 1)**2 * PI * A / 100)) + r.randint(0, 1), isqrt(int((2 * k - 1)**2 * PI * A / 100)) + r.randint(0, 1), r.randint(0, 10**10)])
    if r.random() < 0.5 and P:            # the area that is nearest to the limit
        A = within(int(100 * P**2 / PI / (2 * k - 1)**2) + r.randint(0, 1), one.AREA)
    p = r.choice([0, 0, 0, 0.5])
    return {'perimeter': cell(r, within(P, one.LENGTH), p), 'area': cell(r, A, p)}


def look_missing(section, cells):
    """Which of a few cells are missing."""
    missing = [reason != 0 for _, reason in cells.values()]
    if len(cells) < 4:
        for those in product((False, True), repeat=len(cells)):
            tag(f'{section}: missing: ' + (' and '.join(n for n, m in zip(cells, those) if m) or 'none'), missing == list(those))
    else:
        for name, m in zip(cells, missing):
            tag(f'{section}: missing: {name} alone', m and sum(missing) == 1)
        tag(f'{section}: missing: several', sum(missing) > 1)


def look_compactness(case, got):
    look_missing('4', case)
    (P, not_p), (A, not_a) = case['perimeter'], case['area']
    if not_p or not_a:
        return
    for name, holds in (('P = 0 and A = 0', P == A == 0), ('only P = 0', P == 0 < A), ('only A = 0', A == 0 < P)):
        tag('4: ' + name, holds)
    tag('4: 0 with P above 0', P and got == [0, 0])
    if A:
        k = got[0]
        for name, j in (('that is just reached', k), ('that is just not reached', k + 1)):
            border = (2 * j - 1)**2 * PI * A
            tag(f'4: a limit {name}, by less than 1 in 10^10', j and abs(border - 100 * P**2) * 10**10 < border)


# ================================================================ section 5

def make_side(r):
    x = r.choice([78 * 10**9, 0, *one.LONGITUDE, r.randint(*one.LONGITUDE)])
    y = r.choice([13 * 10**9, 0, *one.LATITUDE, r.randint(*one.LATITUDE)])
    far = r.choice([1, 1, 10**9, 10**11])
    p = r.choice([0, 0, 0, 0.3, 0.6])
    return {'centre_longitude': cell(r, x, p), 'centre_latitude': cell(r, y, p),
            'longitude': cell(r, within(x + r.choice([-far, 0, far]), one.LONGITUDE), p),
            'latitude': cell(r, within(y + r.choice([-far, 0, far]), one.LATITUDE), p), 'axis': r.choice(['centre', 'single'])}


def look_side(case, got):
    cells = {k: v for k, v in case.items() if k != 'axis'}
    look_missing('5', cells)
    if got[1]:
        return
    x = one.sign(cells['longitude'][0] - cells['centre_longitude'][0])
    y = one.sign(cells['latitude'][0] - cells['centre_latitude'][0])
    for way in one.SIDES:
        for axis in ('centre', 'single'):
            tag(f'5: {way} {axis}', (x, y) == way and case['axis'] == axis)


# ================================================================ section 6

def make_largest(r):
    least = r.choice([0, 1, 100, 100, 10**8, 10**14, r.randint(*one.AREA)])
    p = holes(r)
    areas = [cell(r, within(r.choice([near(r, least), least + r.choice([5, 5, 7]), least + 5]), one.AREA), p) for _ in range(r.randint(0, 9))]
    case = {'areas': areas, 'least': least, 'top': r.choice([0, 1, 2, 3, 5, len(areas), 10**6])}
    if r.random() < 0.08:
        case['areas'] = ABSENT
    return case


def look_largest(case, got):
    if case['areas'] == ABSENT:
        tag('6: absent')
        return
    large, top, places = got['large'][0], case['top'], got['places']
    tag('6: empty', not case['areas'])
    for name, holds in (('fewer', large < top), ('exactly', large == top), ('one more', large == top + 1), ('more', large > top + 1)):
        tag(f'6: {name} than `top` are large' if name != 'exactly' else '6: exactly `top` are large', holds)
    tag('6: `top` = 0 and some are large', top == 0 < large)
    tag('6: an area of `least`', [case['least'], 0] in case['areas'])
    tag('6: an area just below `least`', [case['least'] - 1, 0] in case['areas'])
    equal = [case['areas'].count(case['areas'][p - 1]) for p in places]
    tag('6: two chosen with the same area', 2 in equal and not got['cut'][0])
    tag('6: three or more with the same area', any(n > 2 for n in equal))
    if got['cut'][0]:
        inside = sum(case['areas'][p - 1] == case['areas'][places[-1] - 1] for p in places)
        tag('6: `cut` through two', equal[-1] == 2)
        tag('6: `cut` through three or more, one is chosen', equal[-1] > 2 and inside == 1)
        tag('6: `cut` through three or more, two or more are chosen', equal[-1] > 2 and inside > 1)


# ================================================================ section 7

def differs(p, q, on, limit):
    return one.mixes_differ(p, q, on, limit)


def make_landforms(r):
    form = r.choice(['any', 'any', 'small', 'the same', 'apart', 'near', 'near', 'near', 'zero', 'one unit'])
    on, limit = r.choice(['distance', 'divergence']), r.choice([100, 100, 0, 1, 1_000, 693, 694, 832, 833, r.randint(0, 1_000)])
    top = 10**6 if form not in ('small', 'zero') else 4
    p, q = ([r.choice([0, top, r.randint(0, top)]) if r.random() < 0.4 else r.randint(0, top) for _ in range(5)] for _ in 'pq')
    if form == 'the same':
        p = [r.randint(0, 9) for _ in range(5)]
        q = [v * r.choice([1, 2, 10**5]) for v in p] if r.random() < 0.3 else [v * 7 for v in p]
    elif form == 'one unit':
        q, i = p[:], r.randrange(5)
        q[i] = within(q[i] + r.choice([-1, 1]), one.SHARE)
    elif form == 'apart':
        p, q = [0, r.randint(1, top), 0, 0, 0], [r.randint(1, top), 0, 0, 0, 0]
    elif form == 'zero':
        for those in r.choice([[p], [q], [p, q]]):
            those[:] = [0] * 5
    elif form == 'near':                  # two neighbours of one share, with the limit between them
        q = p[:] if sum(p) else [1] * 5
        p = q[:]
        i, limit = r.randrange(5), r.choice([100, 100, 1, 10, 50, 200, 300])
        low, high = p[i], r.choice([0, top])
        if differs(p[:i] + [high] + p[i + 1:], q, on, limit) if sum(p[:i] + [high] + p[i + 1:]) else False:
            while abs(high - low) > 1:
                middle = (low + high) // 2
                if differs(p[:i] + [middle] + p[i + 1:], q, on, limit):
                    high = middle
                else:
                    low = middle
        p[i] = r.choice([low, high])
    if form == 'small':
        often = r.choice([0.3, 0.9])
        for i in range(4):
            if r.random() < often:
                p[i + 1] = p[i]
    holes_p, holes_q = r.choice([(0, 0)] * 6 + [(0.3, 0), (0, 0.3), (0.3, 0.3)])
    return {'watershed': [cell(r, v, holes_p) for v in p], 'tehsil': [cell(r, v, holes_q) for v in q], 'on': on, 'limit': limit}


def look_landforms(case, got):
    lists = case['watershed'], case['tehsil']
    missing = [one.first_missing(those) != 0 for those in lists]
    zero = [not m and sum(v for v, _ in those) == 0 for m, those in zip(missing, lists)]
    for name, state in (('missing', missing), ('of sum 0', zero)):
        for those in ([True, False], [False, True], [True, True]):
            tag(f'7: {name}: ' + ' and '.join(n for n, t in zip(('watershed', 'tehsil'), those) if t), state == those)
    tag('7: watershed of sum 0, tehsil missing', zero[0] and missing[1])
    for list_got in (got['watershed'], got['tehsil']):
        for n in range(1, 6):
            tag(f'7: {n} are the largest', list_got['equal'] == [n, 0])
    if got['differ'][1]:
        return
    p, q = ([v for v, _ in those] for those in lists)
    S, T = sum(p), sum(q)
    same = all(a * T == b * S for a, b in zip(p, q))
    tag('7: the same mix, `limit` = 0', same and case['limit'] == 0)
    tag('7: the same mix, `limit` above 0', same and case['limit'])
    tag('7: the same mix from other shares', same and p != q)
    tag('7: another mix, `limit` = 0', not same and case['limit'] == 0)
    tag('7: nothing in common', not any(a and b for a, b in zip(p, q)))
    tag('7: a landform that only one has', any((a == 0) != (b == 0) for a, b in zip(p, q)))
    if case['limit']:
        t = Fraction(case['limit'], 1_000)
        border = t**2 if case['on'] == 'distance' else t
        D = one.divergence_bounds(p, q, 64)[0]
        for on in ('distance', 'divergence'):
            for way in (0, 1):
                tag(f'7: {on}, {"above" if way else "below"} the limit by less than 1 in 10^4', case['on'] == on and got['differ'][0] == way and abs(D - border) * 10**4 < border)
        tag('7: the bounds are widened', one.divergence_bounds(p, q, 16)[0] <= border < one.divergence_bounds(p, q, 16)[1])
        tag('7: the answer depends on `on`', got['differ'][0] != differs(p, q, 'divergence' if case['on'] == 'distance' else 'distance', case['limit']))


# ================================================================ section 8

def make_parts(r):
    n, p = r.choice([1, 2, 3, 3, 4, 6]), holes(r)
    top = r.choice([1, 9, 9, 200, 10**14])
    areas = [r.randint(0, top) for _ in range(n)]
    s = sum(areas)
    T = r.choice([near(r, s), near(r, s), 0, 2 * s, 128, 3 * s + 1, r.randint(0, top)])
    q = r.choice([p, 0, 0.5 if p else 0])
    return {'parts': [cell(r, v, p) for v in areas], 'whole': cell(r, within(T, one.AREA), q), 'op': r.choice(OPS), 'limit': within(r.choice([near(r, s), near(r, s), near(r, s), 20, 0, 10**16]), (0, 10**16))}


def resize_parts(r, case, n):
    fit(case['parts'], n, lambda: [r.randint(0, 9), 0])


def look_parts(case, got):
    missing, no_whole = [reason != 0 for _, reason in case['parts']], case['whole'][1] != 0
    tag('8: some parts missing, whole known', any(missing) and not all(missing) and not no_whole)
    tag('8: whole missing, parts known', no_whole and not any(missing))
    tag('8: some parts and the whole missing', no_whole and any(missing) and not all(missing))
    if any(missing):
        return
    s, T = got['sum'][0], case['whole'][0]
    for op in OPS:
        for way in (-1, 0, 1):
            tag(f'8: the sum {("at", "one above", "one below")[way]} the limit, {op}', case['op'] == op and s == case['limit'] + way)
    if no_whole:
        return
    for name, holds in (('one above the whole', s == T + 1), ('the whole', s == T > 0), ('one below the whole', s == T - 1), ('more than twice the whole', s > 2 * T > 0)):
        tag('8: the sum is ' + name, holds)
    tag('8: whole 0, sum 0', T == s == 0)
    tag('8: whole 0, sum above 0', T == 0 < s)
    if T:
        tag('8: a share that is a half', any(Fraction(1_000_000 * v, T).denominator == 2 for v, _ in case['parts']))
        tag('8: the shares do not add up to that of the sum', sum(v for v, _ in got['shares']) != got['share_of_sum'][0])


# ================================================================ section 9

def make_drought(r):
    form = r.choice(['small', 'small', 'small', 'large', 'even', 'half', 'half', 'exactly OLD', 'exactly OLD', 'near OLD', 'other sign', 'contrast', 'contrast'])
    weeks, p, q = r.choice([5, 5, 5, 0, 100]), holes(r), r.choice([0, 0, 0, 0, 0.2])
    lines = []
    for _ in range(r.choice([0, 1, 2, 2, 3, 3, 4, 6])):
        together = within(r.choice([near(r, weeks), near(r, weeks), 0, 8]), (0, 200))
        moderate = r.randint(max(0, together - 100), min(100, together))
        a = {'small': r.randint(-3, 9), 'large': r.randint(-10**14, 10**14), 'even': r.choice([100, 200, 400]), 'half': r.choice([100, 200]), 'exactly OLD': OLD + r.choice([-1, 0, 1]),
             'near OLD': 3 * OLD + r.randint(-2, 2), 'other sign': r.choice([-5, 0]),
             'contrast': r.randint(0, 1) if together > weeks else r.randint(200, 203)}[form]
        b = r.choice([a // 2, a // 2, a // 4, 0, a, a + 1, r.randint(-5, 9)]) if form != 'half' else a // 2
        lines.append([cell(r, moderate, q), cell(r, together - moderate, q), cell(r, a, p), cell(r, within(b, one.AMOUNT), p)])
    case = {'lines': lines, 'weeks': weeks, 'edge': r.choice(EDGES), 'gaps': r.choice(GAPS), 'limit': r.choice([0, 1, 200, 10**14]), 'ratio': r.choice(['sums', 'years']), 'on': r.choice(['percent', 'amount'])}
    if r.random() < 0.7:                  # the limit at the contrast, when that is a whole number
        less = one.drought_years(**{**case, 'gaps': 'skip'})['less']
        if less[1] == 0:
            case['limit'] = within(r.choice([less[0], near(r, less[0])]), (0, 10**14))
    return case


def resize_lines(r, case, n):
    fit(case['lines'], n, lambda: [[r.randint(0, 5), 0], [r.randint(0, 5), 0], [r.randint(1, 9), 0], [r.randint(0, 9), 0]])


def years_of(name, places):
    return lambda case: [(line, i) for line in case['lines'] for i in places]


def look_drought(case, got):
    tag('9: no year at all', not case['lines'])
    tag('9: every year in no group', case['lines'] and got['apart'] == len(case['lines']))
    known = [line for line in case['lines'] if not one.first_missing(line[:2])]
    for way in (-1, 0, 1):
        for edge in EDGES:
            tag(f'9: weeks {("at", "one above", "one below")[way]} the limit, {edge}', case['edge'] == edge and any(m[0] + s[0] == case['weeks'] + way for m, s, _, _ in known))
    tag('9: only the moderate weeks are missing', any(m[1] and not s[1] for m, s, _, _ in case['lines']))
    tag('9: only the severe weeks are missing', any(s[1] and not m[1] for m, s, _, _ in case['lines']))
    tag('9: both numbers of weeks are missing', any(s[1] and m[1] for m, s, _, _ in case['lines']))
    tag('9: weeks are missing, strict', got['apart'] and case['gaps'] == 'strict')
    tag('9: weeks are missing, skip', got['apart'] and case['gaps'] == 'skip')
    for group in ('drought', 'other'):
        g = got[group]
        tag(f'9: no {group} year among others', g['years'] == 0 < len(known))
        for s in (-1, 0, 1):
            tag(f'9: sign {s}, {group}', g['sign'][:2] == [s, 0])
        tag('9: a mean that is rounded to 0 has a sign', g['mean_a'][:2] == [0, 0] and g['sign'][0])
        tag('9: a mean of `b` without one of `a`', g['mean_a'][1] and not g['mean_b'][1])
        tag('9: a mean of `a` and of `b` without a part', not g['mean_a'][1] and not g['mean_b'][1] and g['part'][1])
        tag('9: some years are used, not all', 0 < g['part'][2] < g['years'] and not g['part'][1])
        tag('9: no year is left', case['gaps'] == 'skip' and g['years'] and not g['part'][2] and not got['apart'])
        tag('9: a mean that is a half', g['mean_a'][1] == 0 and g['mean_a'][2] == 2 and sum(a[0] for (m, s, a, b) in known if a[1] == 0) % 2)
    apart = [got[group]['mean_a'] for group in ('drought', 'other')]
    for name, state in (('the drought years', [True, False]), ('the other years', [False, True]), ('both', [True, True])):
        tag('9: no mean of ' + name, [bool(m[1]) for m in apart] == state)
    tag('9: two means with different reasons', apart[0][1] and apart[1][1] and apart[0][1] != apart[1][1])
    if not apart[0][1] and not apart[1][1]:
        tag('9: `less` but no percent', got['percent'][1])
        tag('9: `less` below 0', got['less'][0] < 0)
        whole = got['less'][0]
        exact = all(m[2] == 1 for m in apart)
        for way in (-1, 0, 1):
            tag(f'9: contrast {("at", "one above", "one below")[way]} `limit`', exact and whole == case['limit'] + way)
        tag('9: `less` is rounded to `limit`, and it is strong', whole == case['limit'] and got['strong'][0])
        tag('9: `less` is rounded to `limit`, and it is not strong', whole == case['limit'] and not got['strong'][0] and not exact)
    for on in ('percent', 'amount'):
        for s in (-1, 0, 1):
            tag(f'9: harder {s}, {on}', case['on'] == on and got['harder'] == [s, 0])
    figures = [got[g][name] for g in ('drought', 'other') for name in ('mean_a', 'mean_b', 'part', 'drop')] + [got[name] for name in ('less', 'percent')]
    tag(f'9: an answer of {OLD_NAME}', any(f[:2] == [OLD, 0] for f in figures))
    for group in ('drought', 'other'):
        g = got[group]
        if case['ratio'] == 'years' and not g['part'][1]:
            tag('9: with `years`, and a year without `a` above 0', any(a[0] <= 0 for m, s, a, b in known if not a[1] and not b[1]) and g['part'][2] > 1)


# ================================================================ section 10

def make_groundwater(r):
    p = r.choice([0, 0, 0, 0.3])
    return {'balance': cell(r, r.choice([0, 0, 1, -1, 1, -1, 10**14, -10**14, 5]), p), 'trend': cell(r, r.randint(-1, 1), p), 'aquifer': cell(r, r.choice([0, 1, 1]), p), 'stage': cell(r, r.randint(0, 4), p),
            'zero': r.choice(['plus', 'own']), 'flat': r.choice(['falling', 'own'])}


def look_groundwater(case, got):
    look_missing('10, state', {name: case[name] for name in ('balance', 'trend')})
    look_missing('10, extraction', {name: case[name] for name in ('aquifer', 'stage')})
    if not got['state'][1]:
        for zero, flat, b, t in product(('plus', 'own'), ('falling', 'own'), (1, 0, -1), (1, 0, -1)):
            tag(f'10: {zero}, {flat}, balance {b}, trend {t}', (case['zero'], case['flat'], one.sign(case['balance'][0]), case['trend'][0]) == (zero, flat, b, t))
    for a, s in product((0, 1), range(5)):
        tag(f'10: aquifer {a}, stage {s}', case['aquifer'] == [a, 0] and case['stage'] == [s, 0])
    tag('10: hard rock with a missing stage', case['aquifer'] == [0, 0] and case['stage'][1])


# ================================================================ section 11

def make_latest(r):
    W, F, Y = r.choice([1, 1, 2, 3]), r.choice([1, 2, 2, 3, 4]), r.choice([1, 2, 3, 4])
    p, zeros = r.choice([0, 0.2, 0.5, 0.8]), r.choice([0.2, 0.5, 0.8])
    values = r.choice([[1, 2, 30, -4], [1, 2, 30, -4], [OLD // 2], [OLD, OLD // 2, 2 * OLD, -OLD, OLD - 1], [10**14, -10**14]])
    cells = [[[cell(r, 0 if r.random() < zeros else r.choice(values), p) for _ in range(Y)] for _ in range(F)] for _ in range(W)]
    for f in range(F):
        blank = r.random()
        for columns in cells:
            if blank < 0.12:              # a column that no watershed has
                columns[f] = [[M, 1] for _ in range(Y)]
            elif blank < 0.3:             # nothing in the last years
                columns[f][Y // 2:] = [[M, r.randint(1, 5)] for _ in columns[f][Y // 2:]]
            elif blank < 0.36:
                columns[f] = [[0, 0] for _ in range(Y)]
    sums = [r.sample(range(1, F + 1), r.randint(1, F)) for _ in range(r.randint(0, 3))]
    return {'cells': cells, 'w': r.randint(1, W), 'filled': r.choice(['nonzero', 'known']), 'years': r.choice(['own', 'common']), 'sums': sums}


def resize_columns(r, case, n):
    for columns in case['cells']:
        fit(columns, n, lambda: [[r.randint(0, 2), 0] for _ in case['cells'][0][0]])
    case['sums'] = [[f for f in those if f <= n] for those in case['sums']]
    case['sums'] = [those for those in case['sums'] if those]


def resize_years(r, case, n):
    for columns in case['cells']:
        for column in columns:
            fit(column, n, lambda: [r.randint(0, 2), 0])


def resize_sums(r, case, n):
    fit(case['sums'], n, lambda: [r.randint(1, len(case['cells'][0]))])


def set_w(r, case, end):
    case['w'] = end if end < 2 else len(case['cells']) + end - 2


def set_column(r, case, end):
    """`end` is 0 or 1 at the low side, and 2 or 3 for the last column or one beyond."""
    case['sums'] = case['sums'] or [[1]]
    r.choice(case['sums'])[:] = [end if end < 2 else len(case['cells'][0]) + end - 2]


def twice(r, case):
    if not case['sums']:
        return False
    those = r.choice(case['sums'])
    if not those:
        return False
    those.append(r.choice(those))


def empty_sum(r, case):
    case['sums'].insert(r.randint(0, len(case['sums'])), [])


def no_watershed(r, case):
    case.update(cells=[], w=r.choice([0, 1]), sums=[])


def look_latest(case, got):
    cells, years = case['cells'], got['years']
    tag('11: two columns with different years', len(set(years)) > 1)
    tag('11: a common year, some column has a later one', case['years'] == 'common' and years[0] and one.latest_year(**{**case, 'years': 'own'})['years'] != years)
    for name in ('own', 'common'):
        tag(f'11: no year, {name}', case['years'] == name and 0 in years)
        for reason in (1, 5):
            tag(f'11: no year, {name}, reason {reason}', case['years'] == name and any(y == 0 and f[1] == reason for y, f in zip(years, got['figures'])))
    for f, y in enumerate(years):
        if y:
            tag('11: the column is filled by another watershed only', got['figures'][f][1] or (case['filled'] == 'nonzero' and got['figures'][f][0] == 0))
            tag('11: the cell of the watershed is missing', got['figures'][f][1])
            tag('11: the cell of the watershed is 0 with `nonzero`', case['filled'] == 'nonzero' and got['figures'][f] == [0, 0])
        tag('11: a year with only 0 is passed over', case['filled'] == 'nonzero' and any(columns[f][k] == [0, 0] for columns in cells for k in range(y, len(columns[f]))))
        tag('11: the year has only 0 as known values', case['filled'] == 'known' and y and all(columns[f][y - 1][0] in (0, M) for columns in cells))
    for columns, s in zip(case['sums'], got['sums']):
        reasons = [got['figures'][f - 1][1] for f in columns]
        tag('11: a sum of several known figures', len(columns) > 1 and not any(reasons))
        tag('11: a sum with some figures missing', any(reasons) and not all(reasons))
        tag('11: a sum with several reasons', len(set(reasons) - {0}) > 1)
        tag('11: a sum with "no answer" before another reason', s[1] == 5 and set(reasons) - {0, 5})
        tag('11: a sum in another order than the columns', columns != sorted(columns))
        tag(f'11: a sum of {OLD_NAME}', s == [OLD, 0])


# ================================================================ section 12

def fraction(r, value):
    """[a, b], often not in lowest terms."""
    value = Fraction(value)
    f = r.choice([1, 1, 1, 2, 3, 100])
    return [value.numerator * f, value.denominator * f]


def pair_cell(r, value, p):
    return [M, r.randint(1, 5)] if r.random() < p else [fraction(r, value), 0]


STEP = Fraction(1, 10**300)


def make_patterns(r):
    p = r.choice([0, 0.2, 0.4, 0.4, 0.7])
    if r.random() < 0.25:
        hectare = r.choice([1, 10**8])
        table, kinds = one.published_table(hectare), list(one.PUBLISHED_KINDS)
        units = [1] * 6 + [hectare] * 3 + [1] * 4
        limits = [Fraction(*limit) for pattern in table for _, _, limit in pattern['conditions']]
        steps = [1, 1, 1, Fraction(1, 7), Fraction(1, 1_000), 1] + [1 if hectare > 1 else Fraction(1, 100)] * 3 + [1] * 4
    else:
        F = r.choice([1, 2, 2, 3, 5])
        kinds = [r.choice(['one', 'one', 'any']) for _ in range(F)]
        limits = [r.choice([Fraction(0), Fraction(1, 2), Fraction(5), Fraction(-7, 3), Fraction(OLD), 1 - STEP]) for _ in range(F)]
        steps = [STEP if limit == 1 - STEP else r.choice([1, Fraction(1, 6)]) for limit in limits]
        table = []
        for _ in range(r.choice([0, 1, 1, 2, 3])):
            conditions = []
            for _ in range(r.choice([1, 2, 2, 2, 3, 4])):
                f = r.randrange(F)
                conditions.append([f + 1, r.choice(OPS), fraction(r, limits[f])])
            table.append({'counted': r.randint(0, 1), 'conditions': conditions})
            if r.random() < 0.15:
                conditions.append(copy.deepcopy(r.choice(conditions)))
        if table and r.random() < 0.15:
            table.append(copy.deepcopy(table[0]))

    def value(f):
        return limits[f] + r.choice([-1, 0, 1]) * steps[f]

    def entry(f):
        if kinds[f] == 'one':
            return pair_cell(r, value(f), p)
        if r.random() < p / 2:
            return r.randint(1, 5)
        return [pair_cell(r, value(f), p) for _ in range(r.choice([0, 1, 1, 2, 2, 3]))]

    return {'kinds': kinds, 'watersheds': [[entry(f) for f in range(len(kinds))] for _ in range(r.choice([0, 1, 1, 1, 2]))], 'table': table, 'unknown': r.choice(['open', 'open', 'fails'])}


def a_condition(change):
    """A change of one condition of the table, which gets one when it has none."""
    def set_it(r, case, value=None):
        if not case['table']:
            case['table'].append({'counted': 1, 'conditions': [[1, '=', [1, 1]]]})
        some = [pattern for pattern in case['table'] if pattern['conditions']]
        if not some:
            return False
        return change(r.choice(r.choice(some)['conditions']), value, case)
    return set_it


def set_number(condition, end, case):
    condition[0] = end if end < 2 else len(case['kinds']) + end - 2


def set_op(condition, _value, _case):
    condition[1] = '=='


def set_top(condition, value, _case):
    condition[2][0] = value


def set_bottom(condition, value, _case):
    condition[2][1] = value


def places_of_cells(case):
    """Where the cells of all figures are: a list and a place in it."""
    places = []
    for figures in case['watersheds']:
        for f, kind in enumerate(case['kinds']):
            if kind == 'one':
                places.append((figures, f))
            elif kind == 'any' and isinstance(figures[f], list):
                places += [(figures[f], i) for i in range(len(figures[f]))]
    return places


def a_known(change):
    """A change of the value of a known cell."""
    def set_it(r, case, value):
        known = [those[i] for those, i in places_of_cells(case) if those[i][1] == 0]
        if not known:
            return False
        change(r.choice(known), value)
    return set_it


def set_a(there, value):
    there[0][0] = value


def set_b(there, value):
    there[0][1] = value


def bad_cell(value):
    def change(r, case):
        places = places_of_cells(case)
        if not places:
            return False
        those, i = r.choice(places)
        those[i] = copy.deepcopy(value)
    return change


def bad_absent(reason):
    def change(r, case):
        places = [(figures, f) for figures in case['watersheds'] for f, kind in enumerate(case['kinds']) if kind == 'any']
        if not places:
            return False
        figures, f = r.choice(places)
        figures[f] = reason
    return change


def set_absent(r, case, reason):
    return bad_absent(reason)(r, case)


def set_counted(r, case, value):
    if not case['table']:
        return False
    r.choice(case['table'])['counted'] = value


def bad_kind(r, case):
    if not case['kinds']:
        return False
    case['kinds'][r.randrange(len(case['kinds']))] = 'all'


def resize_figures(r, case, n):
    fit(case['kinds'], n, lambda: 'one') if n else case.update(kinds=[], table=[])
    for figures in case['watersheds']:
        while len(figures) < n:
            figures.append([[1, 1], 0] if case['kinds'][len(figures)] == 'one' else [])
        del figures[n:]


def resize_table(r, case, n):
    fit(case['table'], n, lambda: {'counted': r.randint(0, 1), 'conditions': [[1, r.choice(OPS), [1, 1]]]})


def resize_conditions(r, case, n):
    if not case['table']:
        return False
    fit(r.choice(case['table'])['conditions'], n, lambda: [1, r.choice(OPS), [1, 1]])


def longest(case):
    return max((len(there) for figures in case['watersheds'] for there, kind in zip(figures, case['kinds']) if kind == 'any' and isinstance(there, list)), default=None)


def look_patterns(case, got):
    kinds, table = case['kinds'], case['table']
    tag('12: the published table', len(table) == 8)
    tag('12: no watershed', not case['watersheds'])
    tag('12: no pattern', not table)
    tag('12: a condition twice in a pattern', any(c in p['conditions'][:i] for p in table for i, c in enumerate(p['conditions'])))
    tag('12: a pattern twice in the table', any(p in table[:i] for i, p in enumerate(table)))
    for figures, answer in zip(case['watersheds'], got):
        tag('12: an intensity with unknown patterns beside it', answer['intensity'] and answer['unknown'])
        tag('12: an unknown pattern that is not counted', any(p['counted'] == 0 and s[1] for p, s in zip(table, answer['patterns'])))
        for pattern, state, holding in zip(table, answer['patterns'], answer['holding']):
            single = []
            for number, op, limit in pattern['conditions']:
                there, kind = figures[number - 1], kinds[number - 1]
                values = [there] if kind == 'one' else there if isinstance(there, list) else []
                known = [Fraction(*v) for v, reason in values if not reason]
                l = Fraction(*limit)
                for name, holds in (('below', lambda v: v < l), ('at', lambda v: v == l), ('above', lambda v: v > l)):
                    tag(f'12: a value {name} the limit, {op}', kind == 'one' and any(map(holds, known)))
                tag(f'12: a value and its limit are {OLD_NAME}', l == OLD and OLD in known)
                tag('12: equal and written in another way', any(not reason and Fraction(*v) == l and v != limit for v, reason in values))
                true = any(one.COMPARE[op](v, l) for v in known)
                missing = there if isinstance(there, int) else one.first_missing(values)
                single.append('holds' if true else 'unknown' if missing else 'fails')
                if kind == 'any':
                    for name, holds in (('absent', isinstance(there, int)), ('empty', there == []), ('one makes it true, another is missing', true and missing), ('none makes it true, one is missing', values and not true and missing and known), ('all missing', values and not known), ('all known and false', known and not true and not missing), ('all known, some true', true and not missing and not all(one.COMPARE[op](v, l) for v in known))):
                        tag('12: `any`: ' + name, holds)
            for pair in product(('holds', 'fails', 'unknown'), repeat=2):
                for unknown in ('open', 'fails'):
                    tag(f'12: {" and ".join(pair)}, {unknown}', tuple(single) == pair and case['unknown'] == unknown)
            tag('12: three or more conditions, two reasons', len(single) > 2 and state[1] and single.count('unknown') > 1)


# ================================================================ kinds: how to make, to answer and to change a case

def cells_of(name, limits, *places):
    return Cells(name, limits, alone(*places) if places else in_list(name))


class Ends(Range):
    """As Range, for numbers whose largest value depends on the case: the ends are 1 and 2, and
    `put` makes the number from them."""
    def __init__(self, reason, label, set_it):
        super().__init__(reason, label, (1, 2), set_it)


KINDS = [
    ('3 group', make_group, one.group_share, 'Argument, Size, Range', [
        Name('op', '==', 'other'), Name('edge'), Name('gaps'), Range('Argument', 'limit', one.AMOUNT, put('limit')),
        Range('Argument', 'c', (0, 1_000), lambda r, case, v: case.update(quorum=[v, 1_000])), Range('Argument', 'd', (1, 1_000), lambda r, case, v: case.update(quorum=[0, v])),
        Other('Argument', 'quorum above 1 by one part', lambda r, case: case['quorum'].__setitem__(0, case['quorum'][1] + 1)), Other('Argument', '`limit` beside an absent list', lambda r, case: case.update(members=ABSENT, limit=10**14 + 1)),
        Size('members', (0, 10_000_000), length=lambda case: None if case['members'] == ABSENT else len(case['members']), lowered='most_members'), cells_of('members', one.AMOUNT)]),
    ('4 compactness', make_compactness, one.compactness, 'Range', [cells_of('perimeter', one.LENGTH, 'perimeter'), cells_of('area', one.AREA, 'area')]),
    ('5 side', make_side, one.side_of_centre, 'Argument, Range', [Name('axis'), cells_of('longitudes', one.LONGITUDE, 'centre_longitude', 'longitude'), cells_of('latitudes', one.LATITUDE, 'centre_latitude', 'latitude')]),
    ('6 largest', make_largest, one.largest_features, 'Argument, Size, Range', [
        Range('Argument', 'least', one.AREA, put('least')), Range('Argument', 'top', (0, 1_000_000), put('top')),
        Size('areas', (0, 1_000_000), length=lambda case: None if case['areas'] == ABSENT else len(case['areas']), lowered='most_features'), cells_of('areas', one.AREA)]),
    ('7 landforms', make_landforms, one.landforms, 'Argument, Size, Range', [
        Name('on'), Range('Argument', 'limit', (0, 1_000), put('limit')),
        *[Size(name, (5, 5), resize=lambda r, case, n, name=name: fit(case[name], n, lambda: [1, 0])) for name in ('watershed', 'tehsil')],
        cells_of('watershed', one.SHARE), cells_of('tehsil', one.SHARE)]),
    ('8 parts', make_parts, one.parts_and_rest, 'Argument, Size, Range', [
        Name('op', '==', 'other'), Range('Argument', 'limit', (0, 10**16), put('limit')), Size('parts', (1, 100), resize=resize_parts), cells_of('parts', one.AREA), cells_of('whole', one.AREA, 'whole')]),
    ('9 drought', make_drought, one.drought_years, 'Argument, Size, Range', [
        Range('Argument', 'weeks', one.WEEKS, put('weeks')), Range('Argument', 'limit', (0, 10**14), put('limit')), *map(Name, ('edge', 'gaps', 'ratio', 'on')),
        Size('lines', (0, 200), resize=resize_lines), Cells('weeks of a year', one.WEEKS, years_of('lines', (0, 1))), Cells('a and b', one.AMOUNT, years_of('lines', (2, 3)))]),
    ('10 groundwater', make_groundwater, one.groundwater, 'Argument, Range', [
        Name('zero', '', 'falling'), Name('flat', '', 'plus'), cells_of('balance', one.AMOUNT, 'balance'), cells_of('trend', (-1, 1), 'trend'), cells_of('aquifer', (0, 1), 'aquifer'), cells_of('stage', (0, 4), 'stage')]),
    ('11 latest', make_latest, one.latest_year, 'Argument, Size, Range', [
        Name('filled'), Name('years'), Ends('Argument', 'w', set_w), Ends('Argument', 'a column of a sum', set_column), Other('Argument', 'a column twice in a sum', twice), Other('Argument', 'no watershed', no_watershed),
        Size('columns', (1, 20), resize=resize_columns), Size('years', (1, 100), resize=resize_years), Size('sums', (0, 20), resize=resize_sums), Other('Size', 'a sum without a column', empty_sum),
        Size('watersheds', (1, 100_000), length=lambda case: len(case['cells']), lowered='most_watersheds'),
        Cells('cells', one.AMOUNT, lambda case: [(column, y) for columns in case['cells'] for column in columns for y in range(len(column))])]),
    ('12 patterns', make_patterns, one.patterns, 'Argument, Size, Range', [
        Name('unknown'), Other('Argument', 'kinds', bad_kind), Range('Argument', 'counted', (0, 1), set_counted), Ends('Argument', 'number of a figure', a_condition(set_number)), Other('Argument', 'op', a_condition(set_op)),
        Range('Argument', 'limit, a', (-one.FAR, one.FAR), a_condition(set_top)), Range('Argument', 'limit, b', (1, one.FAR), a_condition(set_bottom)),
        Size('figures', (1, 1_000), resize=resize_figures), Size('patterns', (0, 100), resize=resize_table), Size('conditions', (1, 20), resize=resize_conditions),
        Size('watersheds', (0, 100_000), length=lambda case: len(case['watersheds']), lowered='most_watersheds'), Size('figures, lowered', (1, 1_000), length=lambda case: len(case['kinds']), lowered='most_figures'), Size('cells of `any`', (0, 10_000), length=longest, lowered='most_cells'),
        Range('Range', 'reason of an absent list', (1, 5), set_absent), Range('Range', 'value, a', (-one.FAR, one.FAR), a_known(set_a)), Range('Range', 'value, b', (1, one.FAR), a_known(set_b)),
        *[Other('Range', name, bad_cell(value)) for name, value in (('M with reason 0', [M, 0]), (f'{OLD_NAME} with a reason', [[OLD, 1], 4]), ('known with a reason', [[1, 2], 4]), ('M with reason 6', [M, 6]), ('M with reason -1', [M, -1]))]]),
]
LOOK = dict(zip((kind for kind, *_ in KINDS), (look_group, look_compactness, look_side, look_largest, look_landforms, look_parts, look_drought, look_groundwater, look_latest, look_patterns)))
MARKS = {'op': OPS, 'edge': EDGES, 'gaps': GAPS, 'axis': ('centre', 'single'), 'on': ('distance', 'divergence', 'percent', 'amount'), 'ratio': ('sums', 'years'), 'zero': ('plus', 'own'), 'flat': ('falling', 'own'),
         'filled': ('nonzero', 'known'), 'years': ('own', 'common'), 'unknown': ('open', 'fails')}


def reasons_that_hold(answer, case):
    """All reasons to refuse a case, and not only the first."""
    held, usual = set(), one.refuse_first

    def listen(*reasons):
        held.update(name for name, holds in reasons if holds())
        raise one.Refused('listened')
    one.refuse_first = listen
    try:
        answer(**case)
    except one.Refused:
        pass
    finally:
        one.refuse_first = usual
    return held


MOST_TRIES = 2_000


def spoiled(r, make, answer, ways, plan):
    """A case for which every reason of the plan holds, and no other. Gives the names of the faults too."""
    for _ in range(MOST_TRIES):
        case, done = make(r), []
        for reason in sorted(plan, key=('Size', 'Argument', 'Range').index):
            way = r.choice([way for way in ways if way.reason == reason])
            name = r.choice(way.bad)
            if way.set(r, case, name) is not False:
                done.append(f'{way.label}: {name}')
        if len(done) == len(plan) and reasons_that_hold(answer, case) == set(plan):
            return case, done
    raise RuntimeError(f'no case with {plan}')


def at_a_limit(r, make, answer, ways):
    """An accepted case, sometimes with a number at an end of its range."""
    for _ in range(MOST_TRIES):
        case, done = make(r), []
        if r.random() < 0.5:
            way = r.choice([way for way in ways if way.good])
            name = r.choice(way.good)
            before = copy.deepcopy(case)
            way.set(r, case, name)
            if case != before:
                done.append(f'{way.label}: {name}')
        if not reasons_that_hold(answer, case):
            return case, done
    raise RuntimeError('no accepted case')


def with_plans(seed, count):
    """Gives (kind, case, answer, reasons that were planned, names of the limits and faults)."""
    for number in range(count):
        for i, (kind, make, answer, reasons, ways) in enumerate(KINDS):
            r = random.Random(f'{seed} {number} {i}')                  # no kind changes another
            reasons, plan = reasons.split(', '), ()
            if number % 4 == 3:
                plans = [(reason,) for reason in reasons] + list(combinations(reasons, 2)) + ([tuple(reasons)] if len(reasons) == 3 else [])
                plan = plans[number // 4 % len(plans)]
                case, done = spoiled(r, make, answer, ways, plan)
            else:
                case, done = at_a_limit(r, make, answer, ways)
            case = copy.deepcopy(case)
            try:
                got = answer(**case)
            except one.Refused as e:
                got = {'refused': e.reason}
            yield kind, case, got, plan, done


def cases(seed, count):
    """Gives (kind, case, answer), the same ones for the same seed."""
    for kind, case, got, _, _ in with_plans(seed, count):
        yield kind, case, got


def another_answer(answer, case, got, name, others):
    """Whether another accepted value of one argument gives another answer."""
    for other in others:
        if other != case[name]:
            try:
                if answer(**{**case, name: other}) != got:
                    return True
            except (one.Refused, ValueError):
                pass
    return False


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 1200
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    answers = {kind: answer for kind, _, answer, _, _ in KINDS}
    answered, first_reason, planned, matters, limits = Counter(), Counter(), Counter(), Counter(), Counter()
    kept = {kind: [] for kind in answers}
    for kind, case, got, plan, done in with_plans(seed, count):
        if out:
            out.write(json.dumps({'kind': kind, 'case': case, 'answer': got}, ensure_ascii=False) + '\n')
        limits.update((kind, name) for name in done)
        planned[kind, plan] += 1
        if 'refused' in got:
            first_reason[kind, got['refused']] += 1
        else:
            answered[kind] += 1
            LOOK[kind](case, got)
            kept[kind].append((case, got))
    if out:
        out.close()
    arguments = []
    for kind, those in kept.items():
        for name in [name for name in those[0][0] if not name.startswith('most_') and name != 'kinds']:      # kinds go with the watersheds
            arguments.append((kind, name))
            for n, (case, got) in enumerate(those[:150]):
                others = MARKS.get(name) or [other[name] for other, _ in those[n + 1:n + 9]]
                if kind == '11 latest' and name == 'w':
                    others = range(1, len(case['cells']) + 1)
                if name == 'watersheds':
                    others = [other[name] for other, _ in those if other['kinds'] == case['kinds']][:20]
                matters[kind, name] += another_answer(answers[kind], {k: v for k, v in case.items() if not k.startswith('most_')}, got, name, others)
    never = 0

    def show(title, names, table):
        nonlocal never
        print(title)
        for name in names:
            never += not table[name]
            print(f"{table[name]:9}  {name if isinstance(name, str) else ': '.join(map(str, name))}" + ('' if table[name] else '   NOT REACHED'))
    show('Branches, ties and special inputs', sorted(named, key=lambda name: (int(name.split(':')[0].split(',')[0]), name)), tags)
    show('Limits, just within', [(kind, f'{way.label}: {name}') for kind, *_, ways in KINDS for way in ways for name in way.good], limits)
    show('Faults, alone or with others', [(kind, f'{way.label}: {name}') for kind, *_, ways in KINDS for way in ways for name in way.bad], limits)
    show('Answered', list(answers), answered)
    show('Refused, by the reason that is given', [(kind, why) for kind, _, _, reasons, _ in KINDS for why in reasons.split(', ')], first_reason)
    show('Several reasons in one input', [(kind, those) for kind, _, _, reasons, _ in KINDS for n in (2, 3) for those in combinations(reasons.split(', '), n)], planned)
    show('Another value of the argument gives another answer, among 150 cases', arguments, matters)
    print(f'{never} names of these lists are not reached')


if __name__ == '__main__':
    main()
