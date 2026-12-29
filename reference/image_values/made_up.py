"""Made-up questions for the arithmetic of one image, and what they reach.

    python made_up.py [SEED [COUNT [KIND]]]
    python made_up.py SEED COUNT KIND --write

Makes COUNT (default 2,000) questions of each kind (clear, band, sum, and difference, soil,
modified and kernel for the question `index`) and prints how often each case occurs. It
ends with an error when a case of the list occurs less than 20 times in 2,000 questions, or
when an answer of image_values.py is not the one that is worked out here. With --write it
prints instead one line of JSON for each question, with the answer of image_values.py. A
question depends only on the seed, its kind and its number.

For another program:

    made(kind, seed, count)                 gives (question, cases, answer)
    questions(kind, seed, count, answer)    gives (question, answer(question), cases)

`made` uses no other module: the questions, the names of their cases and the answers come from
this file alone, in another way than in image_values.py. `answer` is any function from a
question to its answer. Without it that of image_values.py is taken. Nothing is compared in
`questions`. A question with the case REASON_8 may also be answered with `M` and reason 8.

A part of the questions is built to be refused, for one fault or for two at once. The others
are drawn so that ends and ties are common.
"""
import json
import random
import sys
from collections import Counter
from fractions import Fraction
from functools import partial
from itertools import combinations
from math import isqrt

M = None
B = 10**9
C = 10**12
HALF = Fraction(1, 2)
REASON_8 = 'reason 8 is allowed'


# ------------------------------------------------ the answers, worked out in another way

def nearest(top, under):
    """Of the fraction top / under, with under above 0."""
    return (2 * top + under) // (2 * under)


def parts_of(tests):
    return [M if v is None else sum(2**k for k in range(16) if v // 2**k % 2 and mask // 2**k % 2) for v, mask, _ in tests]


def reason_of(tests):
    parts = parts_of(tests)
    return 1 if M in parts else 2 if any(part not in {*allowed} for part, (_, _, allowed) in zip(parts, tests)) else 0


def number_of(x, lines):
    """The lines are put together to one, (A · x + D) / E, and this is asked once."""
    A, D, E = 1, 0, 1
    for way, m, c, d in lines:
        A, D, E = (m * A, m * D + c * E, d * E) if way == 'forth' else (d * A, d * D - c * E, m * E)
    return Fraction(A * x + D, E)


def side_of_limits(y, limits):
    if limits == 'none':
        return 0
    lo, hi, under = limits
    return -1 if y * under < lo else 1 if y * under > hi else 0


def reasons_of(tests, bands, below):
    """All reasons from 1 to 5 that hold. A band without a value has none after 3, and one
    that is outside its limits is looked at for 5 too."""
    found = set()
    parts = parts_of(tests)
    if M in parts:
        found.add(1)
    if any(part is not None and part not in allowed for part, (_, _, allowed) in zip(parts, tests)):
        found.add(2)
    for x, lines, limits in bands:
        if x is None:
            found.add(3)
            continue
        y = number_of(x, lines)
        if side_of_limits(y, limits):
            found.add(4)
        if y < 0 and below == 'none':
            found.add(5)
    return found


def tanh_between(x):
    """Two fractions with tanh(x) between them, for a fraction x > 0. They are less than 10^-60
    apart up to 40, and less than 10^-33 beyond.

    Up to 40 they are two steps, an even one and an odd one, of x / (1 + x² / (3 + x² / (5 + ...))),
    which come from both sides. Beyond 40, 1 - tanh(x) is between 0 and 2 / e^80 < 10^-34, and
    for the lower one 2 / 2.7^(2x) is taken."""
    if x > 40:
        return 1 - 2 / Fraction(27, 10)**min(int(2 * x), 400), Fraction(1)
    unit = 2**220
    found = []
    for s in {x.numerator * unit // x.denominator, -(-x.numerator * unit // x.denominator)}:       # x, down and up
        before, now = (1, 0), (0, 1)                     # (top, under)
        n, steps = 0, []
        while len(steps) < 2 or abs(steps[-1] - steps[-2]) > Fraction(1, 10**62):
            top = s if n == 0 else s * s
            before, now = now, tuple((2 * n + 1) * unit * u + top * v for u, v in zip(now, before))
            n += 1
            if n % 8 < 2 and n > 8:
                steps.append(Fraction(*now))
        found += steps[-2:]
    return min(found), max(found)


def nearest_below(low, high):
    """The nearest whole number of a number that is between `low` and `high` and below `high`."""
    first, last = nearest(low.numerator, low.denominator), -nearest(-high.numerator, high.denominator)
    if last < first:                                     # `low` is a half itself
        last = first
    if first != last:
        raise ValueError('the bounds are too wide')
    return first


def expected_index(q):
    """The answer, and what `look_at_index` needs to know of the way to it."""
    p, r, a, b, kind = q['p'], q['q'], q['a'], q['b'], q['kind']
    reasons = reasons_of(q['tests'], [p, r], q['below'])
    if reasons:
        return {'answer': M, 'reason': min(reasons)}, {}
    p, r = number_of(p[0], p[1]), number_of(r[0], r[1])
    if kind == 'modified':
        square = (2 * p - 1)**2 + 8 * r
        if square < 0:
            return {'answer': M, 'reason': 7}, {'square': square}
        # √square = √(top · under) / under, between two neighbours of a fine division
        fine = 2**64 * a
        root = isqrt(square.numerator * square.denominator * fine**2)
        exact = root**2 == square.numerator * square.denominator * fine**2
        under = square.denominator * fine
        low, high = ((2 * p + 1 - Fraction(s, under)) / 2 * a / b for s in (root + (not exact), root))
        k = nearest(low.numerator, low.denominator)
        if k != nearest(high.numerator, high.denominator) and not (k + HALF < high):
            raise ValueError('the root is not decided')
        if k + HALF == high and not exact:
            raise ValueError('a root that is a half and no fraction')
        return {'answer': nearest(high.numerator, high.denominator), 'reason': 0}, {'square': square, 'v': high if exact else M, 'near': high}
    under = p + r + (HALF if kind == 'soil' else 0)
    if not under:
        return {'answer': 0 if q['zero'] == 'zero' else M, 'reason': 6}, {}
    d = (p - r) / under
    if kind == 'kernel':
        if not d:
            return {'answer': 0, 'reason': 0}, {'d': d}
        low, high = (v * a / b for v in tanh_between(d * d))
        half = Fraction(2 * (high.numerator // high.denominator) + 1, 2)
        away = min(((high - h if h <= low else h - high if h > high else Fraction(0)), h <= low) for h in (half - 1, half, half + 1))
        return {'answer': nearest_below(low, high), 'reason': 0}, {'d': d, 'away': away[0], 'above': away[1]}
    v = d * a / b * (Fraction(3, 2) if kind == 'soil' else 1)
    return {'answer': nearest(v.numerator, v.denominator), 'reason': 0}, {'v': v}


def expected_sum(q):
    reasons = reasons_of(q['tests'], [each[1:] for each in q['bands']], q['below'])
    if reasons:
        return {'answer': M, 'reason': min(reasons)}, {}
    v = Fraction(q['plus'], q['over']) + sum(number_of(x, lines) * w / q['over'] for w, x, lines, _ in q['bands'])
    v = v * q['a'] / q['b']
    return {'answer': nearest(v.numerator, v.denominator), 'reason': 0}, {'v': v}


def expected_band(q):
    if q['x'] is None:
        return {'value': M, 'reason': 3}, {}
    y = number_of(q['x'], q['lines'])
    side = side_of_limits(y, q['limits'])
    v = y * q['a'] / q['b']
    return {'value': M if side else nearest(v.numerator, v.denominator), 'reason': 4 if side else 0}, {'y': y, 'side': side, 'v': v}


def expected_clear(q):
    return {'reason': reason_of(q['tests']), 'parts': parts_of(q['tests'])}, {}


# ------------------------------------------------ help for making and naming

def draw(r, low, high, often=()):
    """A number of a range: an end, a number that is often of interest, or any."""
    kind = r.random()
    if kind < 0.1:
        return low
    if kind < 0.2:
        return high
    return r.choice(often) if often and kind < 0.8 else r.randint(low, high)


def ends(tags, name, v, low, high):
    if v == low:
        tags.add(f'{name} is {low:,}')
    if v == high:
        tags.add(f'{name} is {high:,}')


def both_ends(name, low, high):
    return [f'{name} is {low:,}', f'{name} is {high:,}']


def halves(tags, v):
    if v is not None and v % 1 == HALF:
        tags.add('a half above 0 goes up' if v > 0 else 'a half below 0 goes up')


HALVES = ['a half above 0 goes up', 'a half below 0 goes up']
SCALE_CASES = both_ends('a', 1, B) + both_ends('b', 1, B)


def scale(r):
    if r.random() < 0.35:                                # halves are common
        return {'a': 1, 'b': r.choice([1, 1, 2])}
    return {'a': draw(r, 1, B, (10**6, 10**6, 1000, 1)), 'b': draw(r, 1, B, (1, 1, 1, 10))}


def look_at_scale(tags, q):
    ends(tags, 'a', q['a'], 1, B)
    ends(tags, 'b', q['b'], 1, B)


# ------------------------------------------------ tests

MASKS = (16, 24, 63, 31, 2072, 3072, 1031, 65_535, 0)


def a_test(r, reason):
    """A test that has this reason by itself."""
    mask = r.choice([*MASKS, 2**r.randrange(16), r.randrange(65_536)])
    if reason == 2 and mask == 0:
        mask = 24
    v = r.choice([0, 65_535, r.randrange(65_536), r.randrange(65_536), mask, 65_535 - mask, mask & r.randrange(65_536)])
    if reason == 2 and r.random() < 0.6:                 # one bit of the mask alone
        v = r.choice([2**k for k in range(16) if mask >> k & 1]) | r.randrange(65_536) & ~mask
    part = v & mask
    others = [n for n in (0, 3, 1, mask, 65_535, *(r.randrange(65_536) for _ in range(20))) if n != part]
    allowed = r.sample(others, r.choice([1, 1, 2, 15]))
    if reason == 2 and part and r.random() < 0.15:       # the number itself is allowed, and its part is not
        return v, mask, [v] if v != part else [0]
    if reason == 2 and part:
        allowed[0] = 0 if r.random() < 0.7 else allowed[0]
    if reason != 2:
        allowed[r.randrange(len(allowed))] = part
        if r.random() < 0.6 and part == 0:
            allowed = [0]
    if len(allowed) == 15:
        allowed.append(r.choice([allowed[0], r.choice(allowed)]))
    elif r.random() < 0.1:
        allowed.append(allowed[0])
    return (M if reason == 1 else v, mask, allowed)


def some_tests(r, reasons, count=None):
    """Tests of which these reasons hold, and others that are clear."""
    more = r.choice([0, 0, 1, 1, 2]) if count is None else count - len(reasons)
    tests = [a_test(r, reason) for reason in reasons] + [a_test(r, 0) for _ in range(more)]
    r.shuffle(tests)
    return tests


PLACES = ('first', 'second', 'third', 'fourth')


def look_at_deciding(tags, tests):
    """When one test alone is not clear, its place."""
    states = [reason_of([test]) for test in tests]
    if len(tests) > 1 and len(tests) - states.count(0) == 1:
        k = max(range(len(tests)), key=states.__getitem__)
        tags.add(f'the {PLACES[k]} of several tests decides alone, reason {states[k]}')


DECIDING_CASES = [f'the {place} of several tests decides alone, reason {n}' for place in PLACES[:3] for n in (1, 2)]


def one_that_decides(r, reason, again):
    """Tests of which one alone is not clear: the first, the second or the third."""
    return [a_test(r, 0) for _ in range(again % 3)] + [a_test(r, reason)] + [a_test(r, 0) for _ in range(1 if again % 3 == 0 else r.choice([0, 1]))]


def tests_for(r, reasons, turn, again):
    """The tests of an index or a sum."""
    if turn % 11 == 0:
        return some_tests(r, reasons, 4)
    return one_that_decides(r, *reasons, again) if len(reasons) == 1 else some_tests(r, reasons)


def make_clear(r, turn):
    count, again = turn % 5, turn // 10
    reasons = [r.choice([0, 0, 0, 1, 2, 2]) for _ in range(count)]
    if turn // 5 % 2 and count > 2:                      # one test decides alone, each in its turn
        reasons = [0] * count
        reasons[again % count] = 1 + again // count % 2
    tests = [a_test(r, reason) for reason in reasons]
    if turn // 5 % 2 and count in (1, 2):                # one bit alone
        bit = 2**(turn // 10 % 16)
        mask = bit | r.choice([0, 63, 65_535, r.randrange(65_536)])
        tests[0] = (bit | r.randrange(65_536) & ~mask, mask, [0])
    return {'tests': tests}


def look_at_clear(tags, q, found, way):
    tests, parts = q['tests'], found['parts']
    tags.add(f'tests: {len(tests)}')
    tags.add(f'reason {found["reason"]}')
    look_at_deciding(tags, tests)
    states = []
    for (v, mask, allowed), part in zip(tests, parts):
        ends(tags, 'v', v, 0, 65_535)
        ends(tags, 'the mask', mask, 0, 65_535)
        if mask in MASKS[:7]:
            tags.add(f'the mask is {mask:,}')
        ends(tags, 'the length of `allowed`', len(allowed), 1, 16)
        for n in allowed:
            ends(tags, 'an allowed number', n, 0, 65_535)
        if len({*allowed}) < len(allowed):
            tags.add('a number twice in `allowed`')
        if any(n & ~mask for n in allowed):
            tags.add('an allowed number has a bit that the mask has not')
        states.append(1 if v is None else 0 if part in allowed else 2)
        if v is None:
            if mask == 0:
                tags.add('v is M and the mask 0')
            continue
        if part in allowed:
            tags.add('the part is allowed and ' + ('0' if part == 0 else 'above 0'))
            if part != allowed[0]:
                tags.add('the part is allowed and not the first in the list')
            if v not in allowed:
                tags.add('the part is allowed and v is not')
            if v & ~mask:
                tags.add('clear, with a bit that the mask has not')
        else:
            tags.add('the part is not allowed and ' + ('0' if part == 0 else 'above 0'))
            if v in allowed:
                tags.add('v is allowed and the part is not')
            if part and part & (part - 1) == 0:
                tags.add(f'bit {part.bit_length() - 1} alone is not allowed')
    for i, j in combinations(range(len(states)), 2):
        if {states[i], states[j]} == {1, 2}:
            tags.add('a missing number ' + ('before' if states[i] == 1 else 'after') + ' one that is not allowed')
    if 0 in states and 2 in states and 1 not in states:
        tags.add('one test is passed and one is not')


CLEAR_CASES = [
    *[f'tests: {n}' for n in range(5)], *[f'reason {n}' for n in range(3)], *both_ends('v', 0, 65_535), *both_ends('the mask', 0, 65_535),
    *[f'the mask is {mask:,}' for mask in MASKS[:7]], *both_ends('the length of `allowed`', 1, 16), *both_ends('an allowed number', 0, 65_535), 'a number twice in `allowed`',
    'an allowed number has a bit that the mask has not', 'v is M and the mask 0', 'the part is allowed and 0', 'the part is allowed and above 0',
    'the part is allowed and not the first in the list', 'the part is allowed and v is not', 'clear, with a bit that the mask has not', 'the part is not allowed and 0',
    'the part is not allowed and above 0', 'v is allowed and the part is not', *[f'bit {k} alone is not allowed' for k in range(16)],
    'a missing number before one that is not allowed', 'a missing number after one that is not allowed', 'one test is passed and one is not', *DECIDING_CASES,
    *[f'the fourth of several tests decides alone, reason {n}' for n in (1, 2)]]


# ------------------------------------------------ bands

NAMED = {'unit4': (1, 0, 10_000), 'unit6': (1, 0, 10**6), 'reflect': (275, -2_000_000, 10**7), 'heat': (341_802, 14_900_000_000, 10**8)}
OLI = ((103_501, -550), (100_921, -80), (101_991, -210), (114_061, -1_630), (104_351, -450), (105_271, 261))
MSI = ((110_601, -1_390), (99_091, 411), (105_681, -240), (100_450, -760), (103_611, 411), (104_011, 861))
SENSORS = {(*pair, 100_000): name for name, table in (('oli', OLI), ('msi', MSI)) for pair in table}
NAMES = {**{line: name for name, line in NAMED.items()}, **SENSORS}


def a_name(r):
    return r.choice([*r.choice([NAMED.values(), NAMED.values(), SENSORS])])


def a_line(r):
    m, c, d = r.choice([a_name(r), a_name(r), a_name(r), (1, 0, 1), (draw(r, 1, B), draw(r, -C, C, (0, 0, 1, -1)), draw(r, 1, B))])
    return (r.choice(['forth', 'back']), m, c, d)


def express(r, value):
    """A stored number and lines that give this fraction exactly."""
    top, under = value.numerator, value.denominator
    x, m, c = r.choice([(top, 1, 0), (top, 1, 0), (top - 7, 1, 7), (-top, 1, 2 * top)])
    if abs(x) > B:
        x, m, c = top, 1, 0
    lines = [r.choice([('forth', m, c, under), ('back', under, -c, 1)])]
    if (x, under) == (top, 1) and r.random() < 0.6:
        lines = []
    if r.random() < 0.3:                                 # a line there and back again
        line = a_name(r)
        lines += [('forth', *line), ('back', *line)]
    return x, lines


def limits_that_hold(r, y):
    """Limits with y inside, often at the limit itself."""
    low, high = y.numerator // y.denominator, -(-y.numerator // y.denominator)
    found = r.choice([(low, high, 1), (low, high + 1, 1), (low - 1, high, 1), (y.numerator, y.numerator, y.denominator), (-C, C, 1), (-C, C, 1),
                      (min(0, low), max(1, high), 1)])
    return found if abs(found[0]) <= C and abs(found[1]) <= C and found[2] <= B else (-C, C, 1) if abs(y) <= C else 'none'


def limits_that_do_not(r, y):
    low, high = y.numerator // y.denominator, -(-y.numerator // y.denominator)
    above, below = (max(-C, min(C, v)) for v in (low + 1, high - 1))
    found = [(above, r.choice([above, C]), 1)] if above > y else []
    found += [(r.choice([-C, below]), below, 1)] if below < y else []
    return r.choice(found)


EXTREME = [(C, C, 1), (-C, -C, 1), (C, C, B), (-C, -C, B), (-C, C, B), (-C, C, 1), (1, 1, B), (-C, 0, B)]


def extreme_band(r):
    """Every number at an end of its range, or in the middle."""
    lines = [(r.choice(['forth', 'back']), r.choice([1, B]), r.choice([-C, 0, C]), r.choice([1, B])) for _ in range(r.randint(0, 3))]
    return r.choice([-B, B, 0, 1]), lines, r.choice(['none', *EXTREME])


def make_band(r, turn):
    case = turn % 8
    if case == 6:
        x, lines, limits = extreme_band(r)
        return {'x': x, 'lines': lines, 'limits': limits, **scale(r)}
    x = draw(r, -B, B, (0, 1, -1, 9_000, 20_000, 7_272, 7_273, 43_636, 43_637, 65_535))
    lines = [a_line(r) for _ in range(turn // 8 % 4)]
    if case == 1:                                        # a line there and back again
        line = a_name(r)
        lines = [*lines[:1], ('forth', *line), ('back', *line)]
    if case == 2:
        x, lines = express(r, r.choice([Fraction(r.randint(-9, 9), r.choice([1, 2, 4])), r.randint(-5, 4) + HALF]))
    if case == 3:
        lines, x = [('forth', *NAMED['reflect'])], r.choice([7_272, 7_273, 43_636, 43_637, 0, 20_000])
    if turn % 16 == 4:                                   # as large as can be
        x, lines = r.choice([-B, B]), [('back', 1, r.choice([-C, -C, 0, C, C]), B)] * 3
    y = number_of(x, lines)
    limits = r.choice(['none', 'none', limits_that_hold(r, y), (0, 1, 1), limits_that_do_not(r, y)]) if turn % 16 != 4 else 'none'
    if case == 3:
        limits = r.choice([(0, 1, 1), (0, 1, 1), (0, B, B)])
    if case == 5:
        x = M
        limits = r.choice(['none', (0, 1, 1), (-C, C, B)])
    size = {'a': 1, 'b': 1} if case == 2 else scale(r)
    return {'x': x, 'lines': lines, 'limits': limits, **size}


def look_at_lines(tags, x, lines, limits, more=''):
    """`more` stands behind the names, for a band of an index or a sum."""
    ends(tags, 'x', x, -B, B)
    tags.add(f'lines: {len(lines)}')
    for way, m, c, d in lines:
        tags.add(f'`{way}`')
        ends(tags, 'm', m, 1, B)
        ends(tags, 'c', c, -C, C)
        ends(tags, 'd', d, 1, B)
        if (m, c, d) in NAMES:
            tags.add(f'`{NAMES[m, c, d]}` {way}')
    if limits != 'none':
        lo, hi, under = limits
        ends(tags, 'lo', lo, -C, C)
        ends(tags, 'hi', hi, -C, C)
        ends(tags, 'under', under, 1, B)
        if lo == hi:
            tags.add('lo is hi')


def look_at_band(tags, q, found, way):
    x, lines, limits = q['x'], q['lines'], q['limits']
    look_at_scale(tags, q)
    look_at_lines(tags, x, lines, limits)
    tags.add(f'reason {found["reason"]}, ' + ('without limits' if limits == 'none' else 'with limits'))
    ways = [w for w, *_ in lines]
    if len(lines) > 1:
        tags.add('the first two lines are `' + '` and `'.join(ways[:2]) + '`')
    if x is None:
        return
    y = way['y']
    if x == 0:
        tags.add('x is 0')
    if len(lines) > 1 and lines[-2][1:] == lines[-1][1:] and ways[-2:] == ['forth', 'back']:
        tags.add('a line there and back again')
    if limits != 'none':
        lo, hi, under = limits
        tags.add('the value is ' + ('below lo' if way['side'] < 0 else 'above hi' if way['side'] > 0 else 'inside'))
        for there, name in ((y * under == lo, 'the value is lo'), (y * under == hi, 'the value is hi')):
            if there:
                tags.add(name)
        beside = [side_of_limits(number_of(x + more, lines), limits) for more in (-1, 1)]
        for side, name in ((-1, 'lo'), (1, 'hi')):
            if way['side'] == side and 0 in beside:
                tags.add(f'one stored number beyond {name}')
            if way['side'] == 0 and side in beside:
                tags.add(f'the last stored number before {name}')
    if found['reason']:
        return
    halves(tags, way['v'])
    tags.add('the answer is ' + ('below 0' if found['value'] < 0 else '0' if found['value'] == 0 else 'above 0'))
    if abs(found['value']) >= 2**63:
        tags.add('the answer is beyond 64 bits')
    if abs(y) >= 10**36:
        tags.add('the value is 10^36 or more')
    if abs(y) > 10**36:
        tags.add('the value is more than 10^36, with c that is not 0')


LINES_CASES = [
    *both_ends('x', -B, B), *[f'lines: {n}' for n in range(4)], '`forth`', '`back`', *both_ends('m', 1, B), *both_ends('c', -C, C), *both_ends('d', 1, B),
    *[f'`{name}` {way}' for name in (*NAMED, 'oli', 'msi') for way in ('forth', 'back')], *both_ends('lo', -C, C), *both_ends('hi', -C, C), *both_ends('under', 1, B), 'lo is hi']
BAND_CASES = [
    *SCALE_CASES, *LINES_CASES, *[f'reason {n}, {w}' for n, w in ((0, 'without limits'), (0, 'with limits'), (3, 'without limits'), (3, 'with limits'), (4, 'with limits'))],
    *[f'the first two lines are `{u}` and `{v}`' for u in ('forth', 'back') for v in ('forth', 'back')], 'x is 0', 'a line there and back again', 'the value is below lo',
    'the value is above hi', 'the value is inside', 'the value is lo', 'the value is hi', *[f'one stored number beyond {n}' for n in ('lo', 'hi')],
    *[f'the last stored number before {n}' for n in ('lo', 'hi')], *HALVES, 'the answer is below 0', 'the answer is 0', 'the answer is above 0', 'the answer is beyond 64 bits',
    'the value is 10^36 or more', 'the value is more than 10^36, with c that is not 0']


# ------------------------------------------------ reasons that are built in

PAIRS = [*combinations(range(1, 6), 2)]


def spoil_for(r, target, bands, turn):
    """Bands (x, lines, limits) and the reasons of the tests, so that `target` holds and a
    later one too, and whether `below` has to be `none` for that."""
    wanted = {target, target + 1 + turn % (5 - target) if target < 5 else 5}
    bands = [[x, lines, 'none' if limits == 'none' or 5 in wanted else limits] for x, lines, limits in bands]
    places = sorted(r.sample(range(len(bands)), min(len(bands), 2)), reverse=r.random() < (0.5 if len(bands) == 2 else 0.8)) * 2
    for reason, place in zip(sorted(wanted & {3, 4, 5}), places):
        x, lines, _ = bands[place]
        if reason == 5:
            x, lines = r.choice([(-1, []), (-5, [('forth', 1, 0, 2)]), (0, [('forth', *NAMED['reflect'])]), (-1, [('forth', 1, 0, 3)]), (-B, [])])
            bands[place] = [x, lines, 'none']
        if reason == 4:
            x = 1 if x is None else x
            bands[place] = [x, lines, limits_that_do_not(r, number_of(x, lines))]
        if reason == 3:
            bands[place][0] = M
    return [tuple(each) for each in bands], sorted(wanted & {1, 2}), 5 in wanted


def look_at_reasons(tags, q, found, bands):
    for x, lines, limits in bands:
        look_at_lines(tags, x, lines, limits)
    tests = q['tests']
    tags.add('no test' if not tests else 'one test' if len(tests) == 1 else 'several tests')
    if len(tests) == 4:
        tags.add('four tests')
    look_at_deciding(tags, tests)
    held = reasons_of(tests, bands, q['below'])
    for one, two in combinations(sorted(held), 2):
        tags.add(f'reasons {one} and {two} both hold')
    tags.add(f'reason {found["reason"]}')
    if not held and any(number_of(x, lines) < 0 for x, lines, _ in bands):
        tags.add('a band below 0 is used')
    if found['reason'] == 5 and all(-HALF <= y for y in (number_of(x, lines) for x, lines, _ in bands)):
        tags.add('reason 5 by a band from -1/2 to 0')
    if not held and any(limits != 'none' for _, _, limits in bands):
        tags.add('a band with limits is used')


# ------------------------------------------------ an index of two bands

INDICES = ('difference', 'soil', 'modified', 'kernel')
REFLECT = ('forth', *NAMED['reflect'])


def pair_of_plants(r):
    """Two bands as in the entries: stored numbers with the lines of the code."""
    near, red = r.randint(7_000, 40_000), r.randint(7_000, 40_000)
    k = r.choice([(3, 2), (1, 3), (3, 4)])
    named = [(r.choice(['forth', 'back']), *r.choice([*NAMED.values()]))]
    lines = r.choice([[[], []], [named, named], [named, [REFLECT]], [[REFLECT], [REFLECT]], *[[[first, (way, *table[j], 100_000)] for j in k] for way in ('forth', 'back')
                      for table, first in ((OLI, REFLECT), (MSI, ('forth', *NAMED['unit4'])))]])
    if len(lines[0]) == 2 and lines[0][0] != REFLECT:
        near, red = r.randint(1, 10_000), r.randint(1, 10_000)
    limits = r.choice(['none', 'none', (-1, 2, 1)]) if lines[0] else 'none'
    return (near, lines[0], limits), (red, lines[1], limits)


def bands_of(r, *values):
    found = []
    for v in values:
        x, lines = express(r, Fraction(v))
        found.append((x, lines, r.choice(['none', 'none', limits_that_hold(r, Fraction(v))])))
    return found


def scale_near_a_half(r, x):
    """a and b with tanh(x) · a / b very near some k + 1/2: a step of the continued fraction of
    (k + 1/2) / tanh(x)."""
    target = (r.choice([0, 0, 1, 7]) + HALF) / tanh_between(x)[0]
    rest, before, now, found = target, (0, 1), (1, 0), []
    while max(now) <= B:
        whole = rest.numerator // rest.denominator
        before, now = now, tuple(whole * u + v for u, v in zip(now, before))
        found.append(now)
        rest = 1 / (rest - whole)
    return r.choice([step for step in found if max(step) <= B][-2:])


INDEX_DECK = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 1, 11)      # which case of `make_index` comes next


def bands_at_a_half(r, kind, again):
    """p, q and the scale with an answer on a half. p - q and the number under the fraction
    have each of their signs in turn. `modified` has no number under a fraction, and gets
    a p with 2p + 1 below 0."""
    if kind == 'modified':
        p = -r.randint(3, 12) * HALF
        v = (2 * p + 1) / 2 - r.randint(0, 6) * HALF     # then the root is 2p + 1 - 2v
        v -= 0 if v % 1 == HALF else HALF
        return (p, ((2 * p + 1 - 2 * v)**2 - (2 * p - 1)**2) / 8), 1, 1
    under = r.choice([1, 2, 3, 4, 7, r.randint(1, 10**6)]) * (-1 if again // 2 % 4 < 3 else 1)
    v, b = r.choice([(HALF, 1), (HALF, 1), (3 * HALF, 1), (5 * HALF, 1), (Fraction(1), 2), (Fraction(3), 2)])
    v *= 1 if again % 2 else -1                          # v / b is on a half
    total, less = under, v * under
    if kind == 'soil':
        total, less = under - HALF, less * 2 / 3
    return ((total + less) / 2, (total - less) / 2), 1, b


def make_index(r, turn, kind):
    case, again = INDEX_DECK[turn % len(INDEX_DECK)], turn // len(INDEX_DECK)
    q = {'kind': kind, 'below': r.choice(['none', 'use']), 'zero': r.choice(['none', 'zero']), **scale(r)}
    p, s = pair_of_plants(r)
    reasons = []
    if case == 10:                                       # the ends of all ranges
        p, s = extreme_band(r), extreme_band(r)
        q['below'] = r.choice(['none', 'use', 'use'])
    elif case < 5:                                       # reasons 1 to 5
        (p, s), reasons, none = spoil_for(r, case + 1, [p, s], again)
        q['below'] = 'none' if none else q['below']
    elif case in (5, 6):                                 # a number of 0 under the fraction, or below 0 under the root
        q['zero'] = ('none', 'zero')[case - 5]
        v = Fraction(r.randint(-9, 9), r.choice([1, 2, 10]))
        if kind == 'modified':
            v = r.choice([(HALF, -1), (HALF, Fraction(-1, 10**6)), (3, -4), (v, -((2 * v - 1)**2 + r.choice([1, HALF, 1])) / 8)])
        elif kind == 'soil':
            v = (v, -v - HALF)
        else:
            v = (0, 0) if r.random() < 0.5 else (v, -v)
        p, s = bands_of(r, *v)
        if v != (0, 0):
            q['below'] = r.choice(['use', 'none'])
    elif kind == 'kernel':
        special = (case, again % 2)
        if case in (7, 11):                              # near a half
            v = r.choice([(3, 1), (1, 0), (5, 1), (9, 4)])[::-1 if again % 2 else 1]
            if case == 11 and again // 2 % 4 < 3:            # both below 0, so that the number under the fraction is
                v = (-v[0], -v[1])
            q['a'], q['b'] = scale_near_a_half(r, Fraction(v[0] - v[1], v[0] + v[1])**2)
        elif special == (8, 0):                          # nearer to a half than 10^-30
            v = r.choice([(11, -9), (7, -5), (-9, 11), (100, -99), (-99, 100), (B, 1 - B), (B, 1 - B), (1 - B, B)])
            q['a'], q['b'] = r.choice([(1, 2), (3, 2), (999_999_999, 2)]) if v != (7, -5) else (1, 2)
        elif special == (8, 1):                          # near a half, but not so near
            v = r.choice([(17, -12), (17, -12), (-12, 17), (13, -8), (4, -3), (3, -2), (-12, 17), (-2, 3)])
            q['a'], q['b'] = 1, 2
        elif special == (9, 0):
            n = r.choice([1, 5, B])
            v = (n, n)
        else:
            v = r.choice([(r.randint(0, 99), r.randint(1, 99)), (r.randint(0, 9), r.randint(10, 99)), (3, -1), (-1, 3), (1, 0), (0, 5), (11, -9), (B, 1 - B)])
        p, s = bands_of(r, *v)
        if min(v) < 0:
            q['below'] = 'use'
    elif case == 11:
        v, q['a'], q['b'] = bands_at_a_half(r, kind, again)
        q['below'] = 'use' if min(v) < 0 else q['below']
        p, s = bands_of(r, *v)
    elif case == 7:                                      # halves
        if kind == 'modified':                           # v is a half: S = (2p + 1 - 2v)², and q comes from S
            v, p_ = r.choice([-3, -1, 1, 3, 5]) * HALF, r.choice([HALF, Fraction(3, 4), 1, Fraction(1, 4), 2, 3])
            t = 2 * p_ + 1 - 2 * v
            v = (p_, (t**2 - (2 * p_ - 1)**2) / 8) if t >= 0 else (Fraction(3, 4), Fraction(1, 4))
        elif kind == 'soil':                             # v = 1/2 or -1/2
            p_ = r.randint(1, 9)
            v = r.choice([(p_, (2 * p_ - HALF) / 4), ((2 * p_ - HALF) / 4, p_)])
        else:
            n = r.choice([1, 1, 5, B // 3])
            v = r.choice([(3 * n, n), (n, 3 * n), (3 * n, n), (5, -1), (-1, 5)])
        q['a'] = q['b'] = 1
        if min(v) < 0:
            q['below'] = 'use'
        p, s = bands_of(r, *v)
    elif case == 8:
        if kind == 'modified':                           # beside a half, or a root of 0
            v = r.choice([(HALF, 0), (HALF, 0), (Fraction(3, 4), Fraction(26, 100)), (Fraction(1, 4), Fraction(76, 100)),
                          (Fraction(3, 4), Fraction(25 * 10**6 + 1, 10**8)), (Fraction(3, 4), Fraction(25 * 10**6 - 1, 10**8)),
                          (Fraction(3, 4), Fraction(24, 100)), (Fraction(3, 4), Fraction(24, 100)), (Fraction(1, 4), Fraction(74, 100))])
            q['a'] = q['b'] = 1
        else:                                            # equal bands, one of 0, and values beyond 1
            v = r.choice([(7, 7), (7, 7), (7, 7), (B, B), (0, 5), (0, 5), (5, 0), (3, -1), (-1, 3), (B, 1 - B)])
        q['below'] = 'use' if min(v) < 0 else q['below']
        p, s = bands_of(r, *v)
    elif again % 2:                                      # any lines
        q['below'] = 'use'
        p, s = ((draw(r, -B, B), [a_line(r) for _ in range(r.randint(0, 3))], 'none') for _ in 'pq')
    return {'tests': tests_for(r, reasons, turn, again), 'p': p, 'q': s, **q}


def signs_of(kind, p, s):
    under = p + s + (HALF if kind == 'soil' else 0)
    return f'p - q {"above" if p > s else "below"} 0 and the number under the fraction {"above" if under > 0 else "below"} 0'


FOUR_SIGNS = [f'p - q {t} 0 and the number under the fraction {u} 0' for u in ('above', 'below') for t in ('above', 'below')]


def look_at_index(tags, q, found, way):
    kind, reason = q['kind'], found['reason']
    p, s = q['p'], q['q']
    look_at_scale(tags, q)
    look_at_reasons(tags, q, found, [p, s])
    if reason in (3, 4, 5):
        for name, (x, lines, limits) in (('p', p), ('q', s)):
            if reason == 3 and x is None or reason != 3 and x is not None and (side_of_limits(number_of(x, lines), limits) if reason == 4 else number_of(x, lines) < 0):
                tags.add(f'reason {reason} by {name}')
    if reason in (1, 2, 3, 4, 5):
        if reason == 5:
            p, s = number_of(p[0], p[1]), number_of(s[0], s[1])
            if p + s + (HALF if kind == 'soil' else 0) == 0 and kind != 'modified':
                tags.add('reason 5, and 0 under the fraction')
            if kind == 'modified' and (2 * p - 1)**2 + 8 * s < 0:
                tags.add('reason 5, and below 0 under the root')
        return
    tags.add(f'reason 0, 6 or 7, `below` is `{q["below"]}`')
    if reason == 6:
        tags.add(f'reason 6, `{q["zero"]}`')
        return
    p, s = number_of(p[0], p[1]), number_of(s[0], s[1])
    if reason == 7:
        return
    if p == s:
        tags.add('p is q')
    if p == 0 or s == 0:
        tags.add('one band is 0')
    if kind != 'kernel':
        tags.add('the answer is ' + ('below 0' if found['answer'] < 0 else '0' if found['answer'] == 0 else 'above 0'))
        halves(tags, way['v'])
        if kind == 'modified':
            if way['v'] is not None and way['v'] % 1 == HALF and 2 * p + 1 < 0:
                tags.add('a half, and 2p + 1 is below 0')
        elif way['v'] % 1 == HALF:
            tags.add('a half, ' + signs_of(kind, p, s))
    if kind in ('difference', 'soil') and abs(p - s) > abs(p + s):
        tags.add('p - q is larger than p + q')
    if kind == 'modified':
        tags.add('the root is ' + ('0' if way['square'] == 0 else 'no fraction' if way['v'] is None else 'a fraction'))
        beside = min(way['near'] % 1, 1 - way['near'] % 1)
        if beside < HALF and HALF - beside < Fraction(1, 20):
            tags.add('beside a half, ' + ('above' if way['near'] % 1 > HALF else 'below') + ' it')
    if kind == 'kernel':
        d = way['d']
        tags.add('D is ' + ('0' if d == 0 else '1 or -1' if abs(d) == 1 else ('above 1' if d > 1 else 'below -1') if abs(d) > 1 else 'between 0 and 1' if d > 0 else 'between -1 and 0'))
        if d * d > 128:
            tags.add('D² is above 128')
        if d:
            near = 'nearer than 10^-30' if way['away'] <= Fraction(1, 10**30) else 'from 10^-30 to 10^-20' if way['away'] < Fraction(1, 10**20) else 'from 10^-20 to 10^-14' if way['away'] < Fraction(1, 10**14) else ''
            if near == 'nearer than 10^-30':
                tags.add(REASON_8)
            elif near:
                tags.add(f'{near} beside a half')
                if '-14' in near:
                    tags.add('very near a half, ' + ('above' if way['above'] else 'below') + ' it')
                    tags.add('very near a half, ' + signs_of(kind, p, s))


INDEX_CASES = [
    *SCALE_CASES, *LINES_CASES, 'no test', 'one test', 'several tests', 'four tests', *[f'reasons {i} and {j} both hold' for i, j in PAIRS], *[f'reason {n}' for n in range(6)],
    *[f'reason {n} by {name}' for n in (3, 4, 5) for name in 'pq'], *[f'reason 0, 6 or 7, `below` is `{word}`' for word in ('none', 'use')], 'a band below 0 is used',
    'a band with limits is used', 'reason 5 by a band from -1/2 to 0', *DECIDING_CASES]
WITH_A_FRACTION = ['reason 6', 'reason 6, `none`', 'reason 6, `zero`', 'reason 5, and 0 under the fraction', 'p is q', 'one band is 0']
SIGNS = ['the answer is below 0', 'the answer is 0', 'the answer is above 0', *HALVES]
CASES_OF = {
    'difference': [*INDEX_CASES, *WITH_A_FRACTION, *SIGNS, *['a half, ' + signs for signs in FOUR_SIGNS], 'p - q is larger than p + q'],
    'soil': [*INDEX_CASES, *WITH_A_FRACTION, *SIGNS, *['a half, ' + signs for signs in FOUR_SIGNS], 'p - q is larger than p + q'],
    'modified': [*INDEX_CASES, *SIGNS, 'a half, and 2p + 1 is below 0', 'reason 7', 'reason 5, and below 0 under the root', 'the root is 0', 'the root is a fraction', 'the root is no fraction',
                 'beside a half, above it', 'beside a half, below it'],
    'kernel': [*INDEX_CASES, *WITH_A_FRACTION, 'D is 0', 'D is 1 or -1', 'D is above 1', 'D is below -1', 'D is between 0 and 1', 'D is between -1 and 0', 'D² is above 128', REASON_8,
               'from 10^-30 to 10^-20 beside a half', 'from 10^-20 to 10^-14 beside a half', 'very near a half, above it', 'very near a half, below it',
               *['very near a half, ' + signs for signs in FOUR_SIGNS]]}


# ------------------------------------------------ a weighted sum

LIANG = (356, 130, 373, 85, 72)
SUM_DECK = (0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 0, 1, 2, 10, 11)


def make_sum(r, turn):
    case, count = SUM_DECK[turn % len(SUM_DECK)], turn // len(SUM_DECK) % 8 + 1
    q = {'plus': draw(r, -C, C, (0, 0, 1, -18)), 'over': draw(r, 1, B, (1, 1, 2, 1_016)), 'below': r.choice(['none', 'use']), **scale(r)}
    weights = [draw(r, -B, B, (0, 1, 1, -2, 5)) for _ in range(count)]
    bands = [(r.randint(0, 40_000), r.choice([[], [REFLECT], [a_line(r)], [a_line(r)]]), r.choice(['none', 'none', (-C, C, 1)])) for _ in range(count)]
    reasons = []
    if case < 5:
        bands, reasons, none = spoil_for(r, case + 1, bands, turn // len(SUM_DECK))
        q['below'] = 'none' if none else q['below']
        weights = [0 if x is None and r.random() < 0.5 else w for w, (x, _, _) in zip(weights, bands)]
    elif case == 5:                                      # small numbers and halves
        weights = [r.choice([-3, -1, 0, 1, 2]) for _ in bands]
        bands = bands_of(r, *(r.randint(0, 5) for _ in bands))
        q.update(plus=r.choice([-3, 0, 1, 1]), over=2, a=1, b=1)
        if turn % 3 == 0:
            weights, q['plus'] = [0] * count, r.choice([0, 1, 1, -1])
    elif case == 6:                                      # albedo
        q.update(plus=-18, over=1_016, a=10**6, b=1)
        weights = [*LIANG]
        bands = [(r.randint(7_000, 40_000), [REFLECT], 'none') for _ in weights]
        q['below'] = 'use'
    elif case == 7:
        bands = [(draw(r, -B, B), [a_line(r) for _ in range(r.randint(0, 3))], 'none') for _ in bands]
        q['below'] = 'use'
    elif case == 8:
        bands = [(r.choice([-B, B]), [], 'none') for _ in bands]
        weights = [r.choice([-B, B]) for _ in bands]
        q['below'] = 'use'
        if r.random() < 0.6:                             # as large as can be
            bands = [(x, [('back', 1, -C if x > 0 else C, B)] * 3, 'none') for x, _, _ in bands]
            weights = [B if x > 0 else -B for x, _, _ in bands]
            q.update(plus=C, over=1, a=B, b=1)
    elif case == 10:                                     # the sum is from -1/2 to 0, and no band is below 0
        values = [r.randint(0, 5) for _ in bands]
        weights = [r.choice([-3, -1, 0, 1, 2]) for _ in bands]
        bands = bands_of(r, *values)
        parts, over = r.choice([(1, 2), (1, 2), (5, 10), (1, 3), (499, 1_000), (1, B)])
        q.update(plus=-parts - sum(w * v for w, v in zip(weights, values)), over=over, a=1, b=1, below='none')
    elif case == 11:                                     # one band is from -1/2 to 0
        values = [Fraction(r.randint(0, 5)) for _ in bands]
        values[r.randrange(count)] = -r.choice([HALF, HALF, Fraction(1, 5), Fraction(1, 10**6)])
        bands = bands_of(r, *values)
        q['below'] = 'none'
    elif case == 9:
        bands = [extreme_band(r) for _ in bands]
        q['below'] = 'use'
    return {'tests': tests_for(r, reasons, turn, turn // len(SUM_DECK)), 'bands': [(w, *each) for w, each in zip(weights, bands)], **q}


def look_at_sum(tags, q, found, way):
    look_at_scale(tags, q)
    bands = [each[1:] for each in q['bands']]
    look_at_reasons(tags, q, found, bands)
    tags.add(f'bands: {len(bands)}')
    ends(tags, 'plus', q['plus'], -C, C)
    ends(tags, 'over', q['over'], 1, B)
    if q['plus'] == 0:
        tags.add('plus is 0')
    for w, x, _, _ in q['bands']:
        ends(tags, 'a weight', w, -B, B)
        if w == 0:
            tags.add('a weight is 0')
            if x is None:
                tags.add('a band of weight 0 is missing')
    own = [3 if x is None else 4 if side_of_limits(number_of(x, lines), limits) else 5 if number_of(x, lines) < 0 else 0 for x, lines, limits in bands]
    if found['reason'] in (3, 4):
        for i, j in combinations(range(len(own)), 2):
            if own[i] > own[j] >= 3:
                tags.add(f'a band with reason {own[i]} stands before one with {own[j]}')
    if found['reason'] in (3, 4, 5) and len(own) > 1:
        place = own.index(found['reason'])
        tags.add('the first band without a value is ' + ('the first' if place == 0 else 'the last' if place == len(own) - 1 else 'in the middle'))
    if found['reason']:
        return
    halves(tags, way['v'])
    value = way['v'] * q['b'] / q['a']
    if q['below'] == 'none' and -HALF <= value < 0:
        tags.add('the sum is from -1/2 to 0, `below` is `none`')
        if value == -HALF == way['v']:
            tags.add('the sum is -1/2 and gives 0, `below` is `none`')
    tags.add('the answer is ' + ('below 0' if found['answer'] < 0 else '0' if found['answer'] == 0 else 'above 0'))
    if abs(found['answer']) >= 2**63:
        tags.add('the answer is beyond 64 bits')
    if abs(found['answer']) > 10**54:
        tags.add('the answer is more than 10^54')


SUM_CASES = [
    *SCALE_CASES, *LINES_CASES, 'no test', 'one test', 'several tests', 'four tests', *[f'reasons {i} and {j} both hold' for i, j in PAIRS], *[f'reason {n}' for n in range(6)],
    'a band below 0 is used', 'a band with limits is used', 'reason 5 by a band from -1/2 to 0', *DECIDING_CASES, *[f'bands: {n}' for n in range(1, 9)], *both_ends('plus', -C, C), 'plus is 0', *both_ends('over', 1, B), *both_ends('a weight', -B, B),
    'a weight is 0', 'a band of weight 0 is missing', *[f'a band with reason {i} stands before one with {j}' for i, j in ((4, 3), (5, 3), (5, 4))],
    *[f'the first band without a value is {n}' for n in ('the first', 'in the middle', 'the last')], *HALVES, 'the answer is below 0', 'the answer is 0', 'the answer is above 0',
    'the answer is beyond 64 bits', 'the answer is more than 10^54', 'the sum is from -1/2 to 0, `below` is `none`', 'the sum is -1/2 and gives 0, `below` is `none`']


# ------------------------------------------------ faults

def put(**arguments):
    return lambda r, q: q.update(arguments)


def beyond_ends(refusal, name, low, high):
    return [(refusal, f'{name} {v:,}', put(**{name: v})) for v in (low - 1, high + 1)]


def change_test(place, v):
    """In one of the tests. 0 is v, 1 the mask, 2 one of the allowed numbers, 3 the whole list."""
    def change(r, q):
        tests = q['tests'] = list(q['tests']) or [(8, 24, [0])]
        k = r.randrange(len(tests))
        its = list(tests[k])
        if place == 2:
            its[2] = [*its[2][:-1], v]
        else:
            its[min(place, 2)] = v
        tests[k] = tuple(its)
    return change


def five_tests(r, q):
    q['tests'] = [(8, 24, [0])] * 5


def change_band(how):
    """`how` takes the stored number, the lines and the limits of a band and gives new ones."""
    def change(r, q):
        if q['question'] == 'band':
            q['x'], q['lines'], q['limits'] = how(r, q['x'], q['lines'], q['limits'])
        elif q['question'] == 'index':
            name = r.choice('pq')
            q[name] = how(r, *q[name])
        else:
            bands = q['bands'] = list(q['bands'])
            k = r.randrange(len(bands))
            bands[k] = (bands[k][0], *how(r, *bands[k][1:]))
    return change


def change_line(place, v):
    def how(r, x, lines, limits):
        lines = list(lines) or [('forth', 2, 3, 5)]
        k = r.randrange(len(lines))
        its = list(lines[k])
        its[place] = v
        lines[k] = tuple(its)
        return x, lines, limits
    return change_band(how)


def set_limits(*new):
    return change_band(lambda r, x, lines, limits: (x, lines, new))


def change_weight(v):
    def change(r, q):
        bands = q['bands'] = list(q['bands'])
        k = r.randrange(len(bands))
        bands[k] = (v, *bands[k][1:])
    return change


TEST_SIZES = [('Size', 'five tests', five_tests), ('Size', 'no number in `allowed`', change_test(3, [])), ('Size', '17 numbers in `allowed`', change_test(3, [0] * 17))]
TEST_FAULTS = [('Test', f'{name} {v:,}', change_test(place, v)) for place, name in enumerate(('v', 'the mask', 'an allowed number')) for v in (-1, 65_536)]
LINES_FAULTS = [
    ('Size', 'four lines', change_band(lambda r, x, lines, limits: (x, [('forth', 1, 0, 1)] * 4, limits))),
    *[('Value', f'x {v:,}', change_band(lambda r, x, lines, limits, v=v: (v, lines, limits))) for v in (-B - 1, B + 1)],
    *[('Line', f'{name} {v:,}', change_line(place, v)) for place, name, low, high in ((1, 'm', 1, B), (2, 'c', -C, C), (3, 'd', 1, B)) for v in (low - 1, high + 1)],
    ('Limits', 'lo is too small', set_limits(-C - 1, 0, 1)), ('Limits', 'hi is too large', set_limits(0, C + 1, 1)), ('Limits', 'lo and hi are too large', set_limits(C + 1, C + 1, 1)),
    ('Limits', 'lo and hi are too small', set_limits(-C - 1, -C - 1, 1)), ('Limits', 'lo is hi + 1', set_limits(1, 0, 1)), *[('Limits', f'under {v:,}', set_limits(0, 1, v)) for v in (0, B + 1)]]
SCALE_FAULTS = beyond_ends('Scale', 'a', 1, B) + beyond_ends('Scale', 'b', 1, B)
SUM_FAULTS = [
    ('Size', 'no band', put(bands=[])), ('Size', 'nine bands', put(bands=[(1, 5, [], 'none')] * 9)), *[('Weight', f'a weight {v:,}', change_weight(v)) for v in (-B - 1, B + 1)],
    *beyond_ends('Weight', 'plus', -C, C), *beyond_ends('Weight', 'over', 1, B)]
ALONE = ('no band', 'no number in `allowed`')            # a second fault has no place there

KINDS = {                         # how to make one, its answer, how to look at it, its cases, its faults, the order of its refusals
    'clear': (make_clear, expected_clear, look_at_clear, CLEAR_CASES, TEST_SIZES + TEST_FAULTS, ('Size', 'Test')),
    'band': (make_band, expected_band, look_at_band, BAND_CASES, LINES_FAULTS + SCALE_FAULTS, ('Size', 'Value', 'Line', 'Limits', 'Scale')),
    **{kind: (partial(make_index, kind=kind), expected_index, look_at_index, CASES_OF[kind], TEST_SIZES + TEST_FAULTS + LINES_FAULTS + SCALE_FAULTS,
              ('Size', 'Test', 'Value', 'Line', 'Limits', 'Scale')) for kind in INDICES},
    'sum': (make_sum, expected_sum, look_at_sum, SUM_CASES, TEST_SIZES + TEST_FAULTS + LINES_FAULTS + SUM_FAULTS + SCALE_FAULTS,
            ('Size', 'Test', 'Value', 'Line', 'Limits', 'Weight', 'Scale'))}


def spoilers(kind):
    """What is built in to be refused: each fault, and each two refusals at once. An entry is
    the refusal that is expected, its name in the list of cases, and the faults to choose from."""
    faults, order = KINDS[kind][4:]
    plans = [(name, f'refused, {name}: {what}', [[f]]) for name, what, f in faults]
    small = {name: [f for other, what, f in faults if other == name and what not in ALONE] for name in order}
    return plans + [(one, f'refused, {one} before {two}', [small[one], small[two]]) for one, two in combinations(order, 2)]


def made(kind, seed, count):
    """Each question with the names of its cases and its answer, all from this file alone."""
    make, expected, look = KINDS[kind][:3]
    plans = spoilers(kind)
    share = 21 * len(plans) / 2000
    turn = 0                                             # counts the questions without a fault
    for i in range(count):
        r = random.Random(f'{seed} {kind} {i}')
        q = {'question': 'index' if kind in INDICES else kind, **make(r, turn)}
        k = int(i * share)
        plan = plans[k % len(plans)] if int((i + 1) * share) > k else None
        if plan:
            for faults in plan[2]:                       # in the order of the refusals: a later fault keeps the earlier
                r.choice(faults)(r, q)
            yield q, {plan[1]}, {'refused': plan[0]}
            continue
        turn += 1
        tags = set()
        found, way = expected(q)
        look(tags, q, found, way)
        yield q, tags, found


def questions(kind, seed, count, answer=None):
    """Each question with the answer of the function `answer` and the names of its cases."""
    if answer is None:
        from image_values import answer
    for q, tags, _ in made(kind, seed, count):
        yield q, answer(q), tags


def cases(kind):
    return [*KINDS[kind][3], *[plan[1] for plan in spoilers(kind)]]


def main():
    from image_values import answer, may_be_undecided
    arguments = [a for a in sys.argv[1:] if a != '--write']
    seed = arguments[0] if arguments else '1'
    count = int(arguments[1]) if len(arguments) > 1 else 2000
    few = []
    for kind in arguments[2:] or KINDS:
        seen = Counter()
        for i, (q, tags, expected) in enumerate(made(kind, seed, count)):
            got = answer(q)
            if '--write' in sys.argv:
                print(json.dumps([q, got]))
            elif got != expected or 'refused' not in got and may_be_undecided(q) != (REASON_8 in tags):
                sys.exit(f'{kind} {i}: {q}\nhas the answer {got}, and here {expected}, {sorted(tags)}')
            seen.update(tags)
        if '--write' in sys.argv:
            continue
        print(f'\n{kind}, {count:,} questions')
        names = cases(kind)
        for name in names + sorted(set(seen) - set(names)):
            low = seen[name] * 2000 < 20 * count and name in names
            print(f'{seen[name]:6}  {name}' + ('  TOO FEW' if low else ''))
            if low:
                few.append(name)
    if few:
        sys.exit(f'{len(few)} cases occur too seldom')


if __name__ == '__main__':
    main()
