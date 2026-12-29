"""Every worked example of rule_1.md, sentences of its text that can be tried, and limits and other
ways to the same answer that the examples leave out. Prints what differs, and a count."""
import random
import sys
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt

import rule_1 as one

M, ABSENT = one.M, one.ABSENT
OLD = -10**12             # the mark of other rules, here a number like any other
NO_LAYER, NO_LINE, DIFFER, BLANK, NONE = [[M, reason] for reason in range(1, 6)]
MANY = 150                # how many inputs are tried in another way
tally = {'example': [0, 0], 'text': [0, 0], 'own': [0, 0]}


def check(kind, name, got, expected):
    """`example`: a worked example. `text`: another sentence of the words. `own`: worked out by
    hand, or in another way, for this file."""
    ok = got == expected
    tally[kind][not ok] += 1
    if not ok:
        print(f'DIFFERS  {kind}  {name}: program {got}, expected {expected}')


def cells(*values):
    """Known cells from numbers. A cell stays as it is."""
    return [v if isinstance(v, list) else [v, 0] for v in values]


def why(function, *args, **named):
    try:
        function(*args, **named)
    except one.Refused as e:
        return e.reason
    return 'accepted'


r = random.Random(7)

# ================================================================ section 1

check('example', '1: R', [one.nearest(a, 2) for a in (1, -1, -3)], [1, 0, -1])

# ================================================================ section 3


def group(*values, op='>', limit=5, quorum=(1, 2), edge='at_least', gaps='skip', members=None, **more):
    got = one.group_share(cells(*values) if members is None else members, op, limit, quorum, edge, gaps, **more)
    return [got[name] for name in ('n', 'k', 'h', 'share', 'enough')]


check('example', '3.1', group(4, 5, 6), cells(3, 3, 1, 333_333, 0))
check('example', '3.1, ≥', group(4, 5, 6, op='≥'), cells(3, 3, 2, 666_667, 1))
FIVE = [(6,) * h + (5,) * (5 - h) for h in (1, 2, 3)]
check('example', '3.2', [group(*five, quorum=(2, 5))[4] for five in FIVE], cells(0, 1, 1))
check('example', '3.2, above', [group(*five, quorum=(2, 5), edge='above')[4] for five in FIVE], cells(0, 0, 1))
check('example', '3.3', group(6, BLANK, 4), cells(3, 2, 1, 500_000, 1))
check('example', '3.3, strict', group(6, BLANK, 4, gaps='strict'), cells(3, 2, 1, BLANK, BLANK))
for gaps in ('strict', 'skip'):
    check('example', '3.4 ' + gaps, group(NO_LINE, BLANK, gaps=gaps), cells(2, 0, 0, NO_LINE, NO_LINE))
    check('example', '3.5, empty ' + gaps, group(gaps=gaps), cells(0, 0, 0, NONE, NONE))
    check('example', '3.5, absent ' + gaps, group(members=ABSENT, gaps=gaps), [NO_LAYER] * 5)
check('example', '3.6', group(-1, 0, NONE, -1, op='=', limit=-1), cells(4, 3, 2, 666_667, 1))
check('example', '3.7', [group(0, quorum=(0, 1), edge=edge)[4] for edge in ('at_least', 'above')], cells(1, 0))
check('own', '3: a half goes up', group(*[6] * 3 + [5] * 125)[3], [23_438, 0])
check('own', '3: 1 of 3 is a third, though the rounded share is below it', group(6, 5, 5, quorum=(1, 3)), cells(3, 3, 1, 333_333, 1))
check('text', '2: -1,000,000,000,000 is known', group(OLD, op='<'), cells(1, 1, 1, 1_000_000, 1))
check('own', '3: that number as a limit', group(OLD - 1, OLD, OLD + 1, limit=OLD)[:3], cells(3, 3, 1))
check('own', '3: a quorum is taken as it is written', [why(group, 1, quorum=q) for q in ((500, 1_000), (501, 1_002), (0, 0), (-1, 2), (2, 1))], ['accepted'] + ['Argument'] * 4)
check('own', '3: size', [why(group, 1, 2, most_members=n) for n in (2, 1)], ['accepted', 'Size'])
check('own', '3: the comparisons', [[group(x, op=op)[2][0] for x in (4, 5, 6)] for op in '=≠><≥≤'], [[0, 1, 0], [1, 0, 1], [0, 0, 1], [1, 0, 0], [0, 1, 1], [1, 1, 0]])

# ================================================================ section 4


def compact(P, A):
    return one.compactness(*cells(P, A))


check('example', '4.1', compact(4_000_000, 10**10), [113, 0])
check('example', '4.2', compact(6_283_185, 31_415_926_536), [100, 0])
check('example', '4.3', [compact(P, 10**10) for P in (3_988_021, 3_988_022)], cells(112, 113))
check('example', '4.4', [compact(*pair) for pair in ((0, 5), (5, 0), (0, 0), (NO_LINE, BLANK), (BLANK, 0), (5, NO_LAYER))], [[0, 0], NONE, NONE, NO_LINE, BLANK, NO_LAYER])
check('example', '4.5', compact(1_000_000, 10**10), [28, 0])
check('text', '4: bounds of pi', all(low < F(31415926535897932384626433832795028842, 10**37) < high for low, high in map(one.pi_bounds, (2, 4, 8))), True)
PI = F(31415926535897932384626433832795028842, 10**37)
check('own', '4: limits', [why(compact, *pair) for pair in ((10**10, 10**14), (10**10 + 1, 1), (-1, 1), (1, 10**14 + 1), (1, -1))], ['accepted'] + ['Range'] * 4)
for _ in range(MANY):       # the sides of the words with 37 digits, at the first P that gives k and one below
    A, k = r.randint(1, 10**r.randint(1, 14)), r.randint(1, 10**r.randint(1, 4))
    P = isqrt(((2 * k - 1)**2 * PI * A / 100).__floor__()) + 1
    for P in (P - 1, P):
        if 0 < P <= 10**10:
            got, _reason = compact(P, A)
            check('own', '4: both sides', (got == 0 or (2 * got - 1)**2 * PI * A <= 100 * P**2) and (2 * got + 1)**2 * PI * A > 100 * P**2, True)

# ================================================================ section 5

DEGREE = 10**9


def side(x, y, axis='single', centre=(78 * DEGREE, 13 * DEGREE)):
    return one.side_of_centre(*cells(*centre, centre[0] + x, centre[1] + y), axis)


for axis in ('single', 'centre'):
    check('example', '5.1 ' + axis, [side(*way, axis) for way in ((-1, 1), (1, 1), (1, -1), (-1, -1))], cells(8, 2, 4, 6))
check('example', '5.2, single', [side(*way) for way in ((1, 0), (0, -1), (0, 0))], cells(3, 5, 0))
check('example', '5.2, centre', [side(*way, 'centre') for way in ((1, 0), (0, -1), (0, 0))], cells(0, 0, 0))
check('example', '5.3', one.side_of_centre(BLANK, [0, 0], NO_LINE, [0, 0], 'single'), BLANK)
check('text', '5: the date line', side(358 * DEGREE, 0, centre=(-179 * DEGREE, 0)), [3, 0])
check('own', '5: the other two', [side(0, 1), side(-1, 0)], cells(1, 7))
check('own', '5: order', [one.side_of_centre(*cells(*four), 'single') for four in ((0, NO_LINE, BLANK, DIFFER), (0, 0, 0, DIFFER), (0, 0, BLANK, DIFFER))], [NO_LINE, DIFFER, BLANK])

# ================================================================ section 6


def largest(least, top, *areas, those=None, **more):
    got = one.largest_features(cells(*areas) if those is None else those, least, top, **more)
    return [*(got[name] for name in ('features', 'large', 'missing')), got['places'], got['cut']]


SEVEN = [300, 100, 99, 300, BLANK, 300, 500]
check('example', '6.1', largest(100, 2, *SEVEN), [*cells(7, 5, 1), [7, 1], [1, 0]])
check('example', '6.2', largest(100, 5, *SEVEN), [*cells(7, 5, 1), [7, 1, 4, 6, 2], [0, 0]])
check('example', '6.3', largest(101, 9, *SEVEN)[3], [7, 1, 4, 6])
check('example', '6.4, empty', largest(100, 2), [*cells(0, 0, 0), [], [0, 0]])
check('example', '6.4, absent', largest(100, 2, those=ABSENT), [*[NO_LAYER] * 3, [], NO_LAYER])
check('example', '6.5', largest(100, 0, *SEVEN), [*cells(7, 5, 1), [], [0, 0]])
check('own', '6: `cut` beside the ties', [largest(100, top, *SEVEN)[4][0] for top in range(1, 7)], [0, 1, 1, 0, 0, 0])
check('own', '6: limits', [why(largest, least, top, 1) for least, top in ((0, 0), (10**14, 10**6), (-1, 0), (10**14 + 1, 0), (0, -1), (0, 10**6 + 1))], ['accepted'] * 2 + ['Argument'] * 4)
check('own', '6: size', [why(largest, 1, 1, 1, 2, most_features=n) for n in (2, 1)], ['accepted', 'Size'])

# ================================================================ section 7


def five(*percents):
    return [v if isinstance(v, list) else [v * 10_000, 0] for v in percents] + [[0, 0]] * (5 - len(percents))


def differ(first, second, limit=100, on='distance'):
    return one.landforms(five(*first), five(*second), on, limit)['differ']


def is_about(first, second, D):
    """Whether D, with four places, is the divergence."""
    low, high = one.divergence_bounds([v * 10_000 for v in first] + [0] * (5 - len(first)), [v * 10_000 for v in second] + [0] * (5 - len(second)), 64)
    return one.nearest(low * 10_000) == one.nearest(high * 10_000) == D


check('example', '7.1', [differ((57, 43), (43, 57)), differ((58, 42), (43, 57)), differ((60, 40), (40, 60)), differ((60, 40), (40, 60), on='divergence')], cells(0, 1, 1, 0))
check('example', '7.1, D', [is_about((57, 43), (43, 57), 98), is_about((58, 42), (43, 57), 113), is_about((60, 40), (40, 60), 201)], [True] * 3)
check('example', '7.2', [differ((100,), (0, 100), limit, 'divergence') for limit in (693, 694)], cells(1, 0))
check('example', '7.3', [differ((30, 70), (15, 35), 0, on) for on in ('distance', 'divergence')], cells(0, 0))
check('example', '7.3, not the same', [differ((30, 70), (31, 69), 0, on) for on in ('distance', 'divergence')], cells(1, 1))


def two(*percents):
    got = one.landforms(five(*percents), five(100), 'distance', 100)['watershed']
    return [got[name] for name in ('largest', 'second', 'equal')]


check('example', '7.4', [two(40, 40, 20), two(20, 30, 50), two(30, 10, 30, 30), two(0, 100)], [cells(1, 2, 2), cells(3, 2, 1), cells(1, 3, 3), cells(2, 1, 1)])
got = one.landforms(five(50, NO_LINE, BLANK), five(), 'distance', 100)
check('example', '7.5', [got['differ'], *got['watershed'].values(), *got['tehsil'].values()], [NO_LINE] * 4 + [NONE] * 3)
check('text', '7: D is at most ln 2, with `distance` too', [differ((100,), (0, 100), limit) for limit in (832, 833)], cells(1, 0))
check('text', '7: the same mix at each limit', {tuple(differ((30, 70), (15, 35), limit, on)) for limit in (0, 1, 1_000) for on in ('distance', 'divergence')}, {(0, 0)})
LOW_U = 888_041
for name, u, expected in (('below', LOW_U, 0), ('above', LOW_U + 1, 1)):        # one unit apart, beside D = 1/100
    check('own', '7: just ' + name + ' the limit', one.landforms(cells(u, 500_000, 0, 0, 0), cells(500_000, 500_000, 0, 0, 0), 'distance', 100)['differ'], [expected, 0])
E_LOW = sum(F(1, factorial(n)) for n in range(60))


def by_powers(p, q, on, limit):
    """D > t as a comparison of a product of powers with a power of e: no logarithm is needed."""
    S, T = sum(p), sum(q)
    left_a = left_b = 1
    for a, b in zip(p, q):
        for w in (a * T, b * S):
            left_a, left_b = left_a * (2 * w)**w, left_b * (a * T + b * S)**w      # 0**0 is 1
    # 2 S T D > 2 S T t, and t is a fraction of 1,000 or of 1,000,000
    t = F(limit, 1_000)**(2 if on == 'distance' else 1) * 2 * S * T
    e = F((E_LOW * 10**60).__floor__(), 10**60)
    low, high = [x**t.numerator for x in (e, e + F(1, 10**59))]
    left = F(left_a, left_b)**t.denominator
    assert left > high or left < low
    return int(left > high)


for _ in range(MANY):       # sums up to 5, or else the powers get too long
    p, q = ([0] * 5, [0] * 5)
    for those in (p, q):
        for _n in range(r.randint(1, 5)):
            those[r.randrange(5)] += 1
    on = r.choice(('distance', 'divergence'))
    middle = one.divergence_bounds(p, q, 40)[0]
    near = isqrt((middle * 10**6).__floor__()) if on == 'distance' else (middle * 1_000).__floor__()
    limit = r.choice((near, near + 1, 100, 1_000))
    if limit % 20 and on == 'distance':
        limit = (limit + 10) // 20 * 20
    if limit:
        check('own', '7: with powers of e', one.landforms(cells(*p), cells(*q), on, limit)['differ'], [by_powers(p, q, on, limit), 0])

# ================================================================ section 8


def parts(*areas, whole, op='≥', limit=20):
    got = one.parts_and_rest(cells(*areas), cells(whole)[0], op, limit)
    return [got[name] for name in ('sum', 'alert', 'rest', 'over', 'shares', 'share_of_sum', 'share_of_rest')]


check('example', '8.1', parts(10, 20, 5, whole=60), [*cells(35, 1, 25, 0), cells(166_667, 333_333, 83_333), *cells(583_333, 416_667)])
check('example', '8.2', parts(10, 15, whole=20), [*cells(25, 1, 0, 1), cells(500_000, 750_000), *cells(1_250_000, 0)])
check('example', '8.3', [parts(x, whole=100)[1] for x in (19, 20, 21)], cells(0, 1, 1))
check('example', '8.3, >', [parts(x, whole=100, op='>')[1] for x in (19, 20, 21)], cells(0, 0, 1))
check('example', '8.4', parts(BLANK, 5, NO_LINE, whole=20), [*[BLANK] * 4, [BLANK, [250_000, 0], NO_LINE], BLANK, BLANK])
check('example', '8.5', parts(10, BLANK, whole=NO_LINE), [*[BLANK] * 4, [NO_LINE, BLANK], BLANK, BLANK])
check('example', '8.6', parts(10, 15, whole=NO_LINE), [*cells(25, 1), NO_LINE, NO_LINE, [NO_LINE] * 2, NO_LINE, NO_LINE])
check('example', '8.7', parts(0, whole=0), [*cells(0, 0, 0, 0), [NONE], NONE, NONE])
check('example', '8.7, 3 and 0', parts(3, whole=0), [*cells(3, 0, 0, 1), [NONE], NONE, NONE])
check('example', '8.8', parts(1, 1, whole=3)[4:], [cells(333_333, 333_333), *cells(666_667, 333_333)])
check('own', '8: a half goes up', parts(3, whole=128)[4:], [cells(23_438), *cells(23_438, 976_563)])
check('own', '8: the number of parts and the limit', [why(parts, *[1] * n, whole=1, limit=limit) for n, limit in ((1, 10**16), (100, 0), (0, 20), (101, 20), (1, 10**16 + 1))], ['accepted'] * 2 + ['Size'] * 2 + ['Argument'])

# ================================================================ section 9


def drought(*lines, weeks=5, edge='at_least', gaps='strict', limit=200, ratio='sums', on='percent'):
    return one.drought_years([cells(*line) for line in lines], weeks, edge, gaps, limit, ratio, on)


def beside(got):
    return [got[name] for name in ('less', 'strong', 'percent', 'harder')]


FIGURES = 'mean_a', 'sign', 'mean_b', 'part', 'drop'
L = (3, 2, 1000, 500), (4, 0, 1200, 900), (0, 0, 1300, 800)
got = drought(*L)
check('example', '9.1', [got['drought']['years'], got['drought']['mean_a'], got['other']['years'], got['other']['mean_a'], *beside(got)[:3]], [1, [1000, 0, 1], 2, [1250, 0, 2], *cells(250, 1, 200_000)])
check('example', '9.2', [drought(*L, limit=limit)['strong'] for limit in (249, 250, 251)], cells(1, 0, 0))
check('example', '9.3', [got[group]['part'][:2] for group in ('drought', 'other')], cells(500_000, 680_000))
years = drought(*L, ratio='years')
check('example', '9.3, years', [years[group]['part'][:2] for group in ('drought', 'other')], cells(500_000, 682_692))
check('example', '9.4', [got['drought']['drop'][:2], got['other']['drop'][:2], got['harder']], cells(500_000, 320_000, 1))
got = drought(*L, edge='above')
check('example', '9.5', [got['drought']['years'], *(got['drought'][name] for name in FIGURES), *beside(got), got['other']['years'], got['other']['mean_a']], [0, *[NONE + [0]] * 5, *[NONE] * 4, 3, [1167, 0, 3]])
PAIR = (8, 0, 100, 50), (0, 0, 200, 120)
check('example', '9.6', [drought(*PAIR, on=on)['harder'] for on in ('percent', 'amount')], cells(1, -1))
got = drought(*L, (1, BLANK, 9, 9))
check('example', '9.7', [got[group][name][:2] for group in ('drought', 'other') for name in FIGURES] + beside(got), [BLANK] * 14)
got, before = drought(*L, (1, BLANK, 9, 9), gaps='skip'), drought(*L)
check('example', '9.7, skip', [got['apart'], {**got, 'apart': 0}], [1, before])
GAP = (3, 2, 1000, 500), (4, 0, NO_LINE, 900), (0, 0, 1300, 800)
got = drought(*GAP)
check('example', '9.8', [got['drought']['mean_a'][:2], got['other']['mean_a'][:2], got['other']['mean_b'][:2]], [[1000, 0], NO_LINE, [850, 0]])
check('example', '9.8, skip', drought(*GAP, gaps='skip')['other']['mean_a'], [1300, 0, 1])
check('example', '9.8, used years', [drought(*GAP, gaps=gaps)['other']['mean_a'][2] for gaps in ('strict', 'skip')], [1, 1])
check('example', '9.9', [drought((0, 0, 0, 10), (0, 0, 100, 50), ratio=ratio)['other']['part'] for ratio in ('sums', 'years')], [[600_000, 0, 2], [500_000, 0, 2]])
check('example', '9.10', [drought((0, 0, 0, 0), ratio=ratio)['other']['part'][:2] for ratio in ('sums', 'years')], [NONE] * 2)
check('example', '9.11', [drought(*[(0, 0, a, 0) for a in pair])['other']['sign'][:2] for pair in ((-3, 2), (-2, 2), (0, 1))], cells(-1, 0, 1))
check('example', '9.11, mean', drought((0, 0, -3, 0), (0, 0, 2, 0))['other']['mean_a'][:2], [0, 0])
got = drought((0, 0, BLANK, 1))
check('example', '9.12', [*(got['drought'][name] for name in FIGURES), got['other']['mean_a'], *beside(got)], [NONE + [0]] * 5 + [BLANK + [0]] + [NONE] * 4)
got = drought((BLANK, 1, 1, 1), gaps='skip')
check('example', '9.13', [got['apart'], *(got[group][name] for group in ('drought', 'other') for name in FIGURES), *beside(got)], [1] + [NONE + [0]] * 10 + [NONE] * 4)
check('example', '9.14', drought((0, 0, -999_999_999_999, 0), (0, 0, -1_000_000_000_001, 0))['other']['mean_a'], [OLD, 0, 2])
check('text', '9: used years beside figures that are M by the weeks', [drought(*L, (1, BLANK, 9, 9))[group]['mean_a'] for group in ('drought', 'other')], [BLANK + [1], BLANK + [2]])
check('own', '9: no answer needs a mean above 0', [drought((5, 0, -5, 0), (0, 0, a, 0))['percent'] for a in (0, 1, -1)], [NONE, [6_000_000, 0], NONE])
check('own', '9: skip, and a group in which every year has a gap', [drought((5, 0, BLANK, 1), (5, 0, 1, NO_LINE), gaps='skip')['drought'][name] for name in FIGURES], [[1, 0, 1], [1, 0, 1], [1, 0, 1], BLANK + [0], BLANK + [0]])
check('own', '9: harder with `amount` and nothing above 0', [drought((5, 0, -5, 0), (0, 0, 0, b), on='amount')['harder'][0] for b in (4, 5, 6)], [-1, 0, 1])
check('own', '9: no part of a sum below 0', [drought((0, 0, -5, 1), ratio=ratio)['other']['part'] for ratio in ('sums', 'years')], [NONE + [1]] * 2)
check('own', '9: a contrast of 200.4', [beside(drought((5, 0, 0, 0), *[(0, 0, a, 0) for a in (200, 200, 200, 201, 201)]))[:2]], [cells(200, 1)])
check('own', '9: `amount` is for each year', drought((5, 0, 1, 0), (5, 0, 1, 0), (0, 0, 2, 0), on='amount')['harder'], [-1, 0])
check('own', '9: drops that are the same only when rounded', drought((5, 0, 10**8, 1), (0, 0, 10**8, 2))['harder'], [1, 0])
check('own', '9: 200 years', [why(drought, *[(0, 0, 1, 1)] * n) for n in (0, 200, 201)], ['accepted', 'accepted', 'Size'])

# ================================================================ section 10


def ground(balance=1, trend=0, aquifer=1, stage=0, zero='own', flat='own'):
    return one.groundwater(*cells(balance, trend, aquifer, stage), zero, flat)


NINE = list(product((1, 0, -1), (1, 0, -1)))
check('example', '10.1', [ground(*pair)['state'] for pair in NINE], cells(*range(1, 10)))
check('example', '10.2', [ground(*pair, zero='plus', flat='falling')['state'] for pair in NINE], cells(1, 3, 3, 1, 3, 3, 7, 9, 9))
check('example', '10.3', ground(5, NONE)['state'], NONE)
check('example', '10.4', [ground(aquifer=a, stage=s)['extraction'] for a, s in ((1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, BLANK), (0, 3), (0, BLANK), (NO_LINE, BLANK))], cells(1, 2, 3, 4, NONE, BLANK, 0, 0, NO_LINE))
check('own', '10: one of the two', [[ground(*pair, **way)['state'][0] for pair in NINE] for way in ({'zero': 'plus'}, {'flat': 'falling'})], [[1, 2, 3, 1, 2, 3, 7, 8, 9], [1, 3, 3, 4, 6, 6, 7, 9, 9]])
check('own', '10: the balance comes first', ground(NO_LINE, BLANK)['state'], NO_LINE)

# ================================================================ section 11


def table(*watersheds):
    return [[cells(*column) for column in columns] for columns in watersheds]


def latest(those, w=1, sums=((1, 2),), filled='nonzero', years='own', **more):
    got = one.latest_year(those, w, filled, years, [list(columns) for columns in sums], **more)
    return [got['years'], got['figures'], got['sums']]


T = table(([30, 40, 50], [30, 20, 0]), ([5, 5, 5], [0, 0, 0]))
check('example', '11.1', latest(T), [[3, 2], cells(50, 20), cells(70)])
check('example', '11.2', latest(T, filled='known'), [[3, 3], cells(50, 0), cells(50)])
check('example', '11.3', latest(T, years='common'), [[2, 2], cells(40, 20), cells(60)])
check('example', '11.4', latest(T, w=2)[:2], [[3, 2], cells(5, 0)])
check('example', '11.5', latest(table(([30, 40, BLANK], [30, BLANK, BLANK]), ([5, 5, BLANK], [3, 6, BLANK])), filled='known', years='common'), [[2, 2], [[40, 0], BLANK], [BLANK]])
check('example', '11.6', [latest(table(([*pair],)), sums=())[:2] for pair in ((NO_LAYER, NO_LAYER), (NO_LAYER, BLANK), (0, 0))], [[[0], [NO_LAYER]], [[0], [NONE]], [[0], [NONE]]])
check('example', '11.7', latest(table(([NO_LAYER],), ([BLANK],)), sums=())[:2], [[0], [NONE]])
check('example', '11.8', latest(table(([1], [NO_LAYER])), filled='known', years='common'), [[0, 0], [NONE, NO_LAYER], [NONE]])
check('own', '11: a sum of -1,000,000,000,000', latest(table(([OLD // 2], [OLD // 2]))), [[1, 1], cells(OLD // 2, OLD // 2), cells(OLD)])
check('own', '11: a sum names its columns in its own order', latest(table(([1], [NO_LAYER])), years='common', sums=((1, 2), (2, 1))), [[0, 0], [NONE, NO_LAYER], [NONE, NO_LAYER]])
check('own', '11: the cell of another watershed is not taken', latest(table(([1, BLANK],), ([1, 7],)), sums=((1,),)), [[2], [BLANK], [BLANK]])
check('own', '11: the common year is not the first of the two', latest(table(([1, 0, 3], [5, 6, 0])), years='common'), [[1, 1], cells(1, 5), cells(6)])
check('own', '11: no layer in some cells only', latest(table(([BLANK, NO_LAYER],)), sums=())[1], [NONE])
check('own', '11: columns of a sum', [why(latest, T, sums=sums) for sums in ((), ((1,),) * 20, ((1,),) * 21, ((),), ((1, 1),), ((3,),), ((0,),))], ['accepted'] * 2 + ['Size'] * 2 + ['Argument'] * 3)
check('own', '11: size', [why(latest, T, most_watersheds=n) for n in (2, 1)], ['accepted', 'Size'])
check('own', '11: columns and years', [why(latest, [[[[1, 0]] * y] * f], sums=()) for f, y in ((20, 100), (21, 1), (0, 1), (1, 0), (1, 101))], ['accepted'] + ['Size'] * 4)

# ================================================================ section 12


def fraction(v):
    return v if isinstance(v, list) else [[F(v).numerator, F(v).denominator], 0]


def published(*figures, unknown='open'):
    """The figures of one watershed, and the answer as in the table of the examples."""
    figures = [[fraction(v) for v in there] if isinstance(there, tuple) else there if k in (10, 11) else fraction(there) for k, there in enumerate(figures)]
    got, = one.patterns(one.PUBLISHED_KINDS, [figures], one.published_table(hectare=1), unknown)
    return [got['patterns'], got['holding'], got['intensity'], got['unknown']]


SECOND = BLANK, -1, 1, BLANK, F(3, 10), NONE, NO_LINE, 31, 50, 1, (BLANK, 17), (BLANK, 34), NO_LAYER
check('example', '12.1', published(1, -1, 2, 2, F(299, 1000), -1, 31, 30, 51, 0, (10, 18), (34, 5), 99), [cells(1, 1, 1, 0, 1, 0, 1, 1), [2, 2, 2, 1, 1, 0, 2, 1], 4, 0])
check('example', '12.2', published(*SECOND), [cells(BLANK, 0, 0, NO_LINE, 0, 1, BLANK, NO_LAYER), [1, 0, 0, 1, 0, 1, 1, 0], 1, 2])
check('example', '12.3', published(4, -1, 2, BLANK, NONE, 0, 31, 31, BLANK, NO_LAYER, (), 1, 100), [cells(1, BLANK, 0, 1, BLANK, NO_LAYER, 0, 0), [2, 1, 0, 2, 0, 0, 0, 0], 2, 3])
check('example', '12.4', published(*SECOND, unknown='fails'), [cells(0, 0, 0, 0, 0, 1, 0, 0), [1, 0, 0, 1, 0, 1, 1, 0], 1, 0])


def condition(there, op='>', limit=(5, 1), kind='any', unknown='open'):
    there = [fraction(v) for v in there] if isinstance(there, tuple) else there if kind == 'any' else fraction(there)
    got, = one.patterns([kind], [[there]], [{'counted': 1, 'conditions': [[1, op, list(limit)]]}], unknown)
    return got['patterns'][0]


for op, expected in {'=': (0, 1, 0), '≠': (1, 0, 1), '>': (0, 0, 1), '<': (1, 0, 0), '≥': (0, 1, 1), '≤': (1, 1, 0)}.items():
    check('example', '12.5 ' + op, [condition(v, op, kind='one') for v in (4, 5, 6)], cells(*expected))
check('example', '12.6', [condition(there) for there in ((BLANK, 6), (BLANK, 5, NO_LINE), (), 2, (5,))], [[1, 0], BLANK, [0, 0], NO_LINE, [0, 0]])
check('text', '12: a mean of 29.999 percent is below 30', condition(F(29_999, 100_000), '<', (30, 100), 'one'), [1, 0])
check('text', '12: 1/2 and 2/4', condition([[1, 2], 0], '=', (2, 4), 'one'), [1, 0])
check('text', '12: 30 ha in cm²', one.published_table()[3]['conditions'][0][2], [3_000_000_000, 1])
got = one.patterns(['one'], [[fraction(1)]], [{'counted': 1, 'conditions': [[1, '=', [1, 1]]] * 2}] * 2, 'open')
check('text', '12: twice in a pattern and in the table', got, [{'patterns': cells(1, 1), 'holding': [2, 2], 'intensity': 2, 'unknown': 0}])
got, = one.patterns(['one', 'one'], [[BLANK, NO_LAYER]], [{'counted': 0, 'conditions': [[a, '=', [1, 1]], [b, '=', [1, 1]]]} for a, b in ((1, 2), (2, 1))], 'open')
check('own', '12: the first unknown condition in the order of the table', got, {'patterns': [BLANK, NO_LAYER], 'holding': [0, 0], 'intensity': 0, 'unknown': 0})
check('own', '12: no watershed, and no pattern', [one.patterns(['one'], [], [], 'open'), one.patterns(['one'], [[fraction(1)]], [], 'open')], [[], [{'patterns': [], 'holding': [], 'intensity': 0, 'unknown': 0}]])
check('own', '12: neighbours of 1 that floating point does not tell apart', [condition([[10**300 - 1, 10**300], 0], op, (1, 1), 'one')[0] for op in '=<'], [0, 1])


def refused(*, figures=1, kinds=('one',), there=((1, 0),), conditions=((1, '=', (1, 1)),), counted=1, unknown='open', table=None, **more):
    pattern = {'counted': counted, 'conditions': [[n, op, list(limit)] for n, op, limit in conditions]}
    return why(one.patterns, list(kinds), [[fraction(1)] * figures] if there == ((1, 0),) else there, [pattern] if table is None else [pattern] * table, unknown, **more)


ONE = (1, '=', (1, 1))
check('own', '12: arguments', [refused(**way) for way in ({}, {'counted': 2}, {'unknown': 'no'}, {'kinds': ('all',)}, {'conditions': ((0, '=', (1, 1)),)}, {'conditions': ((2, '=', (1, 1)),)}, {'conditions': ((1, '==', (1, 1)),)}, {'conditions': ((1, '=', (1, 0)),)}, {'conditions': ((1, '=', (10**300 + 1, 1)),)}, {'conditions': ((1, '=', (1, 10**300 + 1)),)}, {'conditions': ((1, '=', (OLD, 1)),)})], ['accepted'] + ['Argument'] * 9 + ['accepted'])
check('own', '12: sizes', [refused(**way) for way in ({'conditions': ()}, {'conditions': (ONE,) * 20}, {'conditions': (ONE,) * 21}, {'table': 100}, {'table': 101}, {'most_watersheds': 0}, {'most_figures': 0}, {'kinds': ('one',) * 1_000, 'figures': 1_000}, {'kinds': ('one',) * 1_001, 'figures': 1_001}, {'kinds': ('any',), 'there': [[[fraction(1)] * 10_001]]}, {'kinds': ('any',), 'there': [[[fraction(1)] * 10_000]]})], ['Size', 'accepted', 'Size', 'accepted', 'Size', 'Size', 'Size', 'accepted', 'Size', 'Size', 'accepted'])
check('own', '12: ranges', [refused(kinds=('any',), there=[[there]]) for there in (0, 1, 5, 6, [[[OLD, 1], 0]], [[M, 4]], [[[1, 0], 0]], [[[OLD, 1], 4]], [[[1, 1], 4]], [[M, 0]], [[M, 6]], [[[10**300 + 1, 1], 0]])], ['Range', 'accepted', 'accepted', 'Range', 'accepted', 'accepted'] + ['Range'] * 6)
check('own', '12: -1,000,000,000,000 as a value and a limit', [condition([[2 * OLD, 2], 0], op, (OLD, 1), 'one')[0] for op in '=<'], [1, 0])

# ================================================================ section 13

check('example', '13: a member and a quorum', [why(group, 10**14 + 1), why(group, 10**14 + 1, quorum=(2, 1))], ['Range', 'Argument'])
check('example', '13: no part', [why(parts, whole=1, limit=limit) for limit in (-1, 20)], ['Argument', 'Size'])
check('example', '13: one landform', why(one.landforms, five(1)[:1], five(1), 'distance', 100), 'Size')
check('example', '13: a stage of 5', why(ground, aquifer=0, stage=5), 'Range')
check('example', '13: compactness', [why(compact, 10**10, 10**14), why(compact, -1, 1)], ['accepted', 'Range'])
check('example', '13: a latitude', why(one.side_of_centre, BLANK, [90 * DEGREE + 1, 0], [0, 0], [0, 0], 'single'), 'Range')
check('example', '13: a watershed that is not there', [why(latest, T, w=3), why(latest, [], sums=()), why(latest, [], w=0, sums=())], ['Argument'] * 3)
check('text', '13: inputs that play no part', [why(group, members=ABSENT, limit=10**14 + 1), refused(kinds=('one', 'one'), there=[[fraction(1), [[1, 1], 1]]])], ['Argument', 'Range'])
check('own', '13: size before range', [why(parts, *[-1] * n, whole=1) for n in (100, 101)], ['Range', 'Size'])
check('own', '13: -1,000,000,000,000 with a reason', [why(ground, cell) for cell in ([OLD, 0], [OLD, 4], [M, 0], [M, 4])], ['accepted', 'Range', 'Range', 'accepted'])
check('own', '13: cells', [why(compact, cell, 1) for cell in ([M, 0], [1, 1], [M, 6], [M, -1], [1, 6], [M, 1], [1, 0])], ['Range'] * 5 + ['accepted'] * 2)

for kind, name in (('example', 'the worked examples'), ('text', 'other sentences of the words'), ('own', 'worked out by hand, or in another way')):
    good_ones, bad_ones = tally[kind]
    print(f'{good_ones:5} of {good_ones + bad_ones} checks agree: {name}')
sys.exit(any(bad_ones for _good, bad_ones in tally.values()))
