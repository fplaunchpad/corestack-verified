"""The worked examples of rule_4.md, with all their figures. Prints which agree."""
import sys

from image_labels import *

good = bad = 0
M = None


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def of(question, **arguments):
    """The parts of the answer in their order, or the name of the refusal."""
    found = answer({'question': question, **arguments})
    return found.get('refused') or tuple(found.values())


# ---------------------------------------------------------------- 1 to 4, a vote
for number, ranges, pairs in (
        (1, [(-FIGURE, -16_000_001)], ((-16_000_001, 1), (-16_000_000, 0), (0, 0), (M, M))),
        (2, [(51, 92)], ((50, 0), (51, 1), (92, 1), (93, 0))), (3, [(6, 6), (13, 13)], ((6, 1), (7, 0), (13, 1))),
        (4, [(1, 4), (3, 9)], ((3, 1),))):
    for v, expected in pairs:
        check_that(f'{number} {v}', of('vote', v=v, ranges=ranges), (expected,))
for v, ranges, expected in ((1, [], 'Size'), (1, [(2, 1)], 'Range'), (FIGURE + 1, [(2, 1)], 'Range'), (FIGURE + 1, [(1, 2)], 'Value')):
    check_that(f'4 {v} {ranges}', of('vote', v=v, ranges=ranges), expected)

# ---------------------------------------------------------------- 5 to 13, votes counted
ALL_DIFFER = {'no': (0, 0), 'skip': (0, 0), 'sure': (M, 4), 'all': (M, 3)}
for number, votes, needs, expected in (
        (5, [1, 1, 1, 0], [3] * 4, {gap: (1, 0, 3, 1, 0, 3) for gap in GAPS}),
        (6, [1, 1, 0, M], [3] * 4, {gap: (*start, 2, 1, 1, 3) for gap, start in ALL_DIFFER.items()}),
        (7, [1, 1, M, M], [3] * 4, {'skip': (0, 0, 2, 0, 2, 3)}), (7, [1, 1, M, M], [1, 2, 2, 3], {'skip': (1, 0, 2, 0, 2, 2)}),
        (8, [1, 0, 0, M], [3] * 4, {'sure': (0, 0, 1, 2, 1, 3)}),
        (9, [1, 1, 1, M], [3] * 4, {**{gap: (1, 0, 3, 0, 1, 3) for gap in ('no', 'skip', 'sure')}, 'all': (M, 3, 3, 0, 1, 3)}),
        (10, [M] * 4, [3] * 4, {'no': (0, 0, 0, 0, 4, 3), 'skip': (M, 2, 0, 0, 4, M), 'sure': (M, 4, 0, 0, 4, 3), 'all': (M, 3, 0, 0, 4, 3)}),
        (11, [], [], {gap: (M, 1, 0, 0, 0, M) for gap in GAPS}), (12, [M] * 4, [5] * 4, {'sure': (0, 0, 0, 0, 4, 5)}),
        (13, [1] * 101, [1] * 101, {'no': 'Size'}), (13, [1], [1, 1], {'no': 'Size'}), (13, [2], [0], {'no': 'Need'}),
        (13, [2], [1], {'no': 'Vote'}), (13, [1] * 100, [100] * 100, {gap: (1, 0, 100, 0, 0, 100) for gap in GAPS})):
    for gap, result in expected.items():
        check_that(f'{number} {votes[:4]} {needs[:4]} {gap}', of('votes', votes=votes, needs=needs, gap=gap), result)

# ---------------------------------------------------------------- 14 to 27, steps
CROPS_AND_TREES = [([5], 1, 'least', 30_000_000, 6, 'stay'), ([5], 2, 'below', 150_000, 7, 'stay'), ([6], 2, 'below', 300_000, 7, 'stay')]
BUILT = [([0], 1, 'equal', 6, 1, 'drop'), ([1], 2, 'above', 250_000, 0, 'stay'), ([1], 3, 'above', 500_000, 0, 'stay')]
BARREN = [([0], 1, 'equal', 7, 7, 'drop')]
SHRUBS = [([8], 1, 'equal', 5, 12, 'stay')]
WATER_4 = [([2, 3, 4], 1, 'below', 150_000, 0, 'stay')]


def steps(name, start, figures, of_which, label, last=None, states=None, distances=None):
    found = answer({'question': 'steps', 'start': start, 'figures': figures, 'steps': of_which})
    expected = {'label': label, 'last': last, 'states': states, 'distances': distances}
    expected = {part: v for part, v in expected.items() if v is not None or part == 'label'}
    check_that(name, {part: found[part] for part in expected}, expected)


steps('14', 5, [30_000_000, 200_000], CROPS_AND_TREES, 7, 3, [2, 0, 2], [0, M, -100_000])
steps('15', 5, [29_999_999, 200_000], CROPS_AND_TREES, 5, 0, [1, 1, 0], [-1, 50_000, M])
steps('16', 5, [10_000_000, 149_999], CROPS_AND_TREES, 7, 2, [1, 2, 0])
steps('16 0.15', 5, [10_000_000, 150_000], CROPS_AND_TREES, 5)
steps('17', 6, [45_000_000, 300_000], CROPS_AND_TREES, 6, None, [0, 0, 1], [M, M, 0])
steps('17 0.299999', 6, [45_000_000, 299_999], CROPS_AND_TREES, 7, None, [0, 0, 2])
steps('18 slope M', 5, [M, 200_000], CROPS_AND_TREES, 5, 0, [3, 1, 0])
steps('18 green M', 5, [30_000_000, M], CROPS_AND_TREES, 6, 1, [2, 0, 3])
steps('18 start 7', 7, [45_000_000, 900_000], CROPS_AND_TREES, 7, None, [0, 0, 0])
steps('18 start M', M, [45_000_000, 900_000], CROPS_AND_TREES, M, 0, [5, 5, 5])
steps('19', 0, [6, 250_000, 500_000], BUILT, 1, 1, [2, 1, 1], [0, 0, 0])
steps('19 0.250001', 0, [6, 250_001, 900_000], BUILT, 0, 2, [2, 2, 0])
steps('19 wet index M', 0, [6, M, 500_001], BUILT, 0, 3, [2, 3, 2])
steps('19 both M', 0, [6, M, M], BUILT, 1, None, [2, 3, 3])
steps('20', 0, [5, 0, 0], BUILT, 0, 0, [1, 0, 0])
steps('20 usual M', 0, [M, 0, 0], BUILT, M, 1, [4, 5, 5])
for usual, label in ((7, 7), (6, 0), (M, M)):
    steps(f'21 {usual}', 0, [usual], BARREN, label)
for start, usual, label, state in ((8, 5, 12, 2), (9, 5, 9, 0), (8, M, 8, 3), (12, 5, 12, 0)):
    steps(f'22 {start} {usual}', start, [usual], SHRUBS, label, None, [state])
for start, index, label, state in ((3, 149_999, 0, 2), (3, 150_000, 3, 1), (3, M, 3, 3), (0, -900_000, 0, 0)):
    steps(f'23 {start} {index}', start, [index], WATER_4, label, None, [state])
for test, label in (('below', 8), ('most', 12), ('above', 8), ('least', 12), ('equal', 12)):
    steps(f'24 {test}', 8, [5], [([8], 1, test, 5, 12, 'stay')], label)
steps('25', 4, [], [], 4, 0, [], [])
steps('26', 5, [1], [([5], 1, 'equal', 1, 5, 'stay')], 5, 1, [2])
EMPTY, FAR = [([], 1, 'equal', 1, 5, 'stay')], FIGURE + 1
for name, start, figures, which, expected in (
        ('256 and 101 figures', 256, [0] * 101, [], 'Size'), ('256 and a figure', 256, [FAR], [], 'Label'),
        ('a figure and an empty among', 5, [FAR], EMPTY, 'Figure'), ('an empty among', 5, [1], EMPTY, 'Step'),
        ('figure 2 of one', 5, [1], [([5], 2, 'equal', 1, 5, 'stay')], 'Step')):
    check_that('27 ' + name, of('steps', start=start, figures=figures, steps=which), expected)
steps('27 the largest distance', 5, [FIGURE], [([5], 1, 'above', -FIGURE, 6, 'stay')], 6, 1, [2], [2 * FIGURE])


# ---------------------------------------------------------------- 28 to 33, centres
def centre(series, centres, leave=(10,), least=3):
    """Class, reason, place, D, class of the next, D of the next, k."""
    return of('centre', series=series, centres=centres, leave=leave, least=least)


A, B, C, E = (8, [2, 4, 5]), (9, [2, 4, 7]), (8, [0, 4, 6]), (10, [2, 4, 6])
SERIES = [2, 4, 6]
check_that('28 distances', [centre(SERIES, [c])[3] for c in (A, B, C)], [1, 1, 4])
check_that('28', centre(SERIES, [A, B, C, E]), (8, 0, 1, 1, 9, 1, 3))
check_that('28 leave 12', centre(SERIES, [A, B, C, E], leave=[12]), (10, 0, 4, 0, 8, 1, 3))
check_that('28 B before A', centre(SERIES, [B, A]), (9, 0, 1, 1, 8, 1, 3))
check_that('29', centre([2, M, 6], [A, B, C, E]), (M, 1, M, M, M, M, 2))
check_that('29 least 2', centre([2, M, 6], [A, B, C, E], least=2), (8, 0, 1, 1, 9, 1, 2))
check_that('29 all M', centre([M] * 3, [A, B, C, E], least=1), (M, 1, M, M, M, M, 0))
GAPPED = [(9, [2, M, 7]), (8, [2, 4, 0])]
check_that('30', centre(SERIES, GAPPED), (8, 0, 2, 36, M, M, 3))
check_that('30 least 2', centre([2, M, 6], GAPPED, least=2), (9, 0, 1, 1, 8, 36, 2))
for centres in ([], [E]):
    check_that(f'31 {len(centres)}', centre(SERIES, centres), (M, 2, M, M, M, M, 3))
check_that('32', centre([10**6] * 1000, [(8, [-10**6] * 1000)])[3], 4 * 10**15)
for name, series, centres, least, expected in (
        ('n = 0', [], [], 1, 'Size'), ('a class', [10**6 + 1], [(256, [0])], 1, 'Class'), ('a value', [10**6 + 1], [], 1, 'Value'),
        ('a value and least', [10**6 + 1], [], 2, 'Value'), ('least', [0], [], 2, 'Least')):
    check_that('33 ' + name, centre(series, centres, least=least), expected)


# ---------------------------------------------------------------- 34 to 39, water
def of_water(radar, wet, index=200_000, gap='skip', dry='drop'):
    """Label, last, states, distances, seasons. The distances are not in the examples."""
    found = of('water', radar=radar, wet=wet, index=index, gap=gap, dry=dry)
    return found if isinstance(found, str) else (*found[:3], found[4])


NO, YES, NOT = [0] * 4, [1] * 4, [M] * 4
check_that('34', of_water([1, 1, 1, 0], [1, 1, 0, 0, 0, 0, 0, 1]), (3, 2, [2, 2, 1, 1], [1, 1, 0]))
check_that('35 rabi', of_water(NO, [1, 1, 0, 0] + NO)[::3], (3, [0, 1, 0]))
check_that('35 zaid', of_water(NO, NO + [0, 0, 1, 1])[::3], (4, [0, 0, 1]))
check_that('36', of_water(NOT, YES + YES), (M, 1, [4, 5, 5, 5], [M, 1, 1]))
check_that('36 stay', of_water(NOT, YES + YES, dry='stay'), (4, 3, [3, 2, 2, 1], [M, 1, 1]))
check_that('37', of_water([1, 1, M, M], NO + NO)[::2], (0, [1, 1, 1, 0]))
check_that('37 seasons', of_water([1, 1, M, M], NO + NO)[3], [0, 0, 0])
check_that('37 sure', of_water([1, 1, M, M], NO + NO, gap='sure'), (M, 1, [4, 5, 5, 5], [M, 0, 0]))
check_that('38', of_water(YES, NOT + NOT, index=100_000), (0, 4, [2, 3, 3, 2], [1, M, M]))
check_that('38 index M', of_water(YES, [1, 1, 0, 0] + NO, index=M)[::2], (3, [2, 2, 1, 3]))
check_that('39', of_water([2, 0, 0, 0], NO + NO, index=FAR), 'Vote')
check_that('39 index', of_water(NO, NO + NO, index=FAR), 'Figure')


# ---------------------------------------------------------------- 40 to 44, trees
def of_trees(y, glc0=M, glc1=M, world=M, sat=M, **more):
    """Answer, reason, need, the three votes."""
    found = answer({'question': 'trees', 'y': y, 'glc0': glc0, 'glc1': glc1, 'world': world, 'sat': sat, 'last': 2022,
                    'from_world': 2015, 'from_sat': 2017, 'needs': [1, 2, 2], 'bands': 'all', 'gap': 'no', **more})
    return found.get('refused') or tuple(found[part] for part in ('answer', 'reason', 'need', 'products'))


OUT = 'out'
check_that('40', of_trees(2014, 60, 10), (1, 0, 1, [1, OUT, OUT]))
check_that('40 2015', of_trees(2015, 60, 10, 5), (0, 0, 2, [1, 0, OUT]))
check_that('40 world 1', of_trees(2015, 60, 10, 1)[0], 1)
for gap, expected in (('no', (0, 0, 2)), ('skip', (1, 0, 1)), ('sure', (M, 4, 2))):
    check_that(f'41 {gap}', of_trees(2015, 60, 60, M, gap=gap)[:3], expected)
check_that('42', of_trees(2017, 60, 60, 1, 8)[:3], (1, 0, 2))
check_that('42 IndiaSat alone', of_trees(2017, 10, 10, 4, 13)[0], 0)
check_that('42 2022', of_trees(2022, 10, 60, 1, 13)[::3], (1, [0, 1, 1]))
check_that('42 2023', of_trees(2023, 60, 60, 1, 8)[::3], (0, [OUT, 1, 0]))
check_that('42 2023 sat 6', of_trees(2023, 60, 60, 1, 6)[0], 1)
check_that('43', of_trees(2014, 60, M)[::3], (0, [M, OUT, OUT]))
check_that('43 bands sure', of_trees(2014, 60, M, bands='sure')[0], 1)
check_that('43 both sure', of_trees(2014, 10, M, bands='sure', gap='sure')[:2], (M, 4))
check_that('44', of_trees(2014, 60, 60, last=2010), (M, 1, M, [OUT] * 3))
check_that('44 refused', [of_trees(1999, 256), of_trees(2014, sat=256), of_trees(2014, world=256), of_trees(2014, needs=[1, 2, 4])],
           ['Year', 'Class', 'Class', 'Need'])

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
