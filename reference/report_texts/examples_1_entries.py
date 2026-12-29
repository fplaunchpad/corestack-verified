"""Every worked example of the sections 15, 16 and 17 of rule_1.md, sentences of these sections and of
section 13 that can be tried, and examples that were worked out by hand from the words for this file.
Prints what differs, and a count."""
import sys

from rule_1_entries import M, answer

NO_LAYER, NO_LINE, DIFFER, BLANK, NONE = [[M, reason] for reason in range(1, 6)]
USUAL = 384_145_882
tally = {'example': [0, 0], 'text': [0, 0], 'own': [0, 0]}


def check(kind, name, got, expected):
    """`example`: a worked example. `text`: another sentence of the words. `own`: worked out by hand."""
    ok = got == expected
    tally[kind][not ok] += 1
    if not ok:
        print(f'DIFFERS  {kind}  {name}: program {got}, expected {expected}')


def cells(*values):
    """Known cells from numbers. A cell stays as it is."""
    return [v if isinstance(v, list) else [v, 0] for v in values]


def why(q):
    got = answer(q)
    return got['refused'] if isinstance(got, dict) and 'refused' in got else 'accepted'


# ================================================================ section 15

def rows_question(how, *rows, scale=1, gaps='skip', crit=USUAL, c=None):
    """An entry is a number, a cell, or a tuple of two of them."""
    those = [[cells(*entry) if isinstance(entry, tuple) else cells(entry) for entry in row] for row in rows]
    if c is None:
        c = next((len(entry) for row in those for entry in row), 1)
    return {'question': 'rows', 'c': c, 'how': how, 'gaps': gaps, 'scale': scale, 'crit': crit, 'rows': those}


def row(how, *entries, **more):
    return answer(rows_question(how, entries, **more))[0]


def full(value, A, B, k):
    return [value, 0, A, B, 0, k]


def gone(reason, k):
    return [M, reason, M, M, reason, k]


check('example', '15.1 mean', row('mean', 1, 2), full(2, 3, 2, 2))
check('example', '15.1 total', row('total', 1, 2), full(3, 3, 1, 2))
check('example', '15.2 mean', row('mean', (60, 1), (20, 3)), full(30, 120, 4, 2))
check('example', '15.2 total', row('total', (60, 1), (20, 3)), full(120, 120, 1, 2))
WATER = (30, 100), (20, 0), (10, 20)
check('example', '15.3 ratio', row('ratio', *WATER, scale=100), full(50, 60, 120, 3))
check('example', '15.3 ratios', row('ratios', *WATER, scale=100), full(40, 1600, 4000, 3))
check('example', '15.4', row('frequent', 3, 1, 3, 1, 2), full(1, 1, 1, 5))
check('example', '15.5', row('trend', 1, 2, 3, 4, 5), full(1, 1, 1, 5))
check('example', '15.5, 5 before 4', row('trend', 1, 2, 3, 5, 4), full(0, 0, 1, 5))
check('example', '15.5, four', row('trend', 1, 2, 3, 4), gone(5, 4))
check('example', '15.6', row('trend', 1, 1, 2, 3, 4), full(1, 1, 1, 5))
check('example', '15.7 trend', row('trend', 5, -1, -1, -1, -1), full(0, 0, 1, 5))
check('example', '15.7 level', row('level', 5, -1, -1, -1, -1), full(-1, -1, 1, 5))
check('example', '15.8', row('mean', 1, BLANK, 3), full(2, 4, 2, 2))
check('example', '15.8 strict', row('mean', 1, BLANK, 3, gaps='strict'), gone(4, 2))
check('example', '15.9 nothing', row('total'), gone(5, 0))
check('example', '15.9 blank, no line', row('total', BLANK, NO_LINE), gone(4, 0))
check('example', '15.10', row('mean', (5, 0)), gone(5, 1))
check('example', '15.10, a weight of -1', why(rows_question('mean', [(10, 3), (0, -1)])), 'Argument')

check('own', '15: a half goes up, also below 0', [row('mean', a, b)[0] for a, b in ((0, 1), (-1, 0), (-2, -1))], [1, 0, -1])
check('own', '15: `total` with weights and a missing one', row('total', (2, 3), (5, NO_LINE), (-4, 1)), full(2, 2, 1, 2))
check('own', '15: `strict`, x before y and entry by entry', row('total', (2, 3), (5, NO_LINE), (BLANK, NO_LAYER), gaps='strict'), gone(2, 1))
check('own', '15: a missing cell comes before a weight of 0', row('mean', (BLANK, 0), (1, 0), gaps='strict'), gone(4, 1))
check('own', '15: `skip`, and then a weight of 0', row('mean', (BLANK, 1), (1, 0)), gone(5, 1))
check('own', '15: `ratios` with a y of 0 only', row('ratios', (3, 0), (4, 0)), gone(5, 2))
check('own', '15: `ratios` of 1/2, 2/3 and 3/4, A = 12 + 16 + 18', row('ratios', (1, 2), (2, 3), (3, 4), scale=24), full(15, 46, 72, 3))
check('own', '15: `ratios` with `c` = 1 is the mean', row('ratios', 1, 2, 6), full(3, 9, 3, 3))
check('own', '15: `level` is strict with `skip`, and gives k', row('level', 1, 1, NO_LINE, 1, 1, 1, 1), gone(2, 6))
check('own', '15: `trend` skips', row('trend', 1, 2, BLANK, 3, 4, 5), full(1, 1, 1, 5))
check('own', '15: a gap comes before too few values', row('trend', 1, 2, DIFFER, 3, gaps='strict'), gone(3, 3))
check('own', '15: too few after the gaps are left out', row('trend', 1, 2, DIFFER, 3, 4), gone(5, 4))
# 1 to 5: S = 10, V = 300, 18 * 81 * 10^8 / 300 = 486,000,000
check('own', '15: `crit` at the border', [row('trend', 1, 2, 3, 4, 5, crit=crit)[0] for crit in (485_999_999, 486_000_000, 486_000_001)], [1, 0, 0])
# 1, 2, 2, 2, 2: S = 4, V = 300 - 4 * 3 * 13 = 144, 18 * 9 * 10^8 / 144 = 112,500,000
check('own', '15: the border with four equal values', [row('trend', 2, 2, 2, 2, 1, crit=crit)[0] for crit in (112_499_999, 112_500_000)], [-1, 0])
check('own', '15: with `crit` = 0 an S of -1 and of 0 is no trend, and one of 2 is', [row('trend', *v, crit=0)[0] for v in ((3, 2, 1, 2, 3, 2), (1, 5, 4, 2, 3), (1, 4, 5, 2, 3))], [0, 0, 1])
check('own', '15: the most frequent of -1 and -2, twice each', row('frequent', -1, -2, 0, -1, -2), full(-2, -2, 1, 5))
check('own', '15: rows do not touch each other', answer(rows_question('total', [1], [], [BLANK]))[:3], [full(1, 1, 1, 1), gone(5, 0), gone(4, 0)])
check('text', '15: the largest numbers', row('total', *[(10**14, 10**14)] * 3), full(3 * 10**28, 3 * 10**28, 1, 3))

refusals = {
    'c = 3': ({'c': 3, 'rows': [[]]}, 'Argument'), '`trend` with y': ({'how': 'trend', 'c': 2, 'rows': [[]]}, 'Argument'), '`mean` without an entry': ({'c': 2, 'rows': [[]]}, 'accepted'),
    'scale 0': ({'scale': 0}, 'Argument'), 'scale': ({'scale': 1_000_000}, 'accepted'), 'scale above': ({'scale': 1_000_001}, 'Argument'),
    'crit below': ({'crit': -1}, 'Argument'), 'crit': ({'crit': 10**9}, 'accepted'), 'crit above': ({'crit': 10**9 + 1}, 'Argument'),
    'how': ({'how': 'median'}, 'Argument'), 'gaps': ({'gaps': ''}, 'Argument'), 'no row': ({'rows': []}, 'Size'),
    'no row and a wrong scale': ({'rows': [], 'scale': 0}, 'Argument'),
    'a wrong cell and a wrong scale': ({'rows': [[[[M, 0]]]], 'scale': 0}, 'Argument'),
    'a y below 0 that is not used': ({'c': 2, 'rows': [[[[M, 4], [-1, 0]]]]}, 'Argument'),
    '1,000,000 rows': ({'rows': [[]] * 1_000_001}, 'Size'), '1,000,000 entries': ({'rows': [[[[1, 0]]] * 1_000_001]}, 'Size'),
    'a million entries': ({'rows': [[[[1, 0]]] * 1_000_000]}, 'accepted'),
    **{f'{n} entries of `{how}`': ({'how': how, 'rows': [[[[1, 0]]] * n]}, expected) for how, most in (('ratios', 100), ('frequent', 1_000), ('trend', 1_000), ('level', 1_000)) for n, expected in ((most, 'accepted'), (most + 1, 'Size'))},
    'size before range': ({'how': 'ratios', 'rows': [[[[M, 0]]] * 101]}, 'Size'),
    **{f'the cell {cell}': ({'rows': [[[cell]]]}, expected) for cell, expected in (([M, 0], 'Range'), ([1, 4], 'Range'), ([M, 6], 'Range'), ([M, -1], 'Range'), ([10**14, 0], 'accepted'), ([10**14 + 1, 0], 'Range'), ([-10**14 - 1, 0], 'Range'))},
}
for name, (change, expected) in refusals.items():
    check('text', f'15, refused: {name}', why({**rows_question('mean', [1]), **change}), expected)

# ================================================================ section 16


def names_question(table, *names):
    return {'question': 'names', 'table': table, 'names': [[ord(c) for c in name] if isinstance(name, str) else name for name in names]}


def codes(table, *names):
    return answer(names_question(table, *names))


def code(value, reason=0):
    return [value, reason, value, 1, reason] if reason == 0 else [M, reason, M, M, reason]


check('example', '16.1', codes('groundwater', 'Semi-Critical', ' OVER_exploited ', 'No Data', 'Semi', '', 2), [code(1), code(3), code(M, 4), code(M, 5), code(M, 4), code(M, 2)])
check('example', '16.2', codes('aquifer', 'Hard-Rock', 'Safe'), [code(0), code(M, 5)])
check('own', '16: signs between words', codes('groundwater', 'not\tassessed', '\r\nNOT--_accessed-', 'over\u00a0exploited', 'semi\u2013critical', 'NO_data\n', '-_-', 'safe safe'), [code(4), code(4), code(M, 5), code(M, 5), code(M, 4), code(M, 4), code(M, 5)])
check('own', '16: aquifers', codes('aquifer', 'ALLUVIAL', 'alluvium ', 'hardrock', '\u212aard rock', 'hard roc\u212a', 5, 1), [code(1), code(1), code(M, 5), code(M, 5), code(M, 5), code(M, 5), code(M, 1)])
check('text', '16: sizes', [why(names_question('aquifer', *names)) for names in ([], ['a' * 1_000], ['a' * 1_001], [1] * 100_000, [1] * 100_001)], ['Size', 'accepted', 'Size', 'accepted', 'Size'])
check('text', '16: ranges', [why(names_question('aquifer', name)) for name in ([0], [1_114_111], [-1], [1_114_112], 0, 1, 5, 6)], ['accepted', 'accepted', 'Range', 'Range', 'Range', 'accepted', 'accepted', 'Range'])
check('text', '16: order', [why(names_question(*those)) for those in (('drainage',), ('drainage', 0), ('aquifer', 'a' * 1_001, 0))], ['Argument', 'Argument', 'Size'])

# ================================================================ section 17


def entry(number, *lines, Y=None, **arguments):
    """A line has the cells that a watershed has once, and then a tuple for each year."""
    q = {'question': f'e{number}', **arguments}
    flat = [cells(*[v for part in line for v in (part if isinstance(part, tuple) else [part])]) for line in lines]
    years = [sum(isinstance(part, tuple) for part in line) for line in lines]
    q['Y'] = years[0] if Y is None else Y
    return {**q, 'cells': flat}


def yearly(*values):
    """A tuple for each year with one cell a year."""
    return [(v,) for v in values]


def final_and_then(q):
    got = answer(q)
    return (got['final'], got['then']) if 'final' in got else got


def q307(*changes, turn='change', gaps='skip', zero='own', flat='own', crit=USUAL):
    return entry(307, yearly(*changes), turn=turn, gaps=gaps, zero=zero, flat=flat, crit=crit)


YEARS = 100, -5, BLANK, -5, -5, -5, -5
check('example', '17.1', final_and_then(q307(*YEARS)), (cells(2), [[*cells(75, 13, 0), 6]]))
check('example', '17.1 falling', final_and_then(q307(*YEARS, flat='falling')), (cells(3), [[*cells(75, 13, 0), 6]]))
check('example', '17.1 level', final_and_then(q307(*YEARS, turn='level')), ([BLANK], [[*cells(75, 13, BLANK), 6]]))
check('example', '17.2', final_and_then(q307(100, *[-5] * 5, turn='level')), (cells(3), [[*cells(75, 13, -1), 6]]))
check('own', '307: `strict`, k is given', final_and_then(q307(*YEARS, gaps='strict')), ([BLANK], [[BLANK, BLANK, BLANK, 6]]))
check('own', '307: 2, 1, 0, -1, -2 with `own` and `plus`', [final_and_then(q307(2, 1, 0, -1, -2, zero=zero)) for zero in ('own', 'plus')], [([[state, 0]], [[*cells(0, 0, -1), 5]]) for state in (6, 3)])
check('own', '307: four years', final_and_then(q307(1, 1, 1, 0)), ([NONE], [[*cells(3, 1), NONE, 4]]))
check('own', '307: a sum of 11 * 10^14 is no reason to refuse', final_and_then(q307(*[10**14] * 11)), (cells(2), [[*cells(11 * 10**14, 10**14, 0), 11]]))


def q305(*bodies, least=5, gaps='skip', crit=USUAL):
    return entry(305, *[[area, *yearly(*years)] for area, *years in bodies], least=least, gaps=gaps, crit=crit)


BODIES = (6, 50, 40, BLANK, 30, 20, 10), (5, 1, 2, 3, 4, 5, 6), (BLANK, 3, 3, 3, 3, BLANK, BLANK)
check('example', '17.3', final_and_then(q305(*BODIES)), ([1, [500_000, 0]], [2, 1, 2, [*cells(-1, 1), NONE]]))
check('example', '17.3 strict', final_and_then(q305(*BODIES, gaps='strict')), ([1, BLANK], [2, 0, 1, [BLANK, [1, 0], BLANK]]))
check('own', '305: no body has a trend', final_and_then(q305((7, 1, 2, 3), (BLANK, 1, BLANK, 1))), ([1, NONE], [1, 0, 0, [NONE, NONE]]))


def q311(*lines, turn='change', gaps='skip', unknown='fails', unrated='stressed', crit=USUAL):
    q = entry(311, *[[area, *yearly(*years)] for _, _, area, *years in lines], turn=turn, gaps=gaps, unknown=unknown, unrated=unrated, crit=crit)
    q['names'] = [names_question('aquifer', *line[:2])['names'] for line in lines]
    return q


FALL = 5, 4, BLANK, 3, 2, 1
THREE = ('Alluvium', 'Critical', 10, *FALL), ('Hard-Rock', 'Safe', 30, 5, 4, 3, 2, 1, 0), ('Alluvium', 4, 20, *FALL)
check('example', '17.4', final_and_then(q311(*THREE)), (cells(10, 166_667), [cells(1, 3, 2, -1), cells(0, 0, 0, -1), cells(0, BLANK, BLANK, -1)]))
check('example', '17.4 open', final_and_then(q311(*THREE, unknown='open')), (cells(10, 250_000), [cells(1, 3, 2, -1), cells(0, 0, 0, -1), cells(BLANK, BLANK, BLANK, -1)]))
UNRATED = 'Alluvium', 'Not assessed', 10, *FALL
check('example', '17.5', final_and_then(q311(UNRATED)), (cells(10, 1_000_000), [cells(1, NONE, 4, -1)]))
check('example', '17.5 blank and open', final_and_then(q311(UNRATED, unrated='blank', unknown='open')), ([BLANK, BLANK], [cells(BLANK, NONE, 4, -1)]))
check('own', '311: blank and fails', final_and_then(q311(UNRATED, unrated='blank')), (cells(0, 0), [cells(0, NONE, 4, -1)]))
check('own', '311: hard rock with an unknown class, no trend, and an area of 0', final_and_then(q311(('hard rock', 'none', 0, 1, 1, 1, 1, 1), unknown='open')), ([[0, 0], NONE], [cells(0, 0, NONE, 0)]))


def q316(*lines, gaps='skip', unknown='fails', c=30, d=100, crit=USUAL):
    return entry(316, *lines, gaps=gaps, unknown=unknown, c=c, d=d, crit=crit)


DRY = [10, (10, 50), (8, 40), (BLANK, 30), (5, 20), (0, 10), (0, 0)], [30, *[(3, 10)] * 5, (BLANK, 10)]
check('example', '17.6', final_and_then(q316(*DRY)), (cells(10, 250_000), [cells(1, 162_500, -1), cells(0, 300_000, 0)]))
check('own', '316: `strict` and `open`; the trend of the whole knows no gap', final_and_then(q316(*DRY, gaps='strict', unknown='open')), ([BLANK, BLANK], [cells(BLANK, BLANK, -1), cells(0, BLANK, 0)]))
check('own', '316: no year has water', final_and_then(q316([7, *[(0, 0)] * 5], unknown='open')), (cells(0, 0), [cells(0, NONE, 0)]))
check('own', '316: 1/3 is not below 1/3, though 333,333 is', final_and_then(q316([1, *[(y, 3 * y) for y in (5, 4, 3, 2, 1)]], c=1, d=3)), (cells(0, 0), [cells(0, 333_333, -1)]))


def q308(*years, weeks=5, edge='at_least', gaps='skip', ratio='sums'):
    return entry(308, list(years), weeks=weeks, edge=edge, gaps=gaps, ratio=ratio)


SEASONS = (3, 2, 1000, 500, -10, -5, -5), (0, 0, 1200, 900, 30, -10, BLANK), (0, 0, 1300, 800, 20, -5, -5)
DROUGHT = [1, [1000, 0, 1], [-20, 0, 1], [-1, 0, 1], [500_000, 0, 1]]
check('example', '17.7', final_and_then(q308(*SEASONS)), ([[DROUGHT, [2, [1250, 0, 2], [10, 0, 1], [1, 0, 1], [680_000, 0, 2]]]], [0]))
check('example', '17.7 strict', final_and_then(q308(*SEASONS, gaps='strict')), ([[DROUGHT, [2, [1250, 0, 2], [M, 4, 1], [M, 4, 1], [680_000, 0, 2]]]], [0]))
check('own', '308: `years` and `above`: the mean of 500,000, 750,000 and 615,384.6, and no drought year', final_and_then(q308(*SEASONS, ratio='years', edge='above')),
      ([[[0, *[[M, 5, 0]] * 4], [3, [1167, 0, 3], [-5, 0, 2], [-1, 0, 2], [621_795, 0, 3]]]], [0]))
check('own', '308: weeks missing with `strict`, and the numbers of years', final_and_then(q308((NO_LINE, BLANK, 1, 1, 1, 1, 1), (5, 0, 3, BLANK, 1, 1, 1), gaps='strict')),
      ([[[1, [M, 2, 1], [M, 2, 1], [M, 2, 1], [M, 2, 0]], [0, *[[M, 2, 0]] * 4]]], [1]))
check('own', '308: a change of 3 * 10^14', final_and_then(q308((0, 0, 0, 5, *[10**14] * 3)))[0][0][1], [1, [0, 0, 1], [3 * 10**14, 0, 1], [1, 0, 1], [M, 5, 1]])


def q306(*lines, w=1, filled='nonzero', gaps='skip'):
    return entry(306, *lines, w=w, filled=filled, gaps=gaps)


SURFACES = [1000, (50, 20, 5, 60), (40, 10, BLANK, 50), (0, 0, 0, 0)], [3000, (100, 50, 10, 120), (80, 30, 10, 100), (0, 0, 0, 0)]
BY_YEAR = [cells(833_333, 388_889, 83_333), cells(800_000, 266_667, 100_000), [NONE] * 3]
check('example', '17.8', final_and_then(q306(*SURFACES)), ([2, *cells(50, 50_000, 10_000, 2_500)], BY_YEAR))
check('example', '17.8 known', final_and_then(q306(*SURFACES, filled='known')), ([3, *cells(0, 0, 10_000, 2_500)], BY_YEAR))
check('own', '306: `w` = 2 and `strict`', final_and_then(q306(*SURFACES, w=2, gaps='strict')), ([2, *cells(100, 33_333, 8_889, 2_222)], [BY_YEAR[0], cells(800_000, 266_667, BLANK), [NONE] * 3]))
check('own', '306: no year, and the surface comes before the area', final_and_then(q306([NO_LINE, (0, BLANK, 0, NO_LAYER)])), ([0, NO_LAYER, NO_LAYER, BLANK, NO_LINE], [[NO_LAYER, BLANK, NO_LAYER]]))


def q304(*lines, gaps='skip', low=300_000, high=600_000, c=80, d=100):
    return entry(304, *lines, gaps=gaps, low=low, high=high, c=c, d=d)


LAND = [100, (50, 20, 10), (40, 40, BLANK)], [300, (100, 180, 0), (60, 210, 30)]
FARMED = [cells(375_000, 500_000, 25_000, 100_000), cells(200_000, 700_000, 100_000, 0)]
check('example', '17.9', final_and_then(q304(*LAND)), (cells(0), [1, 0, 1, FARMED, cells(1, 3)]))
check('example', '17.9, 1/2', final_and_then(q304(*LAND, c=1, d=2)), (cells(1), [1, 0, 1, FARMED, cells(1, 3)]))
check('own', '304: `strict`: the class needs only the double crops', final_and_then(q304(*LAND, gaps='strict', c=1, d=2)), (cells(1), [1, 0, 1, [FARMED[0], [BLANK] * 4], cells(1, 3)]))
check('own', '304: more crops than land are cut in the sum of the watersheds', final_and_then(q304([10, (20, 0, 0)], [10, (0, 5, 0)])), (cells(0), [1, 1, 0, [cells(1_000_000, 250_000, 0, 0)], cells(1, 2)]))
check('own', '304: a class compares the exact share, and 60,001 of 200,003 is above 30 percent', final_and_then(q304([200_003, (0, 60_001, 0)])), (cells(2), [0, 1, 0, [cells(0, 300_000, 0, 700_000)], cells(2)]))
check('own', '304: without land, and a quorum of 0', final_and_then(q304([0, (0, 0, 0)], [10, (0, 9, 0)], c=0)), (cells(1), [0, 0, 1, [cells(0, 900_000, 0, 100_000)], [NONE, [3, 0]]]))


def q300(*lines, trees=150_000, shrubs=100_000, farms=150_000):
    return entry(300, *lines, trees=trees, shrubs=shrubs, farms=farms)


SLOPE = 160_000, 100_000, 50_000, 60_000, 40_000
check('example', '17.10', final_and_then(q300([*SLOPE])), ([cells(1, 0, 0)], cells(150_000)))
check('example', '17.10 blank', final_and_then(q300([*SLOPE[:3], BLANK, SLOPE[4]])), ([[[1, 0], [0, 0], BLANK]], [BLANK]))
check('own', '300: 1 above the limit, and a sum above 100 percent', final_and_then(q300([NO_LINE, 100_001, 50_000, 60_000, 40_001], [0, 0, *[1_000_000] * 3])), ([[NO_LINE, [1, 0], [1, 0]], cells(0, 0, 1)], cells(150_001, 3_000_000)))


def q312(*years, weeks=5, edge='at_least'):
    return entry(312, list(years), weeks=weeks, edge=edge)


check('example', '17.11', final_and_then(q312((3, 2, 1), (0, 0, 6), (0, 5, BLANK))), ([[cells(16_667, 0), cells(30_000, 1), [BLANK, BLANK]]], []))
check('own', '312: mild weeks missing, and 5 weeks', final_and_then(q312((NO_LINE, 4, 1), (1, 5, 0), edge='above')), ([[[NO_LINE, [0, 0]], cells(18_333, 0)]], []))


def q313(*lines, gaps='skip', weigh='area'):
    return entry(313, *lines, gaps=gaps, weigh=weigh)


FORMS = [1, 10, 800_000, 0, 0, 0, 0], [1, 10, 600_000, 0, 0, 0, 0], [3, 20, 100_000, 0, 0, 0, 0]
check('example', '17.12', final_and_then(q313(*FORMS)), (cells(1, 400_000, 0, 0, 0, 0), [2, 3]))
check('example', '17.12 alike', final_and_then(q313(*FORMS, weigh='alike')), (cells(1, 500_000, 0, 0, 0, 0), [2, 3]))
check('example', '17.12, – in the third', final_and_then(q313(*FORMS[:2], [3, 20, BLANK, 0, 0, 0, 0])), (cells(1, 700_000, 0, 0, 0, 0), [2, 3]))
check('own', '313: codes missing, an area missing', [final_and_then(q313([NO_LINE, BLANK, 7, 0, 0, 0, 1], weigh=weigh)) for weigh in ('area', 'alike')], [([NO_LINE, *[BLANK] * 5], [0, 0]), ([NO_LINE, *cells(7, 0, 0, 0, 1)], [0, 0])])


def q298(*lines, w=1, on='distance', limit=100, gaps='skip'):
    return entry(298, *lines, w=w, on=on, limit=limit, gaps=gaps)


FLAT, HILL = [600_000, 400_000, 0, 0, 0], [200_000, 800_000, 0, 0, 0]
check('example', '17.13', final_and_then(q298([1, *FLAT], [3, *HILL])), (cells(1), cells(1, 2, 1, 2, 1, 1, 300_000, 700_000, 0, 0, 0)))
check('example', '17.13, D = 0.0462', [final_and_then(q298([1, *FLAT], [3, *HILL], on='divergence', limit=limit))[0] for limit in (46, 47)], [cells(1), cells(0)])
check('example', '17.13, – for the second area', final_and_then(q298([1, *FLAT], [BLANK, *HILL])), (cells(0), cells(1, 2, 1, 1, 2, 1, 600_000, 400_000, 0, 0, 0)))
check('own', '298: `strict`: the shares of `w` stand', final_and_then(q298([1, *FLAT], [BLANK, *HILL], gaps='strict')), ([BLANK], [*cells(1, 2, 1), *[BLANK] * 8]))
check('own', '298: means that are rounded to 0 have no largest', final_and_then(q298([0, 0, 0, 0, 0, 5], [3, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1])), ([NONE], [*cells(5, 1, 1), NONE, NONE, NONE, *cells(0, 0, 0, 0, 0)]))

# ================================================================ section 13, for section 17

SOME = {'e307': q307(1), 'e305': q305((1, 1)), 'e311': q311(('safe', 'safe', 1, 1)), 'e316': q316([1, (1, 1)]), 'e308': q308((1,) * 7), 'e306': q306([1, (1,) * 4]),
        'e304': q304([1, (1, 1, 1)]), 'e300': q300([1] * 5), 'e312': q312((1, 1, 1)), 'e313': q313([1] * 7), 'e298': q298([1] * 6)}
for name, q in SOME.items():
    once = name in ('e300', 'e313', 'e298')
    nobody = {**q, 'cells': [], **({'names': []} if name == 'e311' else {})}
    check('text', f'13: {name}', [why(those) for those in (q, nobody, {**q, 'Y': 1 - q['Y'], 'cells': q['cells'] if once else [q['cells'][0][:{'e307': 0, 'e308': 0, 'e312': 0}.get(name, 1)]]})],
          ['accepted', 'Argument' if 'w' in q else 'Size', 'Size'])
    for change in ({'cells': [[[M, 0], *q['cells'][0][1:]]]}, {'cells': [[*q['cells'][0][:-1], [M, 6]]]}):
        check('text', f'13: {name}, a wrong cell', why({**q, **change}), 'Range')
check('text', '13: 100,000 watersheds, and one more', [why({**SOME['e300'], 'cells': SOME['e300']['cells'] * n}) for n in (100_000, 100_001)], ['accepted', 'Size'])
check('text', '13: 100 years, and one more', [why(q307(*[0] * n)) for n in (100, 101)], ['accepted', 'Size'])
check('text', '13: c / d', [why(q316([1, (1, 1)], c=c, d=d)) for c, d in ((0, 1), (1_000, 1_000), (2, 1), (-1, 1), (0, 0), (0, 1_001))], ['accepted'] * 2 + ['Argument'] * 4)
check('text', '13: `w`', [why(q306([1, (1,) * 4], w=w)) for w in (0, 1, 2)], ['Argument', 'accepted', 'Argument'])
check('text', '13: characters', [why({**SOME['e311'], 'names': [[1, name]]}) for name in ([97] * 1_000, [97] * 1_001, [-1], 0)], ['accepted', 'Size', 'Range', 'Range'])
check('text', '13: an area of -1 as a weight is no argument', why(q313([1, -1, 1, 1, 1, 1, 1])), 'Range')

for kind, name in (('example', 'the worked examples'), ('text', 'other sentences of the words'), ('own', 'worked out by hand')):
    good_ones, bad_ones = tally[kind]
    print(f'{good_ones:5} of {good_ones + bad_ones} checks agree: {name}')
sys.exit(any(bad_ones for _good, bad_ones in tally.values()))
