"""The worked examples of rule_3.md, section 5 and 8, and those of the steps that it names. Prints which agree."""
import sys

from pattern_engine import answer

M = None
HA = 10**8
SIGN = {'eq': '=', 'ne': '≠', 'gt': '>', 'lt': '<', 'ge': '≥', 'le': '≤'}
good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def cells(values, reason=4):
    return [[v, reason if v is None else 0] for v in values]


def column(*rows):
    return {'years': len(rows[0]), 'rows': list(rows)}


def figure(kind, *columns, gaps='skip', **more):
    return {'kind': kind, 'columns': list(columns), 'gaps': gaps, **more}


def question(W, figures, patterns, **more):
    return {'question': 'patterns', 'W': W, 'unknown': 'open', 'unrated': 'stressed', 'crit': 384_145_882, 'columns': [], 'names': [], 'lists': None, 'values': [], 'figures': figures, 'patterns': patterns, **more}


# ---------------------------------------------- the published table
GAP5 = cells([M] * 5, 2)
ROWS = [
    [cells([5, 4, 3, 2, 1]), cells([5, M, 3, M, 1]), GAP5],
    [cells([3, 5, 0, 0, 0]), cells([9, M, M, M, M]), GAP5],
    [cells([2, 0, 0, 0, 0]), cells([0] * 5), GAP5],
    [cells([2] * 5), cells([3, M, M, M, M]), GAP5],
    [cells([1495, 1196, 897, 598, 299]), cells([0, M, M, M, M]), GAP5],
    [cells([5000, 4000, 3000, 2000, 1000]), cells([0, M, M, M, M]), GAP5],
    [cells([15 * HA]), cells([M]), cells([M], 2)],
    [cells([16 * HA]), cells([16 * HA]), cells([M], 2)],
    [cells([30 * HA]), cells([31 * HA]), cells([M], 2)],
    [cells([51 * HA]), cells([M]), cells([M], 2)],
    [cells([M], 2), cells([M]), cells([M], 2)],
    [cells([60, 39]), cells([M, M]), cells([M, M], 2)],
]
NAMES = [['Critical', 0], ['No Data', 0], [M, 2]]
FIGURES = [figure('name', 1, table='groundwater'), figure('trend', 1), figure('years', 2, 3, limit=5), figure('mean', 4), figure('part', 5, 6), figure('trend', 6),
           figure('total', 7, 8, gaps='strict'), figure('total', 9, gaps='strict'), figure('total', 10, gaps='strict'), figure('there', 11), figure('village', 1), figure('village', 2), figure('total', 12)]
TABLE = [[1, [[1, '≠', [0, 1]], [2, '=', [-1, 1]]]], [1, [[3, '≥', [2, 1]], [4, '≥', [2, 1]]]], [1, [[5, '<', [30, 100]], [6, '=', [-1, 1]]]], [1, [[7, '>', [30 * HA, 1]], [8, '>', [30 * HA, 1]]]],
         [1, [[9, '>', [50 * HA, 1]]]], [1, [[10, '≥', [1, 1]]]], [0, [[11, '>', [17, 1]], [12, '>', [33, 1]]]], [0, [[13, '<', [100, 1]]]]]


def published(copies=1, **more):
    """Watersheds 1 and 2, and watershed 3 as often as said."""
    which = [0, 1] + [2] * copies
    return question(len(which), FIGURES, TABLE, **{'columns': [column(*[rows[i] for i in which]) for rows in ROWS], 'names': [[NAMES[i] for i in which]], 'lists': [[1, [11, 12]], [2, M]], 'values': [[[11, 10], [12, 18]], [[11, 34], [12, 5]]], **more})


ONE = [[[1, 0], [1, 0], [1, 0], [0, 0], [1, 0], [0, 0], [1, 0], [1, 0]], [2, 2, 2, 1, 1, 0, 2, 1], 4, 0]
TWO = [[[M, 4], [0, 0], [M, 5], [M, 4], [M, 4], [1, 0], [M, 4], [M, 4]], [0, 1, 0, 1, 0, 1, 0, 0], 1, 4]
THREE = [[[M, 2]] * 5 + [[0, 0]] + [[M, 2]] * 2, [0] * 8, 0, 5]
check_that('5.1', answer(published()), {'answer': {'watersheds': [ONE, TWO, THREE], 'patterns': [list(each) for each in zip([1, 1, 1, 0, 1, 1, 1, 1], [2, 1, 2, 2, 2, 0, 2, 2], [1, 1, 1, 0, 1, 1, 1, 1])]}})
got = answer(published(unknown='fails'))['answer']
check_that('5.2', [[state for state, _ in each[0]] for each in got['watersheds']] + [[each[1] for each in got['patterns']]], [[1, 1, 1, 0, 1, 0, 1, 1], [0] * 5 + [1, 0, 0], [0] * 8, [0] * 8])
only = published(999)
only = {**only, 'W': 1000, 'columns': [column(each['rows'][0], *each['rows'][2:]) for each in only['columns']], 'names': [[NAMES[0]] + [NAMES[2]] * 999], 'lists': [[1, [11, 12]]]}
got = answer(only)['answer']['patterns']
check_that('5.3', [got[0], got[5]], [[1, 999, 1], [0, 0, 0]])


# ---------------------------------------------- one condition on one figure of one watershed
def state(one, sign, limit, rows=(), **more):
    got = answer(question(1, [one], [[1, [[1, sign, list(limit) if isinstance(limit, tuple) else [limit, 1]]]]], columns=[column(row) for row in rows], **more))
    return got.get('refused') or got['answer']['watersheds'][0][0][0]


def value(one, rows=(), largest=5, **more):
    """The number of the figure, as the only one from -1 on that is equal to it, or its reason."""
    found = [state(one, '=', v, rows, **more) for v in range(-1, largest)]
    return found[0] if found[0][0] is None else [each[0] for each in found].index(1) - 1


part = figure('part', 1, 2)
check_that('5.4', [state(part, '<', (3, 10), rows) for rows in ([cells([3]), cells([10])], [cells([2_999_999, 7]), cells([10**7, 0])], [cells([1, 2]), cells([10, 5])])] + [state(part, '=', (1, 4), [cells([1, 2]), cells([10, 5])])], [[0, 0], [1, 0], [1, 0], [1, 0]])
many = {'lists': [[1, list(range(1, 5001))]], 'values': [[[2500, 18]]]}
blank = {**many, 'values': [[[v, 18 if v == 2500 else M] for v in range(1, 5001)]]}
less = {**many, 'values': [[[v, 17 if v == 2500 else M] for v in range(1, 5001)]]}
check_that('5.5', [state(figure('village', 1), '>', 17, **q) for q in (blank, less, {**less, 'unknown': 'fails'})], [[1, 0], [M, 4], [0, 0]])
long = [cells([1] + [M] * 98 + [3])]
check_that('5.6', [value(figure('mean', 1), long), value(figure('mean', 1, gaps='strict'), long)], [2, [M, 4]])
check_that('5.7', [value(figure('there', 1), [[[M if reason else 7, reason]]]) for reason in (0, 4, 3, 2, 1, 5)], [1, 1, 1, 0, [M, 1], [M, 5]])
weeks = [cells([3, 5, M, 4]), cells([2, M, 9, 0])]
check_that('5.8', [value(figure('years', 1, 2, limit=5, gaps=gaps), weeks) for gaps in ('skip', 'strict')], [1, [M, 4]])
check_that('5.9', value(figure('trend', 1), [cells([4, 3, 2, 1])]), [M, 5])
over = figure('village', 1)
check_that('5.10, lists', [state(over, '>', 17, lists=lists, values=[[[11, 18]]]) for lists in ([[1, []]], [[1, [0]]], [[1, [12, 11]]], [[1, [12]]])], [[0, 0], [0, 0], [1, 0], [M, 2]])
check_that('5.10, the lists absent, then empty', [state(over, '>', 17, lists=lists, values=[[[11, 18]]]) for lists in (None, [])], [[M, 1], [M, 2]])
check_that('5.10, the values absent, then empty', [state(over, '>', 17, lists=[[1, [12]]], values=[values]) for values in (None, [])], [[M, 1], [M, 2]])
check_that('5.11', answer(question(0, FIGURES, TABLE, columns=[{'years': len(rows[0]), 'rows': []} for rows in ROWS], names=[[]], values=[[], []])), {'answer': {'watersheds': [], 'patterns': [[0, 0, 0]] * 8}})
name = figure('name', 1, table='groundwater')
check_that('5.12', [state(name, '≠', 0, names=[[[text, 0]]]) for text in ('Not Accessed', 'safe', 'Saline')], [[1, 0], [0, 0], [M, 5]])
check_that('5.12 with `blank`', [state(name, '≠', 0, names=[[[text, 0]]], unrated='blank', unknown=unknown) for unknown in ('open', 'fails') for text in ('Not Accessed', 'not_assessed', 'critical')], [[M, 4], [M, 4], [1, 0], [0, 0], [0, 0], [1, 0]])

# ---------------------------------------------- T1 sections 12, 15 and 16
check_that('T1 12.5', [[state(figure('mean', 1), sign, 5, [cells([v])])[0] for v in (4, 5, 6)] for sign in SIGN.values()], [[0, 1, 0], [1, 0, 1], [0, 0, 1], [1, 0, 0], [0, 1, 1], [1, 1, 0]])
check_that('T1 12.6', [state(figure('village', 1), '>', 5, lists=lists, values=[[[1, M], [2, 6], [3, 5]]]) for lists in ([[1, [1, 2]]], [[1, [1, 3, 4]]], [[1, []]], [], [[1, [3]]])], [[1, 0], [M, 4], [0, 0], [M, 2], [0, 0]])
trend = figure('trend', 1)
check_that('T1 15.5 to 15.7', [value(trend, [cells(row)]) for row in ([1, 2, 3, 4, 5], [1, 2, 3, 5, 4], [1, 2, 3, 4], [1, 1, 2, 3, 4], [5, -1, -1, -1, -1])], [1, 0, [M, 5], 1, 0])
check_that('T1 15.3', state(part, '=', (40, 100), [cells([30, 20, 10]), cells([100, 0, 20])]), [1, 0])
check_that('T1 15.9', value(figure('total', 1), [[[M, 4], [M, 2]]]), [M, 4])
check_that('T1 16.1', [value(name, names=[[each]]) for each in (['Semi-Critical', 0], [' OVER_exploited ', 0], ['No Data', 0], ['Semi', 0], ['', 0], [M, 2])], [1, 3, [M, 4], [M, 5], [M, 4], [M, 2]])
check_that('T1 16.2', [value({**name, 'table': 'aquifer'}, names=[[[each, 0]]]) for each in ('Hard-Rock', 'Safe')], [0, [M, 5]])
lists = [[1, [11]], [1, [11, 0]]]
check_that('two lists differ', state(figure('village', 1), '=', 1, lists=lists, values=[[[11, 1]]]), [M, 3])

# ---------------------------------------------- section 8
five, single = [cells([1] * 5), cells([1])], [[1, [[1, '=', [1, 1]]]]]
check_that('7.8, 7.9, 7.10, 7.11, 7.14, 7.15', [state(figure('mean', 13), '=', 1, [cells([1])] * 12), state(part, '=', 1, five), answer(question(0, [], [[1, []]]))['refused'], state(part, '=', 1, [cells([1]), cells([-1])]),
           state(figure('village', 1), '=', 1, values=[[[0, 1]]]), state(figure('mean', 1), '~', 1, [cells([1])])], ['Argument', 'Argument', 'Size', 'Range', 'Range', 'Argument'])
check_that('`W` out of range beside nothing else, and an `M` as an argument, a key and a reason', [answer({'question': 'patterns', 'W': -1})['refused'], state(figure('mean', M), '=', 1), state(over, '=', 1, lists=[[M, [1]]], values=[[]]), state(figure('mean', 1), '=', 1, [[[7, M]]])], ['Argument', 'Argument', 'Range', 'Range'])

print(good, 'agree,', bad, 'differ')
sys.exit(bad > 0)
