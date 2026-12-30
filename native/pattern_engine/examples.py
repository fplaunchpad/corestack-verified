"""examples.py PROGRAM: the worked examples of section 5 of rule_3.md and those of its section 8, with their answers written out; each kind of figure with its exact value,
with many of each and with one known of many; every sign, name, reason and limit with the number beside it; the order of conditions, watersheds and villages; refusals,
alone and two at once; and questions made by chance that model.py answers too. Ends with 1 when an answer is another one. `examples.py PROGRAM written` asks only those
whose answers stand here."""
import itertools, os, pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model as m
A14, CRIT, T300, HA = m.A14, m.CRIT, 10 ** 300, 10 ** 8; LAYER, LINE, DIFFER, BLANK, NONE = [(None, i) for i in range(1, 6)]
MEAN, TREND, PART, TOTAL, YEARS, THERE, NAME, VILLAGE = range(1, 9)
asked = []  # (group, name, question, answer)
def ask(g, name, q, a): asked.append((g, name, q, a))
def put(q, *l):
    q = list(q)
    for i, v in l: q[i] = v
    return q

# {1 Answers written out}
def answer(sheds, tehsil):
    """A watershed is its patterns, each (state, conditions that hold), with the intensity and how many are unknown. A state is 1, 0 or a reason."""
    c = lambda v: v if isinstance(v, tuple) else (v, 0); return [0, *(w for patterns, holds, opens in sheds for w in (*(x for s, k in patterns for x in (*c(s), k)), holds, opens)), *(w for a, b in tehsil for w in (a, b, int(a > 0)))]
def one(g, name, a, columns=(), names=(), lists=None, values=(), figure=(), condition=(), **o):
    """One watershed, one figure, and one counted pattern with one condition."""
    k = isinstance(a, tuple); ask(g, name, m.line(columns, names, lists, values, [figure], [(1, [(1, *condition)])], W=1, **o), answer([([(a, int(a == 1))], int(a == 1), int(k))], [(int(a == 1), int(k))]))
def value(g, name, v, figure, columns=(), names=(), lists=None, values=(), **o):
    """The figure is exactly [v], a number or a fraction (above, below): it is equal to it, not above and not below. Or it is missing with a reason."""
    gone = v in (LAYER, LINE, DIFFER, BLANK, NONE); up, down = (0, 1) if gone else v if isinstance(v, tuple) else (v, 1)
    q = m.line([[c] for c in columns], names, lists, values, [figure], [(1, [(1, op, up, down)]) for op in (1, 3, 4)], W=1, **o); ask(g, name, q, answer([([(v, 0)] * 3, 0, 3)], [(0, 1)] * 3) if gone else answer([([(1, 1), (0, 0), (0, 0)], 1, 0)], [(1, 0), (0, 0), (0, 0)]))

# {1 The rule}
FIGURES = [(NAME, 1, 1, [1]), (TREND, 1, 0, [1]), (YEARS, 1, 5, [2, 3]), (MEAN, 1, 0, [4]), (PART, 1, 0, [5, 6]), (TREND, 1, 0, [6]), (TOTAL, 0, 0, [7, 8]), (TOTAL, 0, 0, [9]), (TOTAL, 0, 0, [10]), (THERE, 1, 0, [11]), (VILLAGE, 1, 0, [1]), (VILLAGE, 1, 0, [2]), (TOTAL, 1, 0, [12])]
PATTERNS = [(1, [(1, 2, 0, 1), (2, 1, -1, 1)]), (1, [(3, 5, 2, 1), (4, 5, 2, 1)]), (1, [(5, 4, 30, 100), (6, 1, -1, 1)]), (1, [(7, 3, 30 * HA, 1), (8, 3, 30 * HA, 1)]), (1, [(9, 3, 50 * HA, 1)]), (1, [(10, 5, 1, 1)]), (0, [(11, 3, 17, 1), (12, 3, 33, 1)]), (0, [(13, 4, 100, 1)])]
FIRST = [[5, 4, 3, 2, 1], [3, 5, 0, 0, 0], [2, 0, 0, 0, 0], [2] * 5, [1495, 1196, 897, 598, 299], [5000, 4000, 3000, 2000, 1000], [15 * HA], [16 * HA], [30 * HA], [51 * HA], [LINE], [60, 39]]
SECOND = [[5, BLANK, 3, BLANK, 1], [9] + [BLANK] * 4, [0] * 5, [3] + [BLANK] * 4, [0] + [BLANK] * 4, [0] + [BLANK] * 4, [BLANK], [16 * HA], [31 * HA], [BLANK], [BLANK], [BLANK] * 2]
THIRD = [[LINE] * len(r) for r in FIRST]; SHARES = [[(11, 10), (12, 18)], [(11, 34), (12, 5)]]; LISTS = [(1, [11, 12]), (2, None)]
def published(sheds, classes, lists=LISTS, **o): return m.line([[s[i] for s in sheds] for i in range(12)], [classes], lists, SHARES, FIGURES, PATTERNS, W=len(sheds), **o)
ONE = ([(1, 2), (1, 2), (1, 2), (0, 1), (1, 1), (0, 0), (1, 2), (1, 1)], 4, 0); TWO = ([(BLANK, 0), (0, 1), (NONE, 0), (BLANK, 1), (BLANK, 0), (1, 1), (BLANK, 0), (BLANK, 0)], 1, 4); THREE = ([(LINE, 0)] * 5 + [(0, 0)] + [(LINE, 0)] * 2, 0, 5)
def rule():
    g = 'examples of the rule'; ALL = [FIRST, SECOND, THIRD]; K = ['Critical', 'No Data', 2]
    ask(g, '5.1', published(ALL, K), answer([ONE, TWO, THREE], [(1, 2), (1, 1), (1, 2), (0, 2), (1, 2), (1, 0), (1, 2), (1, 2)]))
    fails = lambda s: ([(0, k) if isinstance(v, tuple) else (v, k) for v, k in s[0]], s[1], 0)
    ask(g, '5.2', published(ALL, K, unknown=1), answer([ONE, fails(TWO), fails(THREE)], [(1, 0), (1, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)]))
    ask(g, '5.3', published([FIRST] + [THIRD] * 999, K[:1] + [2] * 999, LISTS[:1]), answer([ONE] + [THREE] * 999, [(1, 999), (1, 999), (1, 999), (0, 999), (1, 999), (0, 0), (1, 999), (1, 999)]))
    ask(g, '5.11', published([], []), answer([], [(0, 0)] * 8))
    for name, s in (('Not Accessed', 1), ('safe', 0), ('Saline', NONE)):
        k = isinstance(s, tuple); new = ([(s, 1 + (s == 1))] + ONE[0][1:], 3 + (s == 1), int(k)); ask(g, f'5.12 {name}', published([FIRST], [name]), answer([new], [(int(v == 1), int(isinstance(v, tuple))) for v, _ in new[0]]))
    share = lambda name, a, b, want, c=(4, 3, 10): one(g, name, want, [[a], [b]], figure=(PART, 1, 0, [1, 2]), condition=c)
    share('5.4, 3 of 10', [3], [10], 0); share('5.4, 2,999,999 of 10^7 and a year without water', [2_999_999, 5], [10 ** 7, 0], 1); share('5.4, a mean of shares', [1, 2], [10, 5], 1, (1, 1, 4)); share('5.4, and not 1 / 5', [1, 2], [10, 5], 0, (1, 1, 5))
    many = [(1, list(range(1, 5001)))]; of = lambda v, at=4000: [[(i, v if i == at else None) for i in range(1, 5001)]]; seat = dict(figure=(VILLAGE, 1, 0, [1]), condition=(3, 17, 1))
    one(g, '5.5, 18', 1, lists=many, values=of(18), **seat); one(g, '5.5, 17', BLANK, lists=many, values=of(17), **seat); one(g, '5.5, 17 with fails', 0, lists=many, values=of(17), unknown=1, **seat); one(g, '5.5, the last village', 1, lists=many, values=of(18, 5000), **seat)
    row = [BLANK] * 40 + [1] + [BLANK] * 50 + [3] + [BLANK] * 8; value(g, '5.6', 2, (MEAN, 1, 0, [1]), [row]); value(g, '5.6, strict', BLANK, (MEAN, 0, 0, [1]), [row])
    for c, v in ((7, 1), (BLANK, 1), (DIFFER, 1), (LINE, 0), (LAYER, LAYER), (NONE, NONE)): value(g, f'5.7, {c}', v, (THERE, 1, 0, [1]), [[c]])
    two = [3, 5, BLANK, 4], [2, BLANK, 9, 0]; value(g, '5.8', 1, (YEARS, 1, 5, [1, 2]), two); value(g, '5.8, strict', BLANK, (YEARS, 0, 5, [1, 2]), two); value(g, '5.9', NONE, (TREND, 1, 0, [1]), [[4, 3, 2, 1]])
    for l, v in ((([(1, [])]), 0), ([(1, [0])], 0), ([(1, [12, 11])], 1), ([(1, [12])], LINE), (None, LAYER), ([], LINE)): one(g, f'5.10, {l}', v, lists=l, values=[[(11, 18)]], **seat)
    bad = lambda name, a, *l, **o: ask(g, name, m.line(*l, **o), [a]); fig = lambda *f: ([f], [(1, [(1, 1, 1, 1)])])
    bad('7.8', 11, [[[1]]] * 12, [], None, [], *fig(MEAN, 1, 0, [13])); bad('7.9', 11, [[[1] * 5], [[1]]], [], None, [], *fig(PART, 1, 0, [1, 2])); bad('7.10', 12, [[[1]]], [], None, [], [(MEAN, 1, 0, [1])], [(1, [])])
    bad('7.11', 13, [[[1]], [[-1]]], [], None, [], *fig(PART, 1, 0, [1, 2])); bad('7.14', 13, [], [], [], [[(0, 1)]], *fig(VILLAGE, 1, 0, [1]), W=1); bad('7.15', 11, [[[1]]], [], None, [], [(MEAN, 1, 0, [1])], [(1, [(1, 7, 1, 1)])])

# {1 Each kind}
def rows():
    g = 'means, totals and years'; M = (MEAN, 1, 0, [1]); S = (MEAN, 0, 0, [1]); T = lambda n, gaps=1: (TOTAL, gaps, 0, list(range(1, n + 1))); Y = lambda n, x, gaps=1: (YEARS, gaps, x, list(range(1, n + 1)))
    value(g, 'one value', 7, M, [[7]]); value(g, 'a mean of a third', (1, 3), M, [[0, 1, 0]]); value(g, 'a mean below 0', (-7, 2), M, [[-4, -3]]); value(g, 'the largest', A14, M, [[A14] * 3]); value(g, 'the smallest', -A14, M, [[-A14] * 3])
    value(g, 'one known of 1,000', 7, M, [[BLANK] * 999 + [7]]); value(g, 'one known of 1,000, the first', 7, M, [[7] + [BLANK] * 999]); value(g, 'all of 1,000', (999_007, 1000), M, [[1000] * 999 + [7]]); value(g, 'none known of 1,000', BLANK, M, [[BLANK] * 1000])
    value(g, 'one missing of 1,000, strict', LINE, S, [[1] * 999 + [LINE]]); value(g, 'all known of 1,000, strict', (1001, 1000), S, [[1] * 999 + [2]]); value(g, 'one missing of 1,000', 1, M, [[1] * 999 + [LINE]])
    for i in (LAYER, LINE, DIFFER, BLANK, NONE):
        for n, f in (('mean', MEAN), ('total', TOTAL)):
            value(g, f'{n} of nothing but {i[1]}', i, (f, 1, 0, [1]), [[i]]); value(g, f'{n}, {i[1]} beside 6', 6, (f, 1, 0, [1]), [[i, 6]]); value(g, f'{n}, {i[1]} beside 6, strict', i, (f, 0, 0, [1]), [[i, 6]])
            for j in (LAYER, BLANK): value(g, f'{n}, {i[1]} and then {j[1]}', i, (f, 1, 0, [1]), [[i, j]]); value(g, f'{n}, 6, {i[1]} and then {j[1]}, strict', i, (f, 0, 0, [1]), [[6, i, j]])
        value(g, f'years, {i[1]}', i, Y(1, 5), [[i]]); value(g, f'years, {i[1]} beside 6', 1, Y(1, 5), [[i, 6]]); value(g, f'years, {i[1]} beside 6, strict', i, Y(1, 5, 0), [[i, 6]]); value(g, f'years, {i[1]} in the second column', i, Y(2, 5), [[9], [i]]); value(g, f'trend, {i[1]}', i, (TREND, 1, 0, [1]), [[i] * 6]); value(g, f'trend, {i[1]}, strict', i, (TREND, 0, 0, [1]), [[1, 2, 3, 4, 5, i]])
    value(g, 'a total of two columns with other years', 15, T(2), [[1, 2], [4, 3, 5]]); value(g, 'a total of 20 columns of 1,000 years', 20 * 1000 + 6, T(20), [[1] * 1000] * 19 + [[1] * 999 + [7]]); value(g, 'one known in 20 columns', 7, T(20), [[BLANK] * 60] * 19 + [[BLANK] * 59 + [7]]); value(g, 'a sum above 10^14', 3 * A14, T(1), [[A14] * 3])
    value(g, 'the reason is that of the first column', LINE, T(2, 0), [[1, LINE], [BLANK, 1]]); value(g, 'the columns in another order', BLANK, (TOTAL, 0, 0, [2, 1]), [[1, LINE], [BLANK, 1]]); value(g, 'the third column', 9, (TOTAL, 1, 0, [3]), [[1], [2], [9], [4]])
    value(g, 'all of 1,000 years', 1000, Y(1, 5), [[5] * 1000]); value(g, 'the last of 1,000 years', 1, Y(1, 5), [[4] * 999 + [5]]); value(g, 'one known of 1,000 years', 1, Y(1, 5), [[BLANK] * 999 + [5]]); value(g, 'one known of 1,000 years, below', 0, Y(1, 5), [[BLANK] * 999 + [4]])
    value(g, '20 columns together', 1, Y(20, 20), [[1, 1]] * 19 + [[1, 0]]); value(g, 'one of 20 columns is blank in the first year', 1, Y(20, 0), [[1, 1]] * 19 + [[BLANK, 1]]); value(g, 'a limit below 0', 2, Y(1, -3), [[-3, -4, 0]]); value(g, 'the largest limit', 0, Y(1, 10 ** 16), [[A14]]); value(g, 'the smallest limit', 1, Y(1, -10 ** 16), [[-A14]])
    value(g, 'the reason is that of the first year', LINE, Y(2, 5, 0), [[1, BLANK], [LINE, 1]]); value(g, 'in one year that of the first column', BLANK, Y(2, 5, 0), [[BLANK, 1], [LINE, 1]]); value(g, 'and with no year known', LINE, Y(2, 5), [[1, BLANK], [LINE, 1]])
    g = 'shares and trends'; P = (PART, 1, 0, [1, 2]); Q = (PART, 0, 0, [1, 2])
    value(g, 'three shares', (47, 180), P, [[1, 1, 1], [3, 4, 5]]); value(g, 'one used of 1,000', (3, 7), P, [[BLANK] * 999 + [3], [7] * 1000]); value(g, 'all of 1,000', (1001, 2000), P, [[1] * 999 + [2], [2] * 1000]); value(g, 'a whole of 0 is left out', (1, 2), P, [[1] * 1000, [0] * 999 + [2]])
    value(g, 'a share below 0', (-1, 2), P, [[-1], [2]]); value(g, 'more than the whole', (5, 2), P, [[5], [2]]); value(g, 'only wholes of 0', NONE, P, [[1, 1], [0, 0]]); value(g, 'a whole of 0, strict', (1, 2), Q, [[1, 1], [0, 2]]); value(g, 'the same column twice', 1, (PART, 1, 0, [1, 1]), [[3, 4]]); value(g, 'the two the other way', 4, (PART, 1, 0, [2, 1]), [[1], [4]])
    value(g, 'the first cell gives the reason', LINE, P, [[LINE], [BLANK]]); value(g, 'the whole is blank', BLANK, P, [[1], [BLANK]]); value(g, 'strict with a blank whole', BLANK, Q, [[1, 1], [2, BLANK]]); value(g, 'strict, the earlier year', LINE, Q, [[1, BLANK, 1], [LINE, 1, 1]]); value(g, 'the blank whole is left out', (1, 2), P, [[1, 1], [2, BLANK]]); value(g, 'a blank and a whole of 0', NONE, P, [[BLANK, 1], [1, 0]])
    R = (TREND, 1, 0, [1]); up = [1, 2, 3, 4, 5]
    value(g, 'five rising years', 1, R, [up]); value(g, 'five falling years', -1, R, [up[::-1]]); value(g, 'five equal years', 0, R, [[3] * 5]); value(g, 'four known of five', NONE, R, [[1, 2, BLANK, 4, 5]]); value(g, 'five known of 1,000', 1, R, [[BLANK] * 995 + up]); value(g, 'five known of six, strict', BLANK, (TREND, 0, 0, [1]), [up + [BLANK]])
    value(g, '1,000 rising years', 1, R, [list(range(1000))]); value(g, 'the least chance', 0, R, [up], crit=10 ** 9); value(g, 'every rise is a trend', 1, R, [[1, 2, 3, 5, 4]], crit=0); value(g, 'one pair out of order', 0, R, [[1, 2, 3, 5, 4]])
    # 5 years without a tie: |S| = 10, 18 . 81 . 10^8 = crit . 300 at crit = 486,000,000, the last one that is no trend.
    value(g, 'just a trend', 1, R, [up], crit=485_999_999); value(g, 'just none', 0, R, [up], crit=486_000_000)
    # Two equal of 6 years: S = 14 and V = 6 . 5 . 17 - 2 . 1 . 9 = 492; three equal of 7: S = 18 and V = 7 . 6 . 19 - 3 . 2 . 11 = 732. The last crit with a trend is below 18 (S - 1)^2 . 10^8 / V.
    for name, l, crit in (('two equal of 6 years', [1, 1, 2, 3, 4, 5], 618_292_682), ('three equal of 7 years', [1, 2, 2, 2, 3, 4, 5], 710_655_737)):
        for k, turn in ((l, 1), (l[::-1], -1)): value(g, f'{name}, {turn}', turn, R, [k], crit=crit); value(g, f'{name}, {turn}, no trend', 0, R, [k], crit=crit + 1)
def names():
    g = 'names'; W = lambda name, v, s, table=1, **o: value(g, name, v, (NAME, 1, table, [1]), names=[[s]], **o)
    for s, v in (('safe', 0), ('Semi-Critical', 1), ('CRITICAL', 2), ('over  exploited', 3), ('Over_Exploited ', 3), ('not assessed', 4), ('Not Accessed', 4), ('', BLANK), (' - ', BLANK), ('No Data', BLANK), ('saline', NONE), ('safer', NONE), ('hard rock', NONE), ('x' * 1000, NONE), (' ' * 996 + 'safe', 0), *((i, (None, i)) for i in range(1, 6))):
        W(f'class {str(s)[-20:]!r}', v, s)
        if v != 4: W(f'class {str(s)[-20:]!r}, blank', v, s, unrated=1)
    for s in ('not assessed', 'Not Accessed', 'NOT_ASSESSED'): W(f'class {s!r}, blank', BLANK, s, unrated=1)
    for s, v in (('Hard Rock', 0), ('alluvium', 1), ('Alluvial', 1), ('safe', NONE), ('', BLANK), (2, LINE)): W(f'aquifer {s!r}', v, s, table=0); W(f'aquifer {s!r}, blank', v, s, table=0, unrated=1)
    for c, v in ((9, 3), (10, 3), (13, 3), (45, 3), (95, 3), (32, 3), (8, NONE), (11, NONE), (12, NONE), (14, NONE), (0, NONE), (31, NONE), (44, NONE), (46, NONE), (94, NONE), (96, NONE), (160, NONE)): W(f'over exploited with the sign {c}', v, f'over{chr(c)}exploited')
    value(g, 'the third column of names', 2, (NAME, 1, 1, [3]), names=[['safe'], [3], ['critical'], ['']]); value(g, 'gaps has no effect', 2, (NAME, 0, 1, [1]), names=[['critical']]); value(g, 'gaps has no effect on lines', 1, (THERE, 0, 0, [1]), [[BLANK]]); value(g, 'the largest sign', NONE, (NAME, 1, 1, [1]), names=[['\U0010ffff']])
def villages():
    g = 'villages'; V = lambda name, v, l, values, op=3, up=17, down=1, f=1, **o: one(g, name, v, lists=l, values=values, figure=(VILLAGE, 1, 0, [f]), condition=(op, up, down), **o)
    A = [(1, 5), (2, 18), (3, None), (4, 1), (4, 2)]; own = lambda *l: [(1, list(l))]
    V('one that meets', 1, own(1, 2), [A]); V('none that meets', 0, own(1, 4, 1), [[(1, 5), (4, 1)]]); V('blank and one that meets', 1, own(3, 2), [A]); V('blank and none that meets', BLANK, own(3, 1), [A]); V('no line', LINE, own(1, 9), [A]); V('two amounts', DIFFER, own(1, 4), [A]); V('an absent layer', LAYER, own(1), [None])
    V('the first reason in the order of the list', DIFFER, own(1, 4, 3, 9), [A]); V('another order', LINE, own(9, 3, 4), [A]); V('one meets behind three that are not known', 1, own(9, 3, 4, 2), [A]); V('a village twice', 0, own(1, 1), [A]); V('no village below 1', 0, own(0, -7, 1), [A]); V('the mark is no village', 0, own(None, 1), [A]); V('only the mark', 0, own(None), [A])
    V('a missing list', BLANK, [(1, None)], [A]); V('a list of another watershed', LINE, [(2, [2])], [A]); V('the same list twice', 1, own(1, 2) * 2, [A]); V('another order of the list', DIFFER, own(1, 2) + own(2, 1), [A]); V('a list with an entry twice', DIFFER, own(2) + own(2, 2), [A]); V('a list and a blank', DIFFER, own(2) + [(1, None)], [A]); V('two blanks', BLANK, [(1, None)] * 2, [A]); V('the third line differs', DIFFER, own(2) * 2 + own(1), [A]); V('the mark is an entry', DIFFER, own(2) + own(2, None), [A]); V('the mark twice', 1, own(None, 2) * 2, [A])
    V('the same amount twice', 1, own(2), [[(2, 18), (5, 1), (2, 18)]]); V('blank twice', BLANK, own(2), [[(2, None)] * 2]); V('an amount and a blank', DIFFER, own(2), [[(2, 18), (2, None)]]); V('the third amount differs', DIFFER, own(2), [[(2, 18)] * 2 + [(2, 19)]]); V('the second layer', 1, own(2), [[(2, 1)], [(2, 18)], [(2, 1)]], f=2)
    V('all fail but the last of 10,000', 1, own(*range(1, 10_001)), [[(i, 17 + (i == 10_000)) for i in range(1, 10_001)]]); V('one village 9,999 times and then another', 1, own(*[1] * 9_999, 2), [A]); V('10,000 that fail', 0, own(*range(1, 10_001)), [[(i, 17) for i in range(1, 10_001)]]); V('one blank of 10,000', BLANK, own(*range(1, 10_001)), [[(i, 17 if i < 10_000 else None) for i in range(1, 10_001)]])
    far = 10 ** 15; V('numbers of villages with the same end', 1, own(3 + far), [[(3, 1), (3 + far, 18), (3 + 2 * far, 2)]]); V('and the other', 0, own(3, 3 + 2 * far), [[(3, 1), (3 + far, 18), (3 + 2 * far, 2)]]); V('a village of 30 digits', 1, own(10 ** 30), [[(10 ** 30, 18)]]); V('both, one of which is not known', BLANK, own(3, 3 + far), [[(3, 1), (3 + far, None)]])
    V('an amount of -10^12 is known', 0, own(1), [[(1, -10 ** 12)]]); V('the largest amount', 1, own(1), [[(1, A14)]]); V('the smallest amount', 1, own(1), [[(1, -A14)]], op=1, up=-A14); V('strict', 1, own(3, 2), [A], **{})
    one(g, 'gaps has no effect', 1, lists=own(3, 2), values=[A], figure=(VILLAGE, 0, 0, [1]), condition=(3, 17, 1))
    for op, want in ((1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)): V(f'sign {op}, one of two', want, own(1, 2), [[(1, 18), (2, 17)]], op=op, up=35 if op in (3, 4) else 17, down=2 if op in (3, 4) else 1)
def signs():
    g = 'signs and limits'
    for op, wants in ((1, (0, 1, 0)), (2, (1, 0, 1)), (3, (0, 0, 1)), (4, (1, 0, 0)), (5, (0, 1, 1)), (6, (1, 1, 0))):
        for v, w in zip((9, 10, 11), wants): one(g, f'{v}, sign {op}, 10', w, [[[v]]], figure=(MEAN, 1, 0, [1]), condition=(op, 10, 1)); one(g, f'{v}, sign {op}, 5 as a half', w, [[[v, 0]]], figure=(MEAN, 1, 0, [1]), condition=(op, 10, 2))
        for u in (0, 1): one(g, f'unknown {u}, sign {op}', 0 if u else BLANK, [[[BLANK]]], figure=(MEAN, 1, 0, [1]), condition=(op, 10, 1), unknown=u)
    for up, down, op, w in ((T300, 1, 4, 1), (T300, 1, 3, 0), (-T300, 1, 3, 1), (T300, T300, 1, 1), (T300 - 1, T300, 3, 1), (T300, T300 - 1, 4, 1), (-1, T300, 3, 1), (1, T300, 3, 1)): one(g, f'the largest limits, sign {op}', w, [[[1]]], figure=(MEAN, 1, 0, [1]), condition=(op, up, down))
def patterns():
    """Figures 1 to 5 are 1, 0, blank, no line and no layer, asked whether they are 1, so a condition holds, fails, or is unknown."""
    g = 'patterns'; Y, N, B, L, K = range(1, 6); C = [[[v]] for v in (1, 0, BLANK, LINE, LAYER)]; F = [(MEAN, 1, 0, [i]) for i in range(1, 6)]
    def P(name, *l, **o):
        """Each is the conditions, whether it counts, its state and how many hold."""
        on = lambda t: sum(c and t(s) for _, c, s, _ in l); q = m.line(C, [], None, [], F, [(c, [(i, 1, 1, 1) for i in x]) for x, c, _, _ in l], **o); full = lambda s: s == 1; gap = lambda s: isinstance(s, tuple)
        ask(g, name, q, answer([([(s, k) for *_, s, k in l], on(full), on(gap))], [(int(full(s)), int(gap(s))) for *_, s, _ in l]))
    P('all hold', ([Y] * 20, 1, 1, 20)); P('the last of 20 fails', ([Y] * 19 + [N], 1, 0, 19)); P('the last of 20 is unknown', ([Y] * 19 + [B], 1, BLANK, 19)); P('one fails and one is unknown', ([B, N, Y], 1, 0, 1)); P('unknown in front of 19 that hold', ([L] + [Y] * 19, 1, LINE, 19)); P('19 unknown and one that fails', ([B] * 19 + [N], 1, 0, 0)); P('one holds of 20', ([B] * 19 + [Y], 1, BLANK, 1))
    P('the order gives the reason', ([Y, B, L, K], 1, BLANK, 1), ([L, B, Y, K], 1, LINE, 1), ([K, L, B, Y], 1, LAYER, 1)); P('an order without effect', ([Y, N, B], 1, 0, 1), ([B, Y, N], 1, 0, 1), ([N, B, Y], 1, 0, 1)); P('unknown fails', ([Y, B], 1, 0, 1), ([B], 1, 0, 0), ([Y], 1, 1, 1), unknown=1)
    P('what counts', ([Y], 1, 1, 1), ([Y], 0, 1, 1), ([B], 1, BLANK, 0), ([B], 0, BLANK, 0), ([N], 1, 0, 0), ([N], 0, 0, 0)); P('100 patterns that hold', *[([Y], 1, 1, 1)] * 100); P('100 patterns that are unknown', *[([B], 1, BLANK, 0)] * 100); P('one counts of 100', *[([Y], 0, 1, 1)] * 99, ([Y], 1, 1, 1)); P('no pattern')
    ask(g, 'nothing at all', m.line([], [], None, [], [], [], W=0), [0]); ask(g, 'three watersheds and no pattern', m.line([], [], None, [], [], [], W=3), [0] * 7)
    ask(g, 'the last of 1,000 figures', m.line([[[1]], [[5]]], [], None, [], [(MEAN, 1, 0, [1])] * 999 + [(MEAN, 1, 0, [2])], [(1, [(1000, 1, 5, 1)]), (1, [(999, 1, 5, 1)])]), answer([([(1, 1), (0, 0)], 1, 0)], [(1, 0), (0, 0)]))
def watersheds():
    g = 'watersheds'; H, F, U = ([(1, 1)], 1, 0), ([(0, 0)], 0, 0), ([(BLANK, 0)], 0, 1); at = {1: H, 0: F, None: U}
    def S(name, l): ask(g, name, m.line([[[BLANK if v is None else v] for v in l]], [], None, [], [(MEAN, 1, 0, [1])], [(1, [(1, 1, 1, 1)])]), answer([at[v] for v in l], [(l.count(1), l.count(None))]))
    S('all orders', [1, 0, None]); S('another order', [None, 1, 0]); S('the last of 3,000 holds', [0] * 2999 + [1]); S('3,000 that hold', [1] * 3000); S('one holds and 2,999 are unknown', [None] * 2999 + [1]); S('one is unknown', [0] * 2999 + [None]); S('none', [0] * 5)
    # Each watershed has its own row, name and list, in each of several columns.
    ask(g, 'nothing is taken from a neighbour', m.line([[[1, 2], [3, 4], [5, 6]], [[7], [8], [9]]], [['safe', 'critical', 3], ['alluvium', '', 'hard rock']], [(3, [30]), (1, [10, 20]), (2, [20])], [[(10, 1), (20, 2), (30, 3)]],
        [(TOTAL, 1, 0, [1]), (MEAN, 1, 0, [2]), (NAME, 1, 1, [1]), (NAME, 1, 0, [2]), (VILLAGE, 1, 0, [1])], [(1, [(1, 1, 7, 1)]), (1, [(2, 5, 8, 1)]), (0, [(3, 1, 2, 1)]), (1, [(4, 1, 0, 1)]), (1, [(5, 1, 2, 1)])]),
        answer([([(0, 0), (0, 0), (0, 0), (0, 0), (1, 1)], 1, 0), ([(1, 1), (1, 1), (1, 1), (BLANK, 0), (1, 1)], 3, 1), ([(0, 0), (1, 1), (DIFFER, 0), (1, 1), (0, 0)], 2, 0)], [(1, 0), (2, 0), (1, 1), (1, 1), (2, 0)]))

def others():
    """What a condition more, a cap or a value that is read as another one would change, each at the place where it begins to matter."""
    g = 'one step further'; R = (TREND, 1, 0, [1]); T = lambda name, l, last: [value(g, f'{name}, {t}{", no trend" if c > last else ""}', 0 if c > last else t, R, [l if t > 0 else l[::-1]], crit=c) for t in (1, -1) for c in (last, last + 1)]
    # The last crit with a trend is below 18 (|S| - 1)^2 . 10^8 / V. The values of S and V are 4 and 5 . 4 . 15 = 300, and 28 and 9 . 8 . 23 - 4 . 3 . 13 = 1,500.
    T('a small crit', [1, 4, 2, 5, 3], 53_999_999); T('four equal of 9 years', [1, 2, 2, 2, 2, 4, 3, 5, 6], 874_799_999)
    # 11 years with S = 37 and V = 11 . 10 . 27 = 2,970: 18 . 36^2 . 10^8 / 2,970 = 785,454,545.45.
    T('11 years', [2, 1, 5, 3, 7, 4, 9, 8, 6, 11, 10], 785_454_545); value(g, 'the first year as low as the last', 1, R, [[*range(1, 12), 1]]); value(g, '70 rising years and 30 equal ones', 1, R, [[*range(70), *[69] * 30]]); value(g, '30 equal years and 70 falling ones', -1, R, [[70] * 30 + [*range(70, 0, -1)]])
    V = lambda name, v, a, op, up=0: one(g, name, v, lists=[(1, [5])], values=[[(5, a)]], figure=(VILLAGE, 1, 0, [1]), condition=(op, up, 1))
    V('an amount of 0 is known', 1, 0, 1); V('0 is not above 0', 0, 0, 3); V('0 is below 1', 1, 0, 4, 1); one(g, '0 and a blank differ', DIFFER, lists=[(1, [5])], values=[[(5, 0), (5, None)]], figure=(VILLAGE, 1, 0, [1]), condition=(1, 0, 1))
    value(g, 'a sum of 20,000 cells', 20_000 * A14, (TOTAL, 1, 0, list(range(1, 21))), [[A14] * 1000] * 20); value(g, 'the last of 1,001 columns', 7, (TOTAL, 1, 0, [1001]), [[1]] * 1000 + [[7]]); value(g, 'column 100 beside 1,001', 1, (TOTAL, 1, 0, [100]), [[1]] * 1000 + [[7]])
    value(g, 'the last of 300 columns of names', 2, (NAME, 1, 1, [300]), names=[['safe']] * 299 + [['critical']]); one(g, 'the last of 300 layers', 1, lists=[(1, [5])], values=[[(5, 1)]] * 299 + [[(5, 18)]], figure=(VILLAGE, 1, 0, [300]), condition=(3, 17, 1))
    ask(g, 'a year behind the hundredth in the first of two watersheds', m.line([[[0] * 100 + [5], [0] * 101]], [], None, [], [(TOTAL, 1, 0, [1])], [(1, [(1, 1, 5, 1)])]), answer([([(1, 1)], 1, 0), ([(0, 0)], 0, 0)], [(1, 0)]))
    one(g, '20,000 lines of lists', 1, lists=[(2, [1])] * 20_000 + [(1, [5])], values=[[(4, 1)] * 20_000 + [(5, 18)]], figure=(VILLAGE, 1, 0, [1]), condition=(3, 17, 1))
    # Changes that no other answer of this file finds.
    value(g, 'a total below 0', -10, (TOTAL, 1, 0, [1]), [[-5, -5]]); value(g, 'gains and losses', -2, (TOTAL, 1, 0, [1]), [[3, -5]])
    value(g, 'a mean below 0', (-5, 2), (MEAN, 1, 0, [1]), [[-3, -2]]); value(g, 'a year that adds up to less than 0', 1, (YEARS, 1, -5, [1, 2]), [[-3], [-2]])
    ask(g, 'a cell that no figure asks for', m.line([[[1]]], [], None, [], [], [], W=1)[:-3] + [7, 3, 0], [13]); ask(g, 'and one that is right', m.line([[[1]]], [], None, [], [], [], W=1), [0, 0, 0])
    one(g, 'lists that differ in a mark', DIFFER, lists=[(1, [5]), (1, [None])], values=[[(5, 18)]], figure=(VILLAGE, 1, 0, [1]), condition=(3, 17, 1)); one(g, 'and the other way', DIFFER, lists=[(1, [None]), (1, [5])], values=[[(5, 18)]], figure=(VILLAGE, 1, 0, [1]), condition=(3, 17, 1))
    ask(g, 'a line of the lists for watershed 100,001', m.line([], [], [(100_001, [])], [], [], [], W=0), [0])
    # 1,000 different years with 2 more pairs up than down: V = 1,000 . 999 . 2,005 = 2,002,995,000, and 18 . 1 . 10^8 is above 0 . V and not above 1 . V.
    l, down, rest = [], 249_749, list(range(1000))
    while rest: k = min(down, len(rest) - 1); down -= k; l.append(rest.pop(k))
    value(g, 'crit 0', 1, R, [l], crit=0); value(g, 'crit 1', 0, R, [l], crit=1)
    for i in range(1, 6): value(g, f'column {i} of five', i, (MEAN, 1, 0, [i]), [[1], [2], [3], [4], [5]])
    W = 100_000; ask(g, 'the last of 100,000 watersheds holds', m.line([[[0]] * (W - 1) + [[1]]], [], None, [], [(MEAN, 1, 0, [1])], [(1, [(1, 1, 1, 1)])]), answer([([(0, 0)], 0, 0)] * (W - 1) + [([(1, 1)], 1, 0)], [(1, 0)]))

# {1 Refusals}  Words of one question, each with a value that is refused. Alone each gives its number; of two the smaller one.
BASE = dict(columns=[[[1, 2], [3, 4]], [[5, 6], [7, 8]], [[1], [2]]], names=[['safe', 'critical']], lists=[(1, [1, 2]), (2, [2])], values=[[(1, 5), (2, None)]],
    figures=[(MEAN, 1, 0, [1]), (PART, 1, 0, [1, 2]), (YEARS, 1, 3, [1, 2]), (THERE, 0, 0, [3]), (NAME, 1, 1, [1]), (VILLAGE, 1, 0, [1]), (TOTAL, 0, 0, [1, 3])], patterns=[(1, [(1, 3, 0, 1), (2, 3, 0, 1)]), (0, [(7, 1, 4, 1)])])
def broken():
    """Changes of BASE by name, with what they give alone."""
    from copy import deepcopy as copy
    def at(path, v):
        def f(b):
            *way, last = path; x = b
            for k in way: x = x[k]
            if isinstance(x, tuple): raise TypeError
            x[last] = v
        return f
    def part(field, i, j, v):
        def f(b): t = list(b[field][i]); t[j] = v; b[field][i] = tuple(t)
        return f
    def condition(i, j, k, v):
        def f(b): c, l = b['patterns'][i]; l = list(l); t = list(l[j]); t[k] = v; l[j] = tuple(t); b['patterns'][i] = (c, l)
        return f
    more = lambda field, v: lambda b: b[field].append(v); o = lambda k, v: lambda b: b.__setitem__(k, v)
    l = [(f'{k} {v}', 11, o(k, v)) for k, vs in (('unknown', (-1, 2, None)), ('unrated', (-1, 2, None)), ('crit', (-1, 10 ** 9 + 1, None))) for v in vs]
    l += [(f'figure {i} word {j} is {v}', 11, part('figures', i, j, v)) for i, j, vs in ((0, 0, (0, 9, None)), (0, 1, (-1, 2, None)), (0, 2, (1, -1, None)), (1, 2, (1,)), (3, 2, (1,)), (5, 2, (1,)), (6, 2, (1,)), (2, 2, (10 ** 16 + 1, -10 ** 16 - 1, None)), (4, 2, (-1, 2, None))) for v in vs]
    l += [(f'figure {i} has the columns {str(c)[:20]}', 11, part('figures', i, 3, c)) for i, cs in enumerate((([], [1, 2], [0], [99], [None]), ([1], [1, 2, 2], [1, 3], [0, 1], [1, 99]), ([], [1, 1], [1, 3], [99], [1] * 21), ([], [1], [3, 3], [0]), ([], [2], [0], [1, 1]), ([], [2], [0]), ([], [1, 1], [3, 1, 3], [1, 3, 3], [99], [0], [1, 99], [1, 0]))) for c in cs]
    l += [(f'condition word {k} is {v}', 11, condition(1, 0, k, v)) for k, vs in ((0, (0, 2000, None)), (1, (0, 7, None)), (2, (T300 + 1, -T300 - 1, None)), (3, (0, -1, T300 + 1, None))) for v in vs] + [(f'counted {v}', 11, part('patterns', 1, 0, v)) for v in (-1, 2, None)]
    l += [('21 columns in a total', 11, lambda b: (b['columns'].extend([[[1], [1]]] * 18), part('figures', 6, 3, list(range(1, 22)))(b))), ('21 columns in the years', 11, lambda b: (b['columns'].extend([[[1, 1], [1, 1]]] * 19), part('figures', 2, 3, [1, 2, *range(4, 23)])(b)))]
    l += [('no condition', 12, more('patterns', (1, []))), ('21 conditions', 12, more('patterns', (1, [(1, 3, 0, 1)] * 21))), ('101 patterns', 12, lambda b: b['patterns'].extend([(1, [(1, 3, 0, 1)])] * 99)), ('1,001 figures', 12, lambda b: b['figures'].extend([(MEAN, 1, 0, [1])] * 994)),
          ('a column without a year', 12, more('columns', [[], []])), ('a column of 1,001 years', 12, more('columns', [[1] * 1001] * 2)), ('a name of 1,001 signs', 12, at(('names', 0, 0), 'x' * 1001)), ('a list of 10,001', 12, more('lists', (3, [1] * 10_001)))]
    l += [('a value of 10^14 + 1', 13, at(('columns', 0, 0), [A14 + 1, 1])), ('a value of -10^14 - 1', 13, at(('columns', 0, 0), [-A14 - 1, 1])), ('a whole below 0', 13, at(('columns', 1, 1), [7, -1])), ('a value with a reason', 13, at(('columns', 2, 1), [(3, 4)])), ('no value and no reason', 13, at(('columns', 2, 1), [(None, 0)])), ('the reason 6', 13, at(('columns', 2, 1), [(None, 6)])), ('the reason -1', 13, at(('columns', 2, 1), [(None, -1)])), ('the reason is a mark', 13, at(('columns', 2, 1), [(None, None)])),
          ('a sign of -1', 13, lambda b: b.__setitem__('sign', -1)), ('a sign of 1,114,112', 13, lambda b: b.__setitem__('sign', 1_114_112)), ('a sign is a mark', 13, lambda b: b.__setitem__('sign', None)), ('the name has the reason 0', 13, at(('names', 0, 1), 0)), ('the name has the reason 6', 13, at(('names', 0, 1), 6)),
          *((f'the key {k} of a list', 13, more('lists', (k, [1]))) for k in (0, -1, None)), *((f'the key {k} of an amount', 13, lambda b, k=k: b['values'][0].append((k, 1))) for k in (0, -1, None)), ('an amount of 10^14 + 1', 13, lambda b: b['values'][0].append((3, A14 + 1))), ('an amount of -10^14 - 1', 13, lambda b: b['values'][0].append((3, -A14 - 1)))]
    for name, a, f in l:
        def both(b, f=f): f(b); return b
        yield name, a, both, copy
def build(b):
    sign = b.pop('sign', 0); q = m.line(**b)
    if sign != 0: at = 11 + sum(1 + 2 * sum(map(len, rows)) for rows in b['columns']); q[at + 2] = sign
    return q
def refusals():
    g = 'refusals'; l = list(broken()); from copy import deepcopy as copy; good = build(copy(BASE)); ask(g, 'the question itself', good, answer([([(1, 2), (1, 1)], 1, 0), ([(1, 2), (0, 0)], 1, 0)], [(2, 0), (1, 0)]))
    for name, a, f, _ in l: ask(g, name, build(f(copy(BASE))), [a])
    for (n1, a, f, _), (n2, b, h, _) in itertools.combinations(l, 2):
        if n1[:12] == n2[:12]: continue
        try: q = build(h(f(copy(BASE))))
        except (IndexError, TypeError): continue
        ask('two at once', f'{n1}, {n2}', q, [min(a, b)])
    # W, words that are none, and counts.
    for w in (-1, 100_001, None, -10 ** 30): ask(g, f'W {w}', put(good, (2, w)), [11]); ask(g, f'W {w} and nothing more', good[:2] + [w], [11]); ask(g, f'W {w} beside a word that is none', put(good, (2, w), (7, 'x')), [11])
    ask(g, 'W is no word', put(good, (2, 'x')), [2]); ask(g, 'nothing', [], [2]); ask(g, 'one word', [5], [2]); ask(g, 'two words', [5, 315], [2]); ask(g, 'another section', put(good, (0, 4)), [2]); ask(g, 'another entry', put(good, (1, 314)), [2]); ask(g, 'a mark for the section', put(good, (0, None)), [2])
    for i in range(3, len(good)): ask(g, f'word {i} is none', put(good, (i, 'x')), [2]); ask(g, f'only {i} words', good[:i], [2])
    for i in (6, 7, 8, 9, 10, 11): ask(g, f'count {i} is -1', put(good, (i, -1)), [2]); ask(g, f'count {i} is a mark', put(good, (i, None)), [2])
    first = lambda *k: len(m.line(**({'columns': BASE['columns'], 'names': [], 'lists': None, 'values': [], 'figures': [], 'patterns': [], 'W': 2} | {f: BASE[f] for f in k})))
    for name, i in (('a name', first() - 1), ('the lists', first('names') - 1), ('a layer', first('names', 'lists'))):
        for v in (2, -1, None): ask(g, f'the word in front of {name} is {v}', put(good, (i, v)), [2])
    ask(g, '100,000 watersheds', m.line([], [], None, [], [], [], W=100_000), [0] * 200_001); ask(g, '100,001 watersheds', m.line([], [], None, [], [], [], W=100_001), [11])
    b = copy(BASE); b['names'].append(['safe', 'x' * 1001]); ask(g, 'a name of 1,001 signs in the second column', build(b), [12])
    for k in (0, None): b = copy(BASE); b['values'].append([(k, 1)]); ask(g, f'the key {k} in the second layer', build(b), [13])
    ask(g, 'a list with the length -1', m.line([], [], [(1, [])], [], [], [], W=1)[:-1] + [-1], [2])
    ask(g, 'one word more', good + [0], [2]); ask(g, 'one watershed more', put(good, (2, 3)), [2]); ask(g, 'no question with a wrong argument', put(good, (3, 9)) + [0], [2])
    # What plays no part is looked at too, and what is at the end of its range is taken.
    big = copy(BASE); big['columns'][0][0] = [A14, A14]; big['columns'][2] = [[-A14], [0]]; big['lists'].append((99, [None, -5])); big['values'][0] += [(99, A14), (98, -A14)]; big['crit'] = 10 ** 9; ask(g, 'the ends are taken', build(big), answer([([(1, 2), (0, 0)], 1, 0), ([(1, 2), (0, 0)], 1, 0)], [(2, 0), (0, 0)]))
    empty = lambda years, kind, n=1: m.line([[]] * n, [], None, [], [(kind, 1, 0, list(range(1, n + 1)))], [], W=0)
    q = empty(1, PART, 2); ask(g, 'without a watershed two columns have their years', q[:11] + [5, 1] + q[13:], [11]); ask(g, 'and a column of 0 years', put(empty(1, MEAN), (11, 0)), [12]); ask(g, 'and one of 1,001', put(empty(1, MEAN), (11, 1001)), [12]); ask(g, 'one of 1,001 for lines', put(empty(1, THERE), (11, 1001)), [11]); ask(g, 'one of 0 for lines', put(empty(1, THERE), (11, 0)), [12])
    one_ = lambda n, kind: m.line([[[1] * n]], [], None, [], [(kind, 1, 0, [1])], []); ask(g, '1,001 years for lines', one_(1001, THERE), [11]); ask(g, 'no year for lines', one_(0, THERE), [12]); ask(g, 'two years for lines', one_(2, THERE), [11]); ask(g, 'columns of names without a watershed', put(m.line([], [], None, [], [], [], W=0), (7, 10 ** 30)), [0])
    ask(g, 'layers that say neither 0 nor 1', put(m.line([], [], None, [], [], [], W=0), (11, 2)), [2]); ask(g, 'a layer of amounts that says 2', m.line([], [], None, [None], [], [], W=0)[:-1] + [2], [2]); ask(g, 'a name that says 2', m.line([], [[1]], None, [], [], [], W=1)[:11] + [2, 1, 0], [2])

# {1 By chance}
def chance(n, seed):
    r = random.Random(seed); few = lambda *l: r.choice(l)
    TEXTS = ['Safe', 'semi-critical', ' CRITICAL ', 'over  exploited', 'Not Accessed', 'not_assessed', '', 'no data', 'x', 'hard rock', 'Alluvial', 1, 2, 3, 4, 5]
    for i in range(n):
        W = few(0, 1, 1, 2, 3, 5); y = r.randint(1, 8); ys = [few(y, y, 1) for _ in range(r.randint(1, 5))]; holes = few(0, 0, .1, .4, .9); low, high = few(0, 0, -3), few(2, 5, A14); cell = lambda: (None, few(1, 2, 3, 4, 4, 5)) if r.random() < holes else r.randint(low, high)
        columns = [[[cell() for _ in range(k)] for _ in range(W)] for k in ys]; names_ = [[few(*TEXTS) for _ in range(W)] for _ in range(r.randint(0, 2))]; entry = lambda: few(1, 2, 3, 4, 5, 6, 0, None)
        lists = None if r.random() < .1 else [(few(*range(1, W + 2)), None if r.random() < .1 else [entry() for _ in range(r.randint(0, 5))]) for _ in range(r.randint(0, 2 * W))]; lists = lists and lists + [few(*lists) for _ in range(few(0, 0, 2))]
        values = [None if r.random() < .1 else [(few(1, 2, 3, 4, 5, 6), None if r.random() < holes / 2 else few(0, 1, 2, 3)) for _ in range(r.randint(0, 8))] for _ in range(r.randint(0, 3))]; figures = []
        for _ in range(r.randint(1, 7)):
            k = few(*range(1, 7), *([7] * 2 if names_ else []), *([8] * 3 if values else [])); alike = few(*ys); same = [j for j, v in enumerate(ys, 1) if v == alike]; single_ = [j for j, v in enumerate(ys, 1) if v == 1]
            if k == 6 and not single_: k = 1
            c = [few(*same), few(*same)] if k == 3 else r.sample(same, r.randint(1, len(same))) if k == 5 else r.sample(range(1, len(ys) + 1), r.randint(1, len(ys))) if k == 4 else [few(*single_)] if k == 6 else [r.randint(1, len(names_ if k == 7 else values if k == 8 else ys))]
            figures.append((k, r.randint(0, 1), r.randint(-3, 7) if k == 5 else r.randint(0, 1) if k == 7 else 0, c))
        patterns_ = [(r.randint(0, 1), [(r.randint(1, len(figures)), r.randint(1, 6), r.randint(-1, 4), few(1, 1, 2, 3)) for _ in range(few(1, 1, 2, 3, 6))]) for _ in range(r.randint(0, 6))]
        q = m.line(columns, names_, lists, values, figures, patterns_, W=W, unknown=r.randint(0, 1), unrated=r.randint(0, 1), crit=few(CRIT, CRIT, 0, 10 ** 9))
        if W == 0:
            at = 11
            for k in ys: q[at] = k; at += 1
        ask('by chance', f'number {i}', q, m.pattern_engine(q))
        if i % 4 == 0: q = put(q, (r.randrange(len(q)), few(None, 'x', -1, 0, 1, 2, 7, 10 ** 15, 10 ** 30))); ask('one word changed', f'number {i}', q, m.pattern_engine(q))

def run(program, lines):
    with tempfile.TemporaryDirectory(prefix='engine-', dir=os.environ.get('TMPDIR')) as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(''.join(l + '\n' for l in lines))
        try: r = subprocess.run([program, i, o], capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired: return ['the program took more than 600 s']
        return o.read_text().split('\n')[:-1] if r.returncode == 0 else [f'the program ended with {r.returncode}']
def written(): rule(); rows(); names(); villages(); signs(); patterns(); watersheds(); others(); refusals()
def by_hand():
    """The answers by hand for native/every_change.py: all but the longest questions."""
    asked.clear(); rule(); rows(); names(); villages(); signs(); patterns(); watersheds(); others(); refusals(); return [(n, q, a) for g, n, q, a in asked if g != 'two at once' and len(q) < 12_000]
if __name__ == '__main__':
    written()
    for g, name, q, want in asked if sys.argv[2:] != ['written'] else []:  # model.py gives the answers by chance below, so it has to give those by hand
        if m.pattern_engine(q) != want: print(f'WRONG model.py, {g}, {name}'); sys.exit(1)
    if sys.argv[2:] != ['written']: chance(*(list(map(int, sys.argv[2:])) or [20_000, 1]))
    got = run(sys.argv[1], [m.text(q) for _, _, q, _ in asked]); bad = 0; groups = {}; figures = 0
    for (g, name, q, want), v in itertools.zip_longest(asked, got, fillvalue=None) if len(got) == len(asked) else [(a, got[0] if got else '') for a in asked]:
        groups.setdefault(g, 0); groups[g] += 1; want = m.text(want); figures += g == 'by chance' and want[:2] == '0 '
        if v != want: bad += 1; bad <= 12 and print(f'WRONG {g}, {name}: {m.text(q)[:150]}\n   {str(v)[:220]}\n   and not {want[:220]}')
    if len(sys.argv) < 3 and figures < 1000: print('fewer than 1,000 questions by chance with figures'); bad += 1
    print(', '.join(f'{g} {n}' for g, n in groups.items()) + f'; {len(asked)} questions, {bad} wrong'); sys.exit(bad > 0)
