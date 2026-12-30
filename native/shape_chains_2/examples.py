"""The examples of the rule and others at the ends of each range, with answers worked out by hand from the words, and questions made by chance with the answers of model.py.
examples.py FOLDER [COUNT SEED] runs them all with the program shape_chains_2 in FOLDER. Each stands as [case(name, question, answer)]; M is missing. No answer of [words],
[places], [stamps], [kinds], [steps] and [refusals] is taken from model.py: each step of the rule has one there in which it shows when the step is left out."""
import pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
M = None; D = 10 ** 15; asked = []; group = ''
NOTHING, ARGUMENT, SIZE, RANGE = 2, 11, 12, 13
def case(name, question, *answer): asked.append((group, name, list(question), list(answer)))
def deg(v): v = F(v) * D; assert v.denominator == 1; return int(v)
def flat(l): return [v for x in l for v in x]
def ring(*c): return [(deg(x), deg(y)) for x, y in c]
def box(w, s, e, n): return ring((w, s), (e, s), (e, n), (w, n))
def rect(*b): return [[box(*b)]]
def put(o): return [len(o), *(x for p in o for x in (len(p), *(y for r in p for y in (len(r), *flat(r)))))]
def at(x, y): return deg(x), deg(y)
def said(t): return [M] if t is M else [len(t), *(map(ord, t) if type(t) is str else t)]
def ask(lines, works, first=2019, last=2021, unknown=2, shared=1, least=1):
    """[works] are (position, stamp, kind), each M or there."""
    return [4, first, last, unknown, shared, least, len(lines), *(x for n, o in lines for x in (n, *put(o))), len(works), *(x for p, s, k in works for x in ([M] if p is M else list(p)) + said(s) + said(k))]
def ans(regions, five, nowhere=0, first=2019, last=2021):
    """[regions] are (number, {(year, kind): count}, total, low). The counts that are not named are 0."""
    out = [0, len(regions)]
    for n, cells, total, low in regions:
        row = [0] * (8 * (last - first + 1))
        for (y, k), c in cells.items(): row[8 * (y - first) + k] = c
        out += [n, *row, total, low]
    return [*out, *five, nowhere]
ONE, TWO, THREE = (1, rect(0, 0, 10, 10)), (2, rect(10, 0, 20, 10)), (3, rect(15, 0, 25, 10)); ROW = [ONE, TWO, THREE]; P = 'Plantation'; T = '2019-07-05'
TEN = [(at(5, 5), T, P), (at(10, 5), '05-Jul-19 12:04:33', 'PLANTATION '), (at(16, 5), '2020/1/1', 'Household Livelihood'), (at(5, 5), M, P), (at(5, 5), 'soon', P), (at(5, 5), '2018-12-31', P), (at(5, 5), '2022-01-01', P),
       (at(5, 5), '2021-1-1', 'Un Identified'), (at(50, 5), '2019-1-1', P), (M, '2019-1-1', M)]
A1, A2, A3 = (1, {(2019, 3): 1}, 1, 0), (2, {(2019, 3): 1, (2020, 6): 1}, 2, 0), (3, {(2020, 6): 1}, 1, 0)

def words():
    """The examples of the rule, by their numbers there. The tenth work has no kind, so with `unknown` 2 it is left out."""
    global group; group = 'of the rule'
    case('4.1', ask(ROW, TEN), *ans([A1, A2, A3], (2, 2, 2, 1, 3), 1)); case('4.2', ask(ROW, TEN, shared=0), *ans([A1, A2, (3, {}, 0, 1)], (2, 2, 2, 1, 3), 1))
    case('4.3, unknown 1', ask(ROW, TEN, unknown=1), *ans([(1, {(2019, 3): 1, (2021, 7): 1}, 2, 0), A2, A3], (2, 2, 0, 2, 4), 1))
    case('4.3, unknown 0', ask(ROW, TEN, unknown=0), *ans([(1, {(2019, 3): 1, (2021, 0): 1}, 2, 0), A2, A3], (2, 2, 0, 2, 4), 1))
    case('4.4', ask(ROW, TEN, least=2), *ans([(*A1[:3], 1), A2, (*A3[:3], 1)], (2, 2, 2, 1, 3), 1))
    case('4.5', ask(ROW, [((10 * D - 1000, 5 * D), T, P)]), *ans([A1, (2, {}, 0, 1), (3, {}, 0, 1)], (0, 0, 0, 0, 1)))
    case('4.6', ask([ONE, ONE], TEN[:1]), *ans([A1], (0, 0, 0, 0, 1))); case('4.7', ask([], TEN[:1]), *ans([], (0, 0, 0, 1, 0)))
    case('4.8', ask(ROW, [], least=100), *ans([(n, {}, 0, 1) for n in (1, 2, 3)], (0, 0, 0, 0, 0)))
    case('7.5', ask(ROW, TEN, 2020, 2019), ARGUMENT); case('7.6', ask(ROW, TEN, 1900, 2000), ARGUMENT); case('7.9', ask([], [(M, 'x' * 1001, M)]), SIZE)
    high = (1, rect(0, 0, 1, '60.001')); case('as 7.1', ask([high], [], least=-1), ARGUMENT); case('as 7.2', ask([high], []), RANGE); case('as 7.4', ask([(0, [])], []), RANGE)

def places():
    """Step 1. A work of 2019 and kind 3 at one position: which regions it is in."""
    global group; group = 'regions'
    def one(name, lines, p, inside, shared=1):
        """[inside] says of each region, by growing number, whether the work counts for it."""
        case(name, ask(lines, [(p, T, P)], shared=shared), *ans([(n, {(2019, 3): 1} if v else {}, v, 1 - v) for n, v in inside], (0, 0, 0, 0, 1) if any(v for _, v in inside) else (0, 0, 0, 1, 0)))
    for name, x, y, v in (('west side', 0, 5, 1), ('south side', 5, 0, 1), ('east side', 10, 5, 0), ('north side', 5, 10, 0), ('south-west corner', 0, 0, 1), ('south-east corner', 10, 0, 0), ('north-west corner', 0, 10, 0), ('north-east corner', 10, 10, 0)): one(name, [ONE], at(x, y), [(1, v)])
    for dx, dy, v in ((-1, 0, 0), (0, -1, 0), (1, 1, 1)): one(f'a unit from the south-west corner {dx} {dy}', [ONE], (dx, dy), [(1, v)])
    for dx, dy, v in ((-1, -1, 1), (0, -1, 0), (-1, 0, 0)): one(f'a unit from the north-east corner {dx} {dy}', [ONE], (10 * D + dx, 10 * D + dy), [(1, v)])
    one('where two regions meet', [ONE, TWO], at(10, 5), [(1, 0), (2, 1)]); one('where four regions meet', [ONE, TWO, (4, rect(0, 10, 10, 20)), (5, rect(10, 10, 20, 20))], at(10, 10), [(1, 0), (2, 0), (4, 0), (5, 1)])
    hole = [[box(0, 0, 10, 10), box(4, 4, 6, 6)]]
    one('in a hole', [(1, hole)], at(5, 5), [(1, 0)]); one('beside the hole', [(1, hole)], at(3, 5), [(1, 1)]); one('on the west side of the hole', [(1, hole)], at(4, 5), [(1, 0)]); one('on the east side of the hole', [(1, hole)], at(6, 5), [(1, 1)])
    one('a part in the hole', [(1, hole + rect(4, 4, 6, 6))], at(5, 5), [(1, 1)]); one('two parts on each other', [(1, rect(0, 0, 10, 10) * 2)], at(5, 5), [(1, 1)]); one('in the second part', [(1, rect(0, 0, 1, 1) + rect(4, 4, 6, 6))], at(5, 5), [(1, 1)])
    twice = box(0, 0, 10, 10); one('a ring that goes round twice', [(1, [[twice + twice]])], at(5, 5), [(1, 0)]); one('no part', [(1, [])], at(5, 5), [(1, 0)]); one('a part without a ring', [(1, [[]])], at(5, 5), [(1, 0)])
    one('two corners', [(1, [[ring((0, 0), (10, 10))]])], at(5, 5), [(1, 0)]); one('the last side of a triangle', [(1, [[ring((0, 0), (9, 0), (9, 9))]])], at(5, 3), [(1, 1)]); one('beyond the last side', [(1, [[ring((0, 0), (9, 0), (9, 9))]])], at(3, 5), [(1, 0)])
    # A slanted side from south-west to north-east: the region to the east of it has the position, and the one to the west, which is also the one to the north, has not.
    one('on a slanted side, the region to the east', [(1, [[ring((0, 0), (10, 0), (10, 10))]]), (2, [[ring((0, 0), (10, 10), (0, 10))]])], at(5, 5), [(1, 1), (2, 0)])
    one('on a slanted side of the other kind', [(1, [[ring((0, 0), (10, 0), (0, 10))]]), (2, [[ring((10, 0), (10, 10), (0, 10))]])], at(5, 5), [(1, 0), (2, 1)])
    comb = [(1, [[ring((0, 0), (10, 0), (10, 10), (8, 10), (8, 2), (6, 2), (6, 10), (0, 10))]])]; one('three sides to the east', comb, at(3, 5), [(1, 1)]); one('between the teeth', comb, at(7, 5), [(1, 0)])
    # A region in two lines, before and behind other ones, and the order of the numbers.
    apart = [(7, rect(0, 0, 1, 1)), (3, rect(20, 0, 21, 1)), (7, rect(4, 4, 6, 6))]
    one('in the second line of a region', apart, at(5, 5), [(3, 0), (7, 1)]); one('in the first line of a region', apart, at('0.5', '0.5'), [(3, 0), (7, 1)]); one('in no line', apart, at(3, 3), [(3, 0), (7, 0)])
    one('lines of one region on each other', [ONE, TWO, (1, rect(4, 4, 6, 6))], at(5, 5), [(1, 1), (2, 0)])
    over = [(9, rect(0, 0, 10, 10)), (4, rect(0, 0, 8, 8)), (6, rect(0, 0, 9, 9))]
    one('three regions', over, at(5, 5), [(4, 1), (6, 1), (9, 1)]); one('the lowest of three', over, at(5, 5), [(4, 1), (6, 0), (9, 0)], 0); one('the lowest that holds it', over, at('8.5', 5), [(4, 0), (6, 1), (9, 0)], 0); one('the only one', over, at('9.5', 5), [(4, 0), (6, 0), (9, 1)], 0)
    one('the lowest is in the last line', [(9, rect(0, 0, 10, 10)), (2, []), (2, rect(4, 4, 6, 6))], at(5, 5), [(2, 1), (9, 0)], 0); one('no region, one asked', over, at(11, 5), [(4, 0), (6, 0), (9, 0)], 0)
    one('no place', [ONE, TWO], (0, -5 * D), [(1, 0), (2, 0)])
    for n in (1, 10 ** 9): one(f'the number {n}', [(n, rect(0, 0, 10, 10)), (5, [])], at(5, 5), sorted([(n, 1), (5, 0)]))

def stamps():
    """The year of a stamp, by the column in which a work of kind 3 stands. The years are 1950 to 2049 or as said."""
    global group; group = 'stamps'
    def one(stamp, year, first=1950, last=2049):
        """[year] is 0 for undated and 1 for other years."""
        case(repr(stamp), ask([ONE], [(at(5, 5), stamp, P)], first, last), *(ans([(1, {}, 0, 1)], (1 - year, year, 0, 0, 0), 0, first, last) if year < 2 else ans([(1, {(year, 3): 1}, 1, 0)], (0, 0, 0, 0, 1), 0, first, last)))
    for s in ('2019-07-05 12:04:33.44', '05-Jul-19 12:04:33', '5-7-2019', '2019/7/5', ' 2019-07-05T10:48:10.5 ', '19-07-05'): one(s, 2019 if s != '19-07-05' else 2005)
    for s in (M, '', '   ', '\t', '29-02-2019', '05-Jul-2019T10:00', '2019-07-055', '19/07/05', '05-July-19', '2019', '05-13-2019', '29-02-1900', '2019-7', '2019-07-05\t', '\t2019-07-05', '2019-07-05t', '2019-07/05', '2019/07-05', '019-07-05', '12019-07-05', '2019-07-05x', '2019-07-', '-2019-07-05',
              '2019--05', '2019-07-5-', '05-07-2019/', '05-07-201', '05-07-20199', '05-07-2', '05/07/2019', '005-07-2019', '05-Ju-19', '05-Jxl-19', '05-Jul-', '05 Jul 19', 'Jul-05-2019', '0-7-2019', '5-0-2019', '32-1-2019', '1-13-2019', '2019-0-1', '2019-1-0', '2019-13-1', '2019-1-32', '2019.07.05', '\u0662\u0660\u0661\u0669-07-05'): one(s, 0)
    one('29-02-2020', 2020); one('29-02-2000', 2000); one('2019-07-05 x', 2019); one('2019-07-05Tx', 2019); one('05-07-2019 x', 2019); one('05-JUL-2019', 2019); one('5-jUl-19', 2019)
    for m, (name, days) in enumerate(zip('Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split(), (31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)), 1):
        one(f'{days}-{name}-2019', 2019); one(f'{days + 1}-{name}-2019', 0); one(f'{days}-{m}-2018', 2018); one(f'2019/{m:02}/{days + 1}', 0); one(f'2019/{m:02}/{days}', 2019)
    # Two digits, and the ends of the calendar and of the arguments.
    one('01-01-00', 2000); one('01-01-49', 2049); one('01-01-50', 1); one('01-01-99', 2099, 2090, 2099); one('01-01-69', 1, 1969, 2068)
    for y, want in ((1899, 0), (1900, 1900), (1901, 1901)): one(f'{y}-12-31', want, 1900, 1999)
    for y, want in ((2199, 2199), (2200, 2200), (2201, 0)): one(f'{y}-01-01', want, 2101, 2200)
    for y, want in ((2018, 1), (2019, 2019), (2021, 2021), (2022, 1)): one(f'{y}-6-1', want, 2019, 2021)
    one('2100-02-29', 0, 2050, 2149); one('2200-02-29', 0, 2101, 2200); one('2000-06-01', 2000, 2000, 2000); one('2001-06-01', 1, 2000, 2000)
    one(' ' * 989 + ' ' + T, 2019); one(T + ' ' * 990, 2019)

def kinds():
    """The kind of a work, by the column in which it stands. With `unknown` 0 the column of kind 0 is there."""
    global group; group = 'kinds'
    def one(text, k, unknown=0): case(f'{text!r}, {unknown}', ask([ONE], [(at(5, 5), T, text)], unknown=unknown), *(ans([(1, {}, 0, 1)], (0, 0, 1, 0, 0)) if k is M else ans([(1, {(2019, k): 1}, 1, 0)], (0, 0, 0, 0, 1))))
    names = ('SWC - Landscape level impact', 'Agri Impact - HH, Community', 'Plantation', 'Irrigation - Site level impact', 'Irrigation Site level - Non RWH', 'Household Livelihood', 'Others - HH, Community')
    for k, n in enumerate(names, 1):
        for u in (0, 1, 2): one(n, k, u)
        one(n.upper(), k); one('_\t ' + n.replace(' ', '--') + '\r\n', k); one(n[:-1], 0); one(n + 'x', 0); one(n[1:], 0); one('x ' + n, 0)
    one('Agri Impact - HH,  Community', 2); one('Agri Impact - HH,Community', 0); one('Irrigation\nSite\rlevel\timpact', 4)
    for t in (M, '', 'Un Identified', 'Plantation\u00a0', 'Pl\u00e1ntation', 'Household\u2013Livelihood', 'Plan tation', 'House hold Livelihood', 'HouseholdLivelihood', '3', '\u041flantation', 'Plantation\x0b', 'swc'): one(t, 0, 0); one(t, 7, 1); one(t, M, 2)
    for c in (64, 91, 96, 123): one('plantation' + chr(c), 0)
    for c in (0, 55_295, 57_344, 1_114_111): one([c], 0); one([*map(ord, P), c], 0)

def steps():
    """The order of the questions, the sums and the limit."""
    global group; group = 'steps'; in_, out = at(5, 5), at(50, 5); old = '2018-1-1'; U = 'Un Identified'
    def fate(name, works, five, nowhere=0, cells=None, **more):
        t = sum((cells or {}).values()); case(name, ask([ONE], works, **more), *ans([(1, cells or {}, t, int(t < more.get('least', 1)))], five, nowhere))
    # Two reasons in one work, each beside each that comes behind it.
    fate('undated, of no kind', [(in_, M, U)], (1, 0, 0, 0, 0)); fate('undated, outside', [(out, 'soon', P)], (1, 0, 0, 0, 0)); fate('undated, without a position', [(M, '', M)], (1, 0, 0, 0, 0), 1)
    fate('another year, of no kind', [(in_, old, U)], (0, 1, 0, 0, 0)); fate('another year, outside', [(out, old, P)], (0, 1, 0, 0, 0)); fate('another year, without a position', [(M, '2022-1-1', P)], (0, 1, 0, 0, 0), 1)
    fate('of no kind, outside', [(out, T, U)], (0, 0, 1, 0, 0)); fate('of no kind, without a position', [(M, T, U)], (0, 0, 1, 0, 0), 1); fate('without a position', [(M, T, P)], (0, 0, 0, 1, 0), 1)
    for u in (0, 1): fate(f'of no kind, outside, unknown {u}', [(out, T, U)], (0, 0, 0, 1, 0), unknown=u)
    # One column has works of kind 7 and works without one.
    fate('kind 7 and none, unknown 1', [(in_, T, 'Others - HH, Community'), (in_, T, U), (in_, T, M)], (0, 0, 0, 0, 3), 0, {(2019, 7): 3}, unknown=1); fate('kind 7 and none, unknown 0', [(in_, T, 'Others - HH, Community'), (in_, T, U), (in_, T, M)], (0, 0, 0, 0, 3), 0, {(2019, 7): 1, (2019, 0): 2}, unknown=0)
    fate('kind 7 and none, unknown 2', [(in_, T, 'Others - HH, Community'), (in_, T, U), (in_, T, M)], (0, 0, 2, 0, 1), 0, {(2019, 7): 1})
    # The sums. Seven works in five cells.
    seven = [(in_, f'{y}-1-1', k) for y, k in ((2019, P), (2019, P), (2019, 'Household Livelihood'), (2020, P), (2021, P), (2021, P), (2021, 'SWC landscape level impact'))]; cells = {(2019, 3): 2, (2019, 6): 1, (2020, 3): 1, (2021, 3): 2, (2021, 1): 1}
    for least in (0, 6, 7, 8, 10 ** 6): fate(f'seven works, least {least}', seven, (0, 0, 0, 0, 7), 0, cells, least=least)
    for least in (0, 1): case(f'no work, least {least}', ask([ONE], [], least=least), *ans([(1, {}, 0, least)], (0, 0, 0, 0, 0)))
    case('two regions of three works', ask([(2, rect(5, 0, 15, 10)), ONE], [(at(2, 5), T, P), (at(7, 5), T, P), (at(12, 5), T, P)], least=3), *ans([(1, {(2019, 3): 2}, 2, 1), (2, {(2019, 3): 2}, 2, 1)], (0, 0, 0, 0, 3)))
    case('the same, one region for each', ask([(2, rect(5, 0, 15, 10)), ONE], [(at(2, 5), T, P), (at(7, 5), T, P), (at(12, 5), T, P)], shared=0, least=2), *ans([(1, {(2019, 3): 2}, 2, 0), (2, {(2019, 3): 1}, 1, 1)], (0, 0, 0, 0, 3)))
    case('one work twice', ask([ONE], TEN[:1] * 2), *ans([(1, {(2019, 3): 2}, 2, 0)], (0, 0, 0, 0, 2))); case('nothing', ask([], []), *ans([], (0, 0, 0, 0, 0)))
    case('one year', ask([ONE], [(in_, y, P) for y in ('2018-12-31', '2019-1-1', '2019-12-31', '2020-1-1')], 2019, 2019), *ans([(1, {(2019, 3): 2}, 2, 0)], (0, 2, 0, 0, 2), 0, 2019, 2019))
    case('a hundred years', ask([ONE], [(in_, y, P) for y in ('1999-1-1', '2000-1-1', '2099-1-1', '2100-1-1')], 2000, 2099), *ans([(1, {(2000, 3): 1, (2099, 3): 1}, 2, 0)], (0, 2, 0, 0, 2), 0, 2000, 2099))

def refusals():
    """The ends of each range, two faults in one question, and lines that are no question."""
    global group; group = 'faults'; good = [(at(5, 5), T, P)]; beyond = (0, 60 * D + 1); far = [(1, [[[beyond]]])]; none = (0, 0, 0, 0, 0)
    for f, l, why in ((1899, 1950, ARGUMENT), (2150, 2201, ARGUMENT), (1900, 1999, 0), (1900, 2000, ARGUMENT), (2101, 2200, 0), (2100, 2200, ARGUMENT), (2200, 2200, 0), (1900, 1900, 0), (2201, 2201, ARGUMENT), (1899, 1899, ARGUMENT), (2020, 2019, ARGUMENT)): case(f'years {f} {l}', ask([], [], f, l), *([why] if why else ans([], none)))
    for u, why in ((-1, ARGUMENT), (0, 0), (2, 0), (3, ARGUMENT)): case(f'unknown {u}', ask([], [], unknown=u), *([why] if why else ans([], none)))
    for u, why in ((-1, ARGUMENT), (0, 0), (1, 0), (2, ARGUMENT)): case(f'shared {u}', ask([], [], shared=u), *([why] if why else ans([], none)))
    for u, why in ((-1, ARGUMENT), (0, 0), (10 ** 6, 0), (10 ** 6 + 1, ARGUMENT)): case(f'least {u}', ask([], [], least=u), *([why] if why else ans([], none)))
    for n, why in ((0, RANGE), (-1, RANGE), (10 ** 9 + 1, RANGE), (2 ** 64 + 1, RANGE)): case(f'number {n}', ask([ONE, (n, [])], good), why)
    for c, blank in (('x', 0), (' ', 0), ('\u0d05', 0)):
        case(f'1,000 signs {c!r}', ask([], [(M, c * 1000, c * 1000)]), *ans([], (1, 0, 0, 0, 0), 1)); case(f'1,001 signs {c!r}, the stamp', ask([], [*good, (M, c * 1001, M), *good]), SIZE); case(f'1,001 signs {c!r}, the kind', ask([], [*good, (M, M, c * 1001)]), SIZE)
    case('a kind of 1,000 signs', ask([ONE], [(at(5, 5), T, P + ' ' * 990)]), *ans([A1], (0, 0, 0, 0, 1))); case('a kind of 1,001 signs', ask([ONE], [(at(5, 5), T, P + ' ' * 991)]), SIZE); case('a stamp of 1,001 signs', ask([ONE], [(at(5, 5), T + ' ' * 991, P)]), SIZE)
    for x, y in ((-180, 0), (180, 0), (0, -60), (0, 60)):
        p = (deg(x), deg(y)); q = (p[0] + (x > 0) - (x < 0), p[1] + (y > 0) - (y < 0))
        case(f'a work at the end, {x} {y}', ask([], [(p, T, P)]), *ans([], (0, 0, 0, 1, 0))); case(f'a work beyond, {x} {y}', ask([], [*good, (q, T, P)]), RANGE); case(f'an undated work beyond, {x} {y}', ask([], [(q, M, M)]), RANGE)
        case(f'a corner at the end, {x} {y}', ask([(1, [[[p]]])], []), *ans([(1, {}, 0, 1)], none)); case(f'a corner beyond, {x} {y}', ask([ONE, (2, [[[(0, 0)], [(0, 0), q]]])], []), RANGE)
    A = [dict(first=1899), dict(last=2201), dict(first=2020, last=2019), dict(first=1900), dict(unknown=3), dict(shared=2), dict(least=-1)]; S = [dict(works=[(M, M, 'x' * 1001)]), dict(works=[(M, 'x' * 1001, M)])]; R = [dict(lines=far), dict(lines=[(0, [])]), dict(works=[(beyond, T, P)])]
    for i, (l, why) in enumerate(((A, ARGUMENT), (S, SIZE), (R, RANGE))):
        for r in (A, S, R)[i:]:
            for u in l:
                for z in r:
                    if not (u is not z and why == SIZE and 'works' in z): q = dict(lines=[ONE], works=good) | z | u; case(f'{list(u.items())!s:.40} and {list(z.items())!s:.40}', ask(**q), why)
    case('a long stamp and a far position', ask([], [(M, 'x' * 1001, M), (beyond, T, P)]), SIZE); case('a far position and a long stamp', ask([], [(beyond, 'x' * 1001, M)]), SIZE)
    q = ask([ONE], [(at(5, 5), 'ab', 'c')])
    for name, x in (('no word', []), ('the mark alone', [M]), ('4 alone', [4]), ('section 2', [2, *q[1:]]), ('section 5', [5, *q[1:]]), ('section 0', [0, *q[1:]]), ('section -4', [-4, *q[1:]]), ('one more', q + [0]), ('one more M', q + [M])): case(name, x, NOTHING)
    for i in range(1, len(q)): case(f'{i} words', q[:i], NOTHING)
    for i in range(len(q)): case(f'M at {i}', q[:i] + [M] + q[i + 1:], NOTHING)   # where M is allowed, the words behind do not fit
    for name, i in (('regions', 6), ('parts', 8), ('rings', 9), ('corners', 10), ('works', 19), ('signs of the stamp', 22), ('signs of the kind', 25)):
        for d in (-1, 1): case(f'the count of {name} {d:+}', q[:i] + [q[i] + d] + q[i + 1:], NOTHING)
        case(f'the count of {name} below 0', q[:i] + [-1] + q[i + 1:], NOTHING); case(f'the count of {name} very large', q[:i] + [2 ** 64 + q[i]] + q[i + 1:], NOTHING)
    for i in (23, 24, 26):
        for c in (-1, 55_296, 57_343, 1_114_112, 2 ** 64 + 65): case(f'{c} in a text at {i}', q[:i] + [c] + q[i + 1:], NOTHING)
    case('a fault and no question', ask([], [], least=-1) + [0], NOTHING); case('a fault and no text', ask([], [(M, [-1], M)], least=-1), NOTHING); case('a work without a kind', ask([], [(M, M, M)])[:-1], NOTHING)

def by_chance(count, seed):
    """Questions with numbers from small ranges, so that sides and equal numbers are frequent, and a few with a fault."""
    global group; group = 'by chance'; r = random.Random(seed); pick = r.choice; names = [*('SWC - Landscape level impact', 'Agri Impact - HH, Community', 'Plantation', 'Irrigation - Site level impact', 'Irrigation Site level - Non RWH', 'Household Livelihood', 'Others - HH, Community'), 'Un Identified', '', M]
    corner = lambda: (r.randint(-3, 6) * D, r.randint(-3, 6) * D); place = lambda: pick((M, *[corner()] * 6, (corner()[0] + D // 2, corner()[1] + D // 2)))
    def shape():
        def a_ring():
            if r.random() < .5: (a, b), (c, d) = corner(), corner(); l = [(a, b), (c, b), (c, d), (a, d)]; return l[::pick((1, -1))]
            return [corner() for _ in range(pick((0, 1, 2, 3, 4, 5)))]
        return [[a_ring() for _ in range(pick((0, 1, 1, 1, 2, 3)))] for _ in range(pick((0, 1, 1, 1, 2)))]
    def stamp():
        y, m, d = pick((2019, 2020, 2021, r.randint(2016, 2024), r.randint(1895, 2205))), r.randint(1, 12) if r.random() < .9 else r.randint(0, 99), r.randint(1, 28) if r.random() < .8 else r.randint(0, 99); word = 'jan feb mar apr may jun jul aug sep oct nov dec'.split()[m % 12]
        s = pick((f'{y}-{m}-{d}', f'{y}/{m:02}/{d:02}', f'{d}-{m}-{y}', f'{d:02}-{m}-{y % 100:02}', f'{d}-{pick((word, word.title(), word.upper()))}-{y}', f'{d}-{word}-{y % 100:02}')) + pick(('', '', ' 12:04:33', 'T10:48', ' ', 'x'))
        if r.random() < .2: i = r.randrange(len(s) + 1); s = s[:i] + pick('0-/ T9a') + s[i + pick((0, 1)):]
        return pick((M, '', *[s] * 12))
    def kind():
        t = pick(names)
        if t and r.random() < .5: t = ''.join(pick((c, c, c.upper(), c.lower())) + pick(('', '', '', ' ' if c in ' -' else '')) for c in t)
        if t and r.random() < .1: i = r.randrange(len(t)); t = t[:i] + pick('-_ x') + t[i + 1:]
        return t
    for i in range(count):
        first = pick((2019, r.randint(2010, 2022))); q = ask([(r.randint(1, 4), shape()) for _ in range(r.randint(0, 6))], [(place(), stamp(), kind()) for _ in range(r.randint(0, 9))], first, first + r.randint(0, 5), r.randint(0, 2), r.randint(0, 1), r.randint(0, 4)); case(str(i), q, *model.shape_chains(q))
        if i % 5 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, 65, 10 ** 18)); case(f'{i} with a change', q, *model.shape_chains(q))

def text(l): return ' '.join('M' if x is None else str(x) for x in l)
def answers(folder, questions, work):
    file, out = work / 'in', work / 'out'; file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([str(pathlib.Path(folder) / 'shape_chains_2'), file, out], check=True, stdout=subprocess.DEVNULL); return out.read_text().split('\n')[:-1]
def by_hand(): asked.clear(); words(); places(); stamps(); kinds(); steps(); refusals(); return asked
def all_cases(count=3000, seed=1): by_hand(); by_chance(count, seed); return asked
def main(folder, count=3000, seed=1):
    l = all_cases(count, seed); wrong = 0; tally = {}
    with tempfile.TemporaryDirectory() as t: got = answers(folder, [q for _, _, q, _ in l], pathlib.Path(t))
    if len(got) != len(l): print(len(got), 'answers to', len(l)); wrong += 1
    for (g, name, q, want), a in zip(l, got):
        tally[g] = tally.get(g, 0) + 1; ours = model.shape_chains(q)
        if text(want) != a or text(want) != text(ours):
            wrong += 1
            if wrong < 25: print(g, name, '\n  ', text(q)[:300], '\n   wanted', text(want)[:400], '\n   got   ', a[:400], '\n   model ', text(ours)[:400])
    print('; '.join(f'{g} {n}' for g, n in tally.items())); print(f'{len(l)} questions, {wrong} wrong'); return wrong
if __name__ == '__main__': sys.exit(bool(main(sys.argv[1], *map(int, sys.argv[2:]))))
