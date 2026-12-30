"""The examples of the rule and others at the ends of each range, with answers worked out by hand from the words, and questions made by chance with the answers of model.py.
examples.py FOLDER [COUNT SEED] runs them all with the program shape_chains_2 in FOLDER. Each stands as [case(name, question, answer)]; M is missing. No answer of [words],
[places], [stamps], [kinds], [steps], [refusals], [rule_5], [scales], [pixels], [faults_5], [many_of_each] and those of section 6 is taken from model.py: each step of the rule has one there in which it shows when the step is left out."""
import math, pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
M = None; D = 10 ** 15; asked = []; group = ''
NOTHING, ARGUMENT, SIZE, RANGE, CENTRE = 2, 11, 12, 13, 14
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
    # More of a thing than two or three: nothing in the rule stops at a number.
    one('four regions', [*over, (12, rect(0, 0, 10, 10))], at(5, 5), [(4, 1), (6, 1), (9, 1), (12, 1)]); one('in the second of two holes', [(1, [[box(0, 0, 10, 10), box(1, 1, 2, 2), box(4, 4, 6, 6)]])], at(5, 5), [(1, 0)])
    one('in the third line of a region', [(7, rect(0, 0, 1, 1)), (7, rect(2, 2, 3, 3)), (7, rect(4, 4, 6, 6))], at(5, 5), [(7, 1)]); one('a ring of 43 corners', [(1, [[ring(*((F(i, 4), 0) for i in range(41)), (10, 10), (0, 10))]])], at(5, 5), [(1, 1)])
    one('the number 1000000000, one asked', [(10 ** 9, rect(0, 0, 10, 10))], at(5, 5), [(10 ** 9, 1)], 0)
    # The ends of the positions: the west and the south side are in, the east side is out.
    one('180 degrees west', [(1, rect(-180, 0, -170, 10))], at(-180, 5), [(1, 1)]); one('60 degrees south', [(1, rect(0, -60, 10, -50))], at(5, -60), [(1, 1)]); one('180 degrees east', [(1, rect(170, 0, 180, 10))], at(180, 5), [(1, 0)])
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
    one('29-02-2020', 2020); one('29-02-20', 2020); one('29-Feb-20', 2020); one('29-02-19', 0); one('2019/7/5 12:04:33', 2019); one('2019/07/05T12:04', 2019); one('29-02-2000', 2000); one('2019-07-05 x', 2019); one('2019-07-05Tx', 2019); one('05-07-2019 x', 2019); one('05-JUL-2019', 2019); one('5-jUl-19', 2019)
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
    case('a hundred years, below least', ask([ONE], [(in_, y, P) for y in ('2000-1-1', '2099-1-1')], 2000, 2099, least=3), *ans([(1, {(2000, 3): 1, (2099, 3): 1}, 2, 1)], (0, 0, 0, 0, 2), 0, 2000, 2099))
    fate('of no kind, unknown 1, one region', [(in_, T, U)], (0, 0, 0, 0, 1), 0, {(2019, 7): 1}, unknown=1, shared=0); fate('twelve equal works', TEN[:1] * 12, (0, 0, 0, 0, 12), 0, {(2019, 3): 12})
    fate('of no kind, without a position, unknown 1', [(M, T, U)], (0, 0, 0, 1, 0), 1, unknown=1)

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
    for name, x in (('no word', []), ('the mark alone', [M]), ('4 alone', [4]), ('section 2', [2, *q[1:]]), ('section 5', [5, *q[1:]]), ('section 6', [6, *q[1:]]), ('section 0', [0, *q[1:]]), ('section -4', [-4, *q[1:]]), ('one more', q + [0]), ('one more M', q + [M])): case(name, x, NOTHING)
    for i in range(1, len(q)): case(f'{i} words', q[:i], NOTHING)
    for i in range(len(q)): case(f'M at {i}', q[:i] + [M] + q[i + 1:], NOTHING)   # where M is allowed, the words behind do not fit
    for name, i in (('regions', 6), ('parts', 8), ('rings', 9), ('corners', 10), ('works', 19), ('signs of the stamp', 22), ('signs of the kind', 25)):
        for d in (-1, 1): case(f'the count of {name} {d:+}', q[:i] + [q[i] + d] + q[i + 1:], NOTHING)
        case(f'the count of {name} below 0', q[:i] + [-1] + q[i + 1:], NOTHING); case(f'the count of {name} very large', q[:i] + [2 ** 64 + q[i]] + q[i + 1:], NOTHING)
    for i in (23, 24, 26):
        for c in (-1, 55_296, 57_343, 1_114_112, 2 ** 64 + 65): case(f'{c} in a text at {i}', q[:i] + [c] + q[i + 1:], NOTHING)
    case('a fault and no question', ask([], [], least=-1) + [0], NOTHING); case('a fault and no text', ask([], [(M, [-1], M)], least=-1), NOTHING); case('a work without a kind', ask([], [(M, M, M)])[:-1], NOTHING)

# {1 Section 5}  Positions are in degrees, as texts. KX and KY are the millimetres in a degree at the latitude 13.5, from the table of zones section 2, as are those of the other latitudes below.
KX, KY = 108263475, 110634813
def nano(v): v = F(v) * 10 ** 9; assert v.denominator == 1, v; return int(v)
def grid(x0, y0, dx, dy, rows): return [deg(x0), deg(y0), deg(dx), deg(dy), len(rows), *(v for r in rows for v in (len(r), *r))]
NONE = grid(0, 0, 1, 1, [])
def dot(x, y, v=7, size='0.0002'):
    """A map of one pixel, with its centre at this position."""
    h = F(size) / 2; return grid(F(x) - h, F(y) + h, size, size, [[v]])
def pond(o, order=NONE, catchment=NONE, grow=15_000, small=9_000_000, touched=0): return [5, grow, small, touched, *put(o), *order, *catchment]
def cm2(square, kx=KX, ky=KY): return (F(square) * kx * ky / 100 + F(1, 2)).__floor__()
def told(order, catchment, area, margin, east, north, kx=KX, ky=KY): return [0, *order, *catchment, area, margin, nano(east), nano(north), kx, ky]
def around(x, y, w, h): x, y, w, h = map(F, (x, y, w, h)); return rect(x - w / 2, y - h / 2, x + w / 2, y + h / 2)
NO, U = (M, 0, 0), F(1, 10 ** 15)

def rule_5():
    """The examples of section 5 of the rule, by their numbers there."""
    global group; group = 'of the rule'; o = rect('78', '13.49965', '78.0001', '13.50035'); g = ('78', '13.50045', '0.0003', '0.0003'); orders, catchments = grid(*g, [[1, 2], [3, 4], [5, 6]]), grid(*g, [[9, 9], [7, 9], [M, 9]])
    here = '78.00005', '13.5'; five, nine = (5, 3, 3), (9, 3, 2); area = 8_384_397
    case('5.1', pond(o, orders, catchments), *told(five, nine, area, 15_000, *here)); case('5.2, 5,413', pond(o, orders, catchments, 5_413), *told(NO, NO, area, 5_413, *here)); case('5.2, 5,414', pond(o, orders, catchments, 5_414), *told(five, nine, area, 5_414, *here))
    case('5.3, not below', pond(o, orders, catchments, small=8_384_396), *told(NO, NO, area, 0, *here)); case('5.3, below', pond(o, orders, catchments, small=8_384_397), *told(five, nine, area, 15_000, *here)); case('5.4', pond(o, orders, catchments, touched=1), *told(five, nine, area, 15_000, *here))
    for more, v, w, g_ in ((0, five, nine, 15_000), (1, NO, NO, 0)): case(f'5.5, {more} wider', pond(rect(78, '13.4996', 78 + (93_924_470_093 + more) * U, '13.5004'), orders, catchments), *told(v, w, 9_000_000, g_, '78.000046962', '13.5'))
    big = rect(77, '12.5', 79, '14.5'); limit = 479_108_372_454_207
    for more, g_ in ((0, 0), (1, 15_000)): case(f'5.6, {more} more', pond(big, small=limit + more), *told(NO, NO, limit, g_, 78, '13.5'))
    case('5.7', pond(o, grid(*g, [[M, 1]] * 3), grid(*g, [])), *told((M, 3, 0), NO, area, 15_000, *here))
    case('5.8, a line', pond([[ring((78, '13.5'), (79, '13.5'))]], orders, catchments), CENTRE); case('5.8, too wide', pond(rect(77, '12.5', '79.000001', '14.5'), orders, catchments), CENTRE); case('5.8, figure of eight', pond([[ring((78, '13.5'), ('78.02', '13.51'), ('78.02', '13.5'), (78, '13.51'))]], orders, catchments), CENTRE)
    case('7.7', pond(o, grid(*g, [[1], [1, 2]]), catchments), SIZE); case('7.8', pond([], grid(78, 13, 0, 1, [])), RANGE)

def scales():
    """Step 1: the centre, its rounding, the latitude at which the scales are taken, and the outlines that have none."""
    global group; group = 'centres'
    def one(name, o, area, east, north, kx=KX, ky=KY, small=0): case(name, pond(o, small=small), *told(NO, NO, area, 0, east, north, kx, ky))
    def none(name, o): case(name, pond(o), CENTRE)
    for y, kx, ky in ((0, 111319491, 110574276), ('13.5', KX, KY), ('-13.5', KX, KY), ('28.6', 97811668, 110829194), ('-28.6', 97811668, 110829194)): one(f'the latitude {y}', around(10, y, '0.0002', '0.0004'), cm2('0.00000008', kx, ky), 10, y, kx, ky)
    one('the latitude 60', rect(10, 60 - F(2, 10 ** 10), '10.0001', 60), cm2(F(2, 10 ** 14), 55800002, 111412287), '10.00005', 60, 55800002, 111412287)
    for name, w, e, x in (('half a step', 0, 10 ** 6, '0.000000001'), ('less than half', 0, 10 ** 6 - 1, 0), ('half a step to the west', -10 ** 6, 0, 0), ('more than half to the west', -10 ** 6 - 1, 0, '-0.000000001')): one(f'east {name}', rect(w * U, '13.4999', e * U, '13.5001'), cm2((e - w) * U * F('0.0002')), x, '13.5')
    one('north half a step', rect(78, '13.5', '78.0002', '13.500000001'), cm2(F(2, 10 ** 13)), '78.0001', '13.500000001'); one('north less than half', rect(78, '13.5', '78.0002', F('13.500000001') - U), cm2(F(2, 10 ** 13) - U * F('0.0002')), '78.0001', '13.5')
    # A square of 4 and an oblong of 12, in 10^-8 square degrees, 0.0008 degree apart: the common centre is three quarters of the way.
    one('two parts', around(78, '13.5', '0.0002', '0.0002') + around('78.0008', '13.5', '0.0002', '0.0006'), cm2('0.00000016'), '78.0006', '13.5')
    one('two parts on each other', rect(78, '13.4999', '78.0002', '13.5001') + rect('78.0001', '13.4999', '78.0005', '13.5001'), cm2('0.0000001'), '78.000233333', '13.5')   # (4 * 1 + 8 * 3) / 12; the land in both counts once for the area
    outer, inner, out = box(78, '13.4999', '78.0004', '13.5001'), box('78.0002', '13.49995', '78.0003', '13.50005'), box('78.0003', '13.49995', '78.0005', '13.50005')
    for n, a in (('', outer), (', outer ring the other way round', outer[::-1])):
        for m, b in (('', inner), (', hole the other way round', inner[::-1])): one(f'a hole{n}{m}', [[a, b]], cm2('0.00000007'), '78.000192857', '13.5')   # (8 * 2 - 1 * 2.5) / 7
        one(f'a hole that is half outside{n}', [[a, out]], cm2('0.00000008'), '78.000133333', '13.5')   # (8 * 2 - 2 * 4) / 6 for the centre, and 8 + 2 - 2 * 1 for the points
    o = around(78, '13.5', '0.0002', '0.0002'); eight = ring(('78.001', '13.4999'), ('78.0012', '13.5001'), ('78.0012', '13.4999'), ('78.001', '13.5001'))
    one('a figure of eight beside it', o + [[eight]], cm2('0.00000006'), 78, '13.5'); one('a figure of eight as a hole', [[o[0][0], eight]], cm2('0.00000006'), 78, '13.5')
    one('uneven halves', [[ring((78, '13.4998'), (78, '13.5002'), ('78.0003', '13.4999'), ('78.0003', '13.5001'))]], cm2('0.00000005'), 78, '13.5')   # halves of 4 and 1 with centres at 2/3 and 8/3 to the east
    one('a corner twice, and the first one again', [[ring((78, '13.4999'), ('78.0002', '13.4999'), ('78.0002', '13.4999'), ('78.0002', '13.5001'), (78, '13.5001'), (78, '13.4999'))]], cm2('0.00000004'), '78.0001', '13.5')
    one('a part without a ring, and one without a corner', [[], [[]], *o], cm2('0.00000004'), 78, '13.5'); one('a triangle of three corners', [[ring((0, 0), (1 * U, 0), (0, 1 * U))]], 0, 0, 0, 111319491, 110574276)
    # The sum of 175 and a multiple of 200 is what kx ky is, so that the area of 2 square degrees ends in a half. It goes up.
    one('an area that ends in a half', rect(77, 13, 79, 14), 239_554_186_227_104, 78, '13.5')
    for name, l in (('no part', []), ('a part without a ring', [[]]), ('a ring without a corner', [[[]]]), ('one corner', [[ring((78, 13))]]), ('three corners in a line', [[ring((78, 13), ('78.1', '13.1'), ('78.2', '13.2'))]]), ('a hole as large as the part', [[outer, outer]]), ('a hole that is larger', [[inner, outer]]), ('a hole alone, behind an empty ring', [[[], outer]])): none(name, l)
    # Two degrees, over all corners.
    small = around(77, '13.5', '0.2', '0.2'); point = lambda x, y: [[(deg(x), deg(y))]]; a = cm2('0.04')
    for x, y, dx, dy in ((F('78.9'), F('13.5'), U, 0), (F('75.1'), F('13.5'), -U, 0), (77, F('15.4'), 0, U), (77, F('11.6'), 0, -U)):
        one(f'a corner 2 degrees away, {x} {y}', small + [point(x, y)], a, 77, '13.5'); none(f'a corner a unit further, {x} {y}', small + [point(x + dx, y + dy)]); none(f'the same as a hole, {x} {y}', [[small[0][0], point(x + dx, y + dy)[0]]])
    for o, name in ((rect(77, 13, 79 + U, 14), 'wide'), (rect(77, 12, 78, 14 + U), 'high'), (rect(77, 13, 80, 14), 'very wide'), (rect(77, 12, 78, 15), 'very high')): none(f'too {name}', o)
    none('two corners on their own that are too far from each other', around(78, '13.5', '0.2', '0.2') + [point('77.1', '13.5'), point('79.2', '13.5')])
    # A square less a hole that is nearly as large: the centre is far away. One unit of the square is 200 units of the centre, and 100 in the second.
    def lon(side, d): l = [[box('0.8975', 13, '1.8975', 14), box(0, '13.0025', 1, '13.9975')]]; return [[[(side * (x + d * (i == 0)), y) for x, y in r] for i, r in enumerate(p)] for p in l]
    def lat(side, d): l = [[box(10, '0.595', 11, '1.595'), box('10.005', 0, '10.995', 1)]]; return [[[(x, side * (y + d * (i == 0))) for x, y in r] for i, r in enumerate(p)] for p in l]
    for d, ok in ((0, 1), (2499, 1), (2500, 0)):
        if ok: one(f'a centre at 180, {d}', lon(1, d), cm2(F('1.791025') + 2 * d * U * F('0.995')), 180, '13.5'); one(f'a centre at -180, {d}', lon(-1, d), cm2(F('1.791025') + 2 * d * U * F('0.995')), -180, '13.5')
        else: none(f'a centre beyond 180, {d}', lon(1, d))
    one('a centre at -180, 2500', lon(-1, 2500), cm2(F('1.791025') + 5000 * U * F('0.995')), -180, '13.5'); none('a centre beyond -180', lon(-1, 2501))
    for d in (0, 4999): one(f'a centre at 60, {d}', lat(1, d), cm2(F('1.1881') + 2 * d * U * F('0.99'), 55800002, 111412287), '10.5', 60, 55800002, 111412287)
    none('a centre beyond 60', lat(1, 5000)); one('a centre at -60', lat(-1, 5000), cm2(F('1.1881') + 10_000 * U * F('0.99'), 55800002, 111412287), '10.5', -60, 55800002, 111412287); none('a centre beyond -60', lat(-1, 5001))

def pixels():
    """Step 3: the margin, the distances, `touched`, and what is found."""
    global group; group = 'pixels'; o = rect(78, '13.4999', '78.0001', '13.5001'); area = cm2('0.00000002'); here = '78.00005', '13.5'; yes = 7, 1, 1
    def one(name, p, v, grow=0, touched=0, size='0.0002', o=o, area=area, here=here, small=10 ** 17): case(name, pond(o, dot(*p, size=size), NONE, grow, small, touched), *told(v, NO, area, grow, *here)); case(name + ', the other map', pond(o, NONE, dot(*p, size=size), grow, small, touched), *told(NO, v, area, grow, *here))
    def near(name, p, reach, **more): one(f'{name}, {reach:,} mm', p, NO, reach, **more); one(f'{name}, a mm more', p, yes, reach + 1, **more)
    # A ten thousandth of a degree is 10,826.3 mm to the east and 11,063.5 mm to the north.
    near('east', ('78.0002', '13.5'), 10_826); near('west', ('77.9999', '13.5'), 10_826); near('north', ('78.00005', '13.5002'), 11_063); near('south', ('78.00005', '13.4998'), 11_063)
    for x in ('78.0002', '77.9999'):
        for y in ('13.5002', '13.4998'): near(f'the corner towards {x} {y}', (x, y), 15_479)
    near('further north than east of a corner', ('78.0002', '13.5003'), 24_633)
    slanted = [[ring(('78.0002', '13.5'), ('78', '13.5002'), ('77.9998', '13.5'), ('78', '13.4998'))]]; near('a slanted side', ('78.0002', '13.5002'), 15_475, o=slanted, area=cm2('0.00000008'), here=(78, '13.5'))
    holed = [[around(78, '13.5', '0.001', '0.001')[0][0], around(78, '13.5', '0.0004', '0.0004')[0][0]]]; near('in the middle of a hole', (78, '13.5'), 21_652, o=holed, area=cm2('0.00000084'), here=(78, '13.5')); one('in a hole, touched', (78, '13.5'), NO, 10 ** 6, 1, o=holed, area=cm2('0.00000084'), here=(78, '13.5'))
    twice = box(78, '13.4999', '78.0001', '13.5001') * 2
    for small, g, v in ((0, 0, NO), (1, 6_000, yes)): case(f'a ring that goes round twice, small {small}', pond([[twice]], dot(*here), NONE, 6_000, small), *told(v, NO, 0, g, *here))
    # At 12.14 degrees a degree to the north has 110,623,400 mm, so 0.005 degree are 553,117 mm: at most the margin, and that is allowed.
    for g, v in ((553_116, NO), (553_117, yes)): case(f'just at the margin, {g:,}', pond(around(78, '12.14', '0.0002', '0.0002'), dot(78, '12.1451'), NONE, g), *told(v, NO, cm2('0.00000004', 108846129, 110623400), g, 78, '12.14', 108846129, 110623400))
    for name, x, y, v in (('the west side', 78, '13.5', yes), ('the south side', '78.00005', '13.4999', yes), ('the east side', '78.0001', '13.5', NO), ('the north side', '78.00005', '13.5001', NO), ('the south-west corner', 78, '13.4999', yes), ('the north-east corner', '78.0001', '13.5001', NO)): one(f'on {name}', (x, y), v); one(f'on {name}, a margin of 1', (x, y), yes, 1)
    # Touched. The pixels are squares around the position.
    # A corner of a triangle that points at a pixel: in 10^-4 degree its corners are (-2, 0), (4, 3.5) and (-2, -3.5), and the pixel is that from (3, 4) to (6, 7). Both sides at the
    # corner would run into the pixel, but end half a unit below it. The same with south and west for north and east, and with x and y for each other. The area is 10.5 units.
    for name, turn in (('north-east', lambda x, y: (x, y)), ('south-west', lambda x, y: (-x, -y)), ('east', lambda x, y: (y, x))):
        place = lambda *c: tuple(F(z) + v / 10 ** 4 for z, v in zip((78, '13.5'), turn(*map(F, c)))); one(f'a corner points at it from afar, {name}, touched', place('4.5', '5.5'), NO, 0, 1, '0.0003', [[ring(place(-2, 0), place(4, '3.5'), place(-2, '-3.5'))]], cm2('0.000000105'), (78, '13.5'))
    def touch(name, p, v, size='0.0002', **more): one(name + ', touched', p, v, 15_000, 1, size, **more)
    for name, p, dx, dy in (('east', ('78.0002', '13.5'), -1, 0), ('west', ('77.9999', '13.5'), 1, 0), ('north', ('78.00005', '13.5002'), 0, -1), ('south', ('78.00005', '13.4998'), 0, 1)): touch(f'a side in common, {name}', p, NO); touch(f'a unit over the side, {name}', (F(p[0]) + dx * U, F(p[1]) + dy * U), yes)
    touch('on the east side', ('78.0001', '13.5'), yes, '0.00002'); touch('inside', ('78.00003', '13.5'), yes, '0.00002'); touch('the outline within the pixel', ('78.0009', '13.5'), yes, '0.002'); touch('beside it', ('78.0003', '13.5'), NO); touch('a pixel that is only near', ('78.0002', '13.5'), NO, '0.0001')
    here2 = dict(o=slanted, area=cm2('0.00000008'), here=(78, '13.5')); touch('a slanted side through the corner of the pixel', ('78.0002', '13.5002'), NO, **here2); touch('a unit further in', (F('78.0002') - U, F('13.5002')), yes, **here2); touch('a slanted side beside the pixel', ('78.0002', '13.5002'), NO, '0.0001', **here2)
    pointed = o + [[ring(('78.0005', '13.5'))]]; touch('a corner alone', ('78.0005', '13.5'), yes, o=pointed); touch('a corner alone on the side of the pixel', ('78.0006', '13.5'), NO, o=pointed); near('a corner alone', ('78.0006', '13.5'), 10_826, o=pointed)
    # Which pixel is which: two rows and three columns, wider than high. The body is around the centre of the last one.
    for k, (x, y) in enumerate(((F(x), F(y)) for y in ('13.5003', '13.5001') for x in ('78.00015', '78.00045', '78.00075')), 1): case(f'pixel {k} of six', pond(around(x, '13.5', '0.0001', '0.0004' if k > 3 else '0.0008'), grid(78, '13.5004', '0.0003', '0.0002', [[1, 2, 3], [4, 5, 6]]), NONE, 0), *told((k, 1, 1) if k > 3 else (k + 3, 2, 2), NO, cm2('0.00000004' if k > 3 else '0.00000008'), 0, x, '13.5'))
    three = grid('77.9997', '13.5001', '0.0002', '0.0002', [[0, 0, 0]])[:6]; wide = around(78, '13.5', '0.001', '0.001')
    for l, v in (([M, -5, -3], (-3, 3, 2)), ([3, 9, 4], (9, 3, 3)), ([9, 3, 4], (9, 3, 3)), ([4, 3, 9], (9, 3, 3)), ([M, M, M], (M, 3, 0)), ([0, M, -1], (0, 3, 2)), ([M, 5, M], (5, 3, 1)), ([10 ** 15, -10 ** 15, 0], (10 ** 15, 3, 3)), ([-10 ** 15, M, M], (-10 ** 15, 3, 1)), ([2, 2, 2], (2, 3, 3)), ([], NO)):
        case(f'the values {l}', pond(wide, three[:4] + [1, len(l), *l], NONE), *told(v, NO, cm2('0.000001'), 0, 78, '13.5')); case(f'the values {l} in rows', pond(wide, NONE, grid('77.9999', '13.5003', '0.0002', '0.0002', [[v_] for v_ in l])), *told(NO, v, cm2('0.000001'), 0, 78, '13.5'))
    # Two maps with grids and numbers of rows of their own.
    case('two grids', pond(wide, grid('77.9995', '13.5005', '0.0005', '0.0005', [[1, 2], [3, 4]]), grid('77.999', '13.501', '0.001', '0.001', [[5, 6, 7]])), *told((4, 4, 4), NO, cm2('0.000001'), 0, 78, '13.5'))

def faults_5():
    """The ends of each range, two faults in one question, and lines that are no question of section 5."""
    global group; group = 'faults'; o = around(78, '13.5', '0.0002', '0.0002'); area = cm2('0.00000004'); fine = lambda g=15_000, v=NO, w=NO: told(v, w, area, g, 78, '13.5')
    for g, ok in ((-1, 0), (0, 1), (10 ** 6, 1), (10 ** 6 + 1, 0)): case(f'grow {g}', pond(o, grow=g), *(fine(g) if ok else [ARGUMENT]))
    for s, g in ((-1, M), (0, 0), (1, 0), (10 ** 17, 15_000), (10 ** 17 + 1, M)): case(f'small {s}', pond(o, small=s), *([ARGUMENT] if g is M else fine(g)))
    for t, ok in ((-1, 0), (0, 1), (1, 1), (2, 0)): case(f'touched {t}', pond(o, touched=t), *(fine() if ok else [ARGUMENT]))
    good = [deg(78), deg(13), 10 ** 12, 10 ** 12, 1, 1, 3]
    for name, i, l in (('x0', 0, ((180 * D, 1), (180 * D + 1, 0), (-180 * D, 1), (-180 * D - 1, 0))), ('y0', 1, ((60 * D, 1), (60 * D + 1, 0), (-60 * D, 1), (-60 * D - 1, 0))), ('dx', 2, ((0, 0), (1, 1), (D, 1), (D + 1, 0), (-1, 0))), ('dy', 3, ((0, 0), (1, 1), (D, 1), (D + 1, 0), (-1, 0))), ('a value', 6, ((D, 1), (D + 1, 0), (-D, 1), (-D - 1, 0), (M, 1)))):
        for v, ok in l:
            m = good[:i] + [v] + good[i + 1:]; case(f'{name} {v}', pond(o, m), *(fine() if ok else [RANGE])); case(f'{name} {v} of the second map', pond(o, good, m), *(fine() if ok else [RANGE]))
    for m, ok in (([[], []], 1), ([[1, 2], [3, 4], [M, M]], 1), ([[], [1]], 0), ([[1], []], 0), ([[1], [1], [1, 1]], 0), ([[1, 1], [1], [1, 1]], 0), ([[1], [1, 1], [1, 1]], 0)): g = grid(10, 13, 1, 1, m); case(f'rows {m}', pond(o, g), *(fine() if ok else [SIZE])); case(f'rows {m} of the second map', pond(o, NONE, g), *(fine() if ok else [SIZE]))
    case('rows of other lengths in the other map', pond(o, grid(10, 13, 1, 1, [[1]]), grid(10, 13, 1, 1, [[1, 2]])), *fine())
    for x, y in ((180, 0), (-180, 0), (0, 60), (0, -60)): q = (deg(x) + (x > 0) - (x < 0), deg(y) + (y > 0) - (y < 0)); case(f'the body at the end, {x} {y}', pond([[[(deg(x), deg(y))]]]), CENTRE); case(f'the body beyond, {x} {y}', pond([[[(deg(x), deg(y)), q]]]), RANGE); case(f'a hole beyond, {x} {y}', pond([[o[0][0], [q]]]), RANGE)
    A = [dict(grow=-1), dict(small=-1), dict(touched=2)]; S = [dict(order=grid(10, 13, 1, 1, [[1], []])), dict(catchment=grid(10, 13, 1, 1, [[1], []]))]; R = [dict(order=[deg(181), *good[1:]]), dict(catchment=good[:6] + [D + 1]), dict(o=[[[(0, 61 * D)]]])]; C = [dict(o=[])]; reasons = ARGUMENT, SIZE, RANGE, CENTRE
    for i, l in enumerate((A, S, R, C)):
        for r in (A, S, R, C)[i:]:
            for u in l:
                for z in r:
                    if u is z or not set(u) & set(z): case(f'{list(u.items())!s:.40} and {list(z.items())!s:.40}', pond(**dict(o=o) | z | u), reasons[i])
    q = pond(o, good, good)
    for name, x in (('5 alone', [5]), ('as section 4', [4, *q[1:]]), ('as section 6', [6, *q[1:]]), ('one more', q + [0]), ('one more M', q + [M])): case(name, x, NOTHING)
    for i in range(1, len(q)): case(f'{i} words', q[:i], NOTHING)
    for i in range(len(q)):
        if i not in (len(q) - 1, len(q) - 8): case(f'M at {i}', q[:i] + [M] + q[i + 1:], NOTHING)
    for name, i in (('parts', 4), ('rings', 5), ('corners', 6), ('rows', 19), ('values', 20), ('rows of the second map', 26), ('values of the second map', 27)):
        for v in (q[i] - 1, q[i] + 1, -1, 2 ** 64 + q[i]): case(f'{v} as the count of {name}', q[:i] + [v] + q[i + 1:], NOTHING)

def many_of_each():
    """Each list with many members, of which the first, a middle one and the last decide, and one known value among many missing ones."""
    global group; group = 'many'; five = lambda n: (0, 0, 0, 0, n)
    # Section 4: 40 regions side by side, 60 works in one, 30 lines, parts and holes of one region.
    row = [(n, rect(n, 0, n + 1, 1)) for n in range(1, 41)]
    for k in (1, 20, 40): case(f'40 regions, a work in {k}', ask(row, [(at(k + F(1, 2), '0.5'), T, P)]), *ans([(n, {(2019, 3): 1}, 1, 0) if n == k else (n, {}, 0, 1) for n in range(1, 41)], five(1)))
    case('60 works in one region', ask([ONE], [(at(5, 5), T, P)] * 60, least=60), *ans([(1, {(2019, 3): 60}, 60, 0)], five(60))); case('60 works, of which one is dated', ask([ONE], [(at(5, 5), T if i == 41 else M, P) for i in range(60)]), *ans([(1, {(2019, 3): 1}, 1, 0)], (59, 0, 0, 0, 1)))
    case('60 works, of which one is inside', ask([ONE], [(at(5, 5) if i == 41 else at(50, 5), T, P) for i in range(60)]), *ans([(1, {(2019, 3): 1}, 1, 0)], (0, 0, 0, 59, 1))); case('60 works, of which one has a kind', ask([ONE], [(at(5, 5), T, P if i == 41 else M) for i in range(60)]), *ans([(1, {(2019, 3): 1}, 1, 0)], (0, 0, 59, 0, 1)))
    case('60 works, of which one has a position', ask([ONE], [(at(5, 5) if i == 41 else M, T, P) for i in range(60)]), *ans([(1, {(2019, 3): 1}, 1, 0)], (0, 0, 0, 59, 1), 59)); case('60 works in 40 regions on each other', ask([(n, rect(0, 0, 10, 10)) for n in range(40, 0, -1)], [(at(5, 5), T, P)] * 60), *ans([(n, {(2019, 3): 60}, 60, 0) for n in range(1, 41)], five(60)))
    parts = [[box(n, 0, F(2 * n + 1, 2), 1)] for n in range(30)]; holes = [[box(0, 0, 30, 1), *(box(n, 0, F(2 * n + 1, 2), 1) for n in range(30))]]
    for k in (0, 15, 29):
        p, h = at(k + F(1, 4), '0.5'), at(k + F(3, 4), '0.5')
        for name, o, one, none_ in (('30 parts', parts, p, h), ('30 holes', holes, h, p)): case(f'{name}, in {k}', ask([(1, o)], [(one, T, P), (none_, T, P)]), *ans([(1, {(2019, 3): 1}, 1, 0)], (0, 0, 0, 1, 1)))
        case(f'30 lines of one region, in {k}', ask([(1, [p_]) for p_ in parts], [(p, T, P), (h, T, P)]), *ans([(1, {(2019, 3): 1}, 1, 0)], (0, 0, 0, 1, 1)))
    # Section 5, all at the latitude 13.5. [s] is a pixel of a ten thousandth of a degree, and the k-th one in a row or a column around the centre has its middle at k - 49.5.
    s = F(1, 10 ** 4); y0 = F('13.5'); wide = lambda n, m: [[[(deg(78 + x * s * n), deg(y0 + y * s * m)) for x, y in ((-1, -1), (1, -1), (1, 1), (-1, 1))]]]; here = 78, '13.5'
    line = lambda v: grid(78 - 50 * s, y0 + s, s, 2 * s, [v]); pile = lambda v: grid(78 - s, y0 + 50 * s, 2 * s, s, [[x] for x in v]); area = lambda n: cm2(4 * n * s * s)
    for k in (0, 49, 99):
        v = [i % 7 if i != k else 100 for i in range(100)]; one = [5 if i == k else M for i in range(100)]
        for touched in (0, 1):
            case(f'100 columns, the largest in {k}, {touched}', pond(wide(50, 1), line(v), pile(v), 0, 0, touched), *told((100, 100, 100), (max(v[49], v[50]), 2, 2), area(50), 0, *here))
            case(f'100 rows, the largest in {k}, {touched}', pond(wide(1, 50), NONE, pile(v), 0, 0, touched), *told(NO, (100, 100, 100), area(50), 0, *here)); case(f'100 columns, a value in {k} alone, {touched}', pond(wide(50, 1), line(one), NONE, 0, 0, touched), *told((5, 100, 1), NO, area(50), 0, *here)); case(f'100 rows, a value in {k} alone, {touched}', pond(wide(1, 50), NONE, pile(one), 0, 0, touched), *told(NO, (5, 100, 1), area(50), 0, *here))
    # An empty list has the count 0. With -1 in its place the line is no question.
    head = [4, 2019, 2021, 2, 1, 1]; work = [*at(5, 5), M, M]; map_ = [0, 0, 1, 1]
    for name, l in (('regions', [*head, -1, 0]), ('works', [*head, 0, -1]), ('parts', [*head, 1, 1, -1, 0]), ('rings', [*head, 1, 1, 1, -1, 0]), ('corners', [*head, 1, 1, 1, 1, -1, 0]), ('signs of a stamp', [*head, 0, 1, *at(5, 5), -1, M]), ('signs of a kind', [*head, 0, 1, *at(5, 5), M, -1]),
                    ('parts of a body', [5, 0, 0, 0, -1, *map_, 0, *map_, 0]), ('rows', [*pond(wide(1, 1))[:-1], -1]), ('values of a row', [*pond(wide(1, 1))[:-1], 1, -1])): case(f'-1 {name}', l, 2); assert -1 in l
    big = grid(78 - 20 * s, y0 + 20 * s, s, s, [[40 * r + c for c in range(40)] for r in range(40)]); case('1,600 pixels', pond(wide(20, 20), big, NONE, 0), *told((1599, 1600, 1600), NO, area(400), 0, *here)); case('100 of 1,600 pixels', pond(wide(5, 5), big, NONE, 0), *told((40 * 24 + 24, 100, 100), NO, area(25), 0, *here))
    # The margin: 0.00005 degree to the next centre is 5,414 mm to the east and 5,532 mm to the north, so that a margin of 6,000 mm takes one pixel more on each side, and none at the corners, which are 7,740 mm away.
    case('a margin around 100 pixels', pond(wide(5, 5), big, NONE, 6000, 10 ** 17), *told((40 * 25 + 24, 140, 140), NO, area(25), 6000, *here)); case('a margin around 100 pixels, corners too', pond(wide(5, 5), big, NONE, 7800, 10 ** 17), *told((40 * 25 + 25, 144, 144), NO, area(25), 7800, *here)); case('a margin around 100 pixels, one value', pond(wide(5, 5), grid(78 - 20 * s, y0 + 20 * s, s, s, [[-4 if (r, c) == (25, 20) else M for c in range(40)] for r in range(40)]), NONE, 6000, 10 ** 17), *told((-4, 140, 1), NO, area(25), 6000, *here))
    # 40 squares of a pixel each, every other one of 80, as parts, as holes, and as the teeth of one ring.
    cell = lambda k: [(deg(78 + (x + 2 * k - 40) * s), deg(y0 + y * s)) for x, y in ((0, -1), (1, -1), (1, 1), (0, 1))]; strip = lambda f: grid(78 - 40 * s, y0 + s, s, 2 * s, [[f(i) for i in range(80)]])
    teeth = [[ring((78 - 40 * s, y0 - s), (78 + 40 * s, y0 - s), (78 + 40 * s, y0)) + [c for k in range(39, -1, -1) for c in ((deg(78 + (2 * k - 39) * s), deg(y0)), (deg(78 + (2 * k - 39) * s), deg(y0 + s)), (deg(78 + (2 * k - 40) * s), deg(y0 + s)), (deg(78 + (2 * k - 40) * s), deg(y0)))]]]
    for k in (0, 21, 39):
        for t in (0, 1):
            case(f'40 parts, the largest in {k}, {t}', pond([[cell(j)] for j in range(40)], strip(lambda i: 500 + i % 2 * 99 if i // 2 == k else i), NONE, 0, 0, t), *told((500, 40, 40), NO, cm2(80 * s * s), 0, 78 - s / 2, '13.5')); case(f'40 parts, one value in {k}, {t}', pond([[cell(j)] for j in range(40)], strip(lambda i: 3 if i == 2 * k else 9 if i % 2 else M), NONE, 0, 0, t), *told((3, 40, 1), NO, cm2(80 * s * s), 0, 78 - s / 2, '13.5'))
        # The holes leave the odd pixels; their common centre lies half a pixel to the east.
        case(f'40 holes, the largest in {k}', pond([[wide(40, 1)[0][0], *map(cell, range(40))]], strip(lambda i: 500 if i == 2 * k + 1 else 900 - i if i % 2 == 0 else i), NONE, 0, 0), *told((500, 40, 40), NO, cm2(80 * s * s), 0, 78 + s / 2, '13.5'))
    # Two such rings, the second one upside down, so that the centre stays at 13.5. An oblong of 80 around x = 0 and teeth of 40 around x = -1/2: the centre is a sixth of a pixel to the west.
    up, two = 2 * 10 ** 11, 27 * D; a = [(x, y + up) for x, y in teeth[0][0]]; full, none_ = list(range(80)), [900] * 80
    case('two rings of 163 corners', pond([[a], [[(x, two - y) for x, y in a]]], grid(78 - 40 * s, y0 + 3 * s, s, s, [full, full, none_, none_, full, full]), NONE, 0, 0), *told((79, 240, 240), NO, cm2(240 * s * s), 0, F(77_999_983_333, 10 ** 9), '13.5'))

    # The same margin to the south of the equator and to the west of Greenwich, where the cosine is the same.
    for x, y in ((78, '-13.5'), (-78, '13.5'), (-78, '-13.5')):
        square = [[[(deg(x + u * 5 * s), deg(F(y) + v * 5 * s)) for u, v in ((-1, -1), (1, -1), (1, 1), (-1, 1))]]]; case(f'a margin at {x}, {y}', pond(square, grid(x - 20 * s, F(y) + 20 * s, s, s, [[40 * r + c for c in range(40)] for r in range(40)]), NONE, 6000, 10 ** 17), *told((40 * 25 + 24, 140, 140), NO, area(25), 6000, x, y))
    # A ring of 23 corners whose last side, along the west, is alone in the outer quarter of a column: 20 columns are touched, 18 have their middle in it. And a hole of 5.5 pixels: of the
    # 36 pixels with their middle in it its sides touch the 20 outer ones.
    twenty = lambda r, c: grid(78 - 10 * s, y0 + 10 * s, s, s, [[7 if (i, j) == (r, c) else M for j in range(20)] for i in range(20)]); point = lambda u, v: (deg(78 + F(u) * s), deg(y0 + F(v) * s))
    many = [[[*(point(u, -10) for u in ('-9.25', *range(-9, 10), '9.25')), point('9.25', 10), point('-9.25', 10)]]]; holed = [[wide(10, 10)[0][0], [point(u, v) for u, v in (('-2.75', '-2.75'), ('2.75', '-2.75'), ('2.75', '2.75'), ('-2.75', '2.75'))]]]
    case('the last of 23 sides touches', pond(many, twenty(10, 0), NONE, 0, 0, 1), *told((7, 400, 1), NO, cm2(370 * s * s), 0, *here)); case('no middle behind the last of 23 sides', pond(many, twenty(10, 0), NONE, 0), *told((None, 360, 0), NO, cm2(370 * s * s), 0, *here))
    case('the side of a hole touches', pond(holed, twenty(7, 10), NONE, 0, 0, 1), *told((7, 384, 1), NO, cm2(F('369.75') * s * s), 0, *here)); case('a middle in the hole', pond(holed, twenty(7, 10), NONE, 0), *told((None, 364, 0), NO, cm2(F('369.75') * s * s), 0, *here))


def alone():
    """Conditions that the rule does not have: more than 12 corners or two parts, holes of a later part, long sides, large pixels, other latitudes, and values that another program reads as none."""
    global group; group = 'no other condition'; o = rect(78, '13.4999', '78.0001', '13.5001'); a = cm2('0.00000002'); here = '78.00005', '13.5'; yes = 7, 1, 1; side = 10 ** 17
    def near(name, p, reach, o, area, here, kx=KX, ky=KY):
        for g, v in ((reach, NO), (reach + 1, yes)): case(f'{name}, {g:,} mm', pond(o, dot(*p), NONE, g, side), *told(v, NO, area, g, *here, kx, ky))
    # 97 corners more on the south side. The next side is a ten thousandth of a degree away, 10,826.3 mm.
    many = [[[(deg(78 + F(i, 10 ** 6)), deg('13.4999')) for i in range(101)] + [(deg('78.0001'), deg('13.5001')), (deg(78), deg('13.5001'))]]]
    near('103 corners', ('78.0002', '13.5'), 10_826, many, a, here); near('far to the north', ('78.00005', '13.5091'), 995_713, o, a, here)   # 0.009 * 110,634,813 = 995,713.3
    near('a side of 0.6 degree', (78, '13.5002'), 11_063, around(78, '13.5', '0.6', '0.0002'), cm2('0.00012'), (78, '13.5'))
    near('on both sides of the equator', (10, '0.0002'), 11_057, around(10, 0, '0.0002', '0.0002'), cm2('0.00000004', 111319491, 110574276), (10, 0), 111319491, 110574276)
    # At 45 degrees the square of the cosine is a half: 111,319,490.793 sqrt(1 / 2) / sqrt(1 - e2 / 2) and 111,319,490.793 (1 - e2) / (1 - e2 / 2)^(3 / 2).
    for y in (45, -45): case(f'the latitude {y}', pond(around(10, y, '0.0002', '0.0002')), *told(NO, NO, cm2('0.00000004', 78846835, 111131777), 15_000, 10, y, 78846835, 111131777))
    # In ten thousandths of a degree: a part of 4 with its centre at 1, one of 8 at 6, and in that a hole of 1 at 6.5, so (4 + 48 - 6.5) / 11 = 4.13636.
    holed = rect(78, '13.4999', '78.0002', '13.5001') + [[box('78.0004', '13.4999', '78.0008', '13.5001'), box('78.0006', '13.49995', '78.0007', '13.50005')]]
    near('in the hole of the second part', ('78.00065', '13.5'), 5_413, holed, cm2('0.00000011'), ('78.000413636', '13.5')); case('one part three times', pond(o * 3), *told(NO, NO, a, 15_000, *here))
    twice = [box(78, '13.4999', '78.0001', '13.5001') * 2]; case('two parts without a point', pond([twice, twice], dot(*here), NONE, 6_000, 1), *told(yes, NO, 0, 6_000, *here))
    for t in (0, 1): case(f'a pixel of half a degree, {t}', pond(around(78, '13.5', '0.2', '0.2'), dot(78, '13.5', size='0.5'), NONE, 0, 0, t), *told(yes, NO, cm2('0.04'), 0, 78, '13.5'))
    case('a pixel 8 times as high as wide, touched at its foot', pond(o, grid(78, '13.5008', '0.0001', '0.0008', [[7]]), NONE, 0, 0, 1), *told(yes, NO, a, 0, *here))
    wide = around(78, '13.5', '0.001', '0.001'); row = lambda *l: grid('77.9997', '13.5001', '0.0002', '0.0002', [list(l)])
    case('-999 is a value', pond(wide, row(-999, M, -1000), row(-1, M, -9999)), *told((-999, 3, 2), (-1, 3, 2), cm2('0.000001'), 0, 78, '13.5')); case('a catchment of 10^14', pond(wide, NONE, row(10 ** 14, 5, M)), *told(NO, (10 ** 14, 3, 2), cm2('0.000001'), 0, 78, '13.5'))
    # Section 4.
    case('the largest number is low', ask([(10 ** 9, [])], []), *ans([(10 ** 9, {}, 0, 1)], (0, 0, 0, 0, 0))); case('of no kind in two regions, unknown 1', ask([ONE, (2, ONE[1])], [(at(5, 5), T, 'other')], unknown=1), *ans([(1, {(2019, 7): 1}, 1, 0), (2, {(2019, 7): 1}, 1, 0)], (0, 0, 0, 0, 1)))
    case('10,001 equal works, below least', ask([ONE], [(at(5, 5), T, P)] * 10_001, least=10_002), *ans([(1, {(2019, 3): 10_001}, 10_001, 1)], (0, 0, 0, 0, 10_001)))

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

def bodies_by_chance(count, seed):
    """Section 5: corners on a grid that the pixels share, so that sides, centres of pixels and equal numbers meet often. Some limits lie near the area."""
    global group; group = 'by chance, section 5'; r = random.Random(seed); pick = r.choice
    for i in range(count):
        s = pick((D // 10 ** 4, D // 10 ** 4, D // 2, 1)); x0, y0 = pick((78, -5, 0)) * D, pick((27 * D // 2, -28 * D, 0)); corner = lambda: (x0 + r.randint(-3, 3) * s, y0 + r.randint(-3, 3) * s)
        def a_ring():
            if r.random() < .5: (a, b), (c, d) = corner(), corner(); return [(a, b), (c, b), (c, d), (a, d)][::pick((1, -1))]
            return [corner() for _ in range(pick((0, 1, 2, 3, 4, 5)))]
        for _ in range(pick((1, 5, 5, 5))):   # most have a centre
            o = [[a_ring() for _ in range(pick((1, 1, 1, 2, 3)))] for _ in range(pick((1, 1, 2, 3, 6)))]
            if model.centred(o): break
        def a_map():
            rows, cols = r.randint(0, 5), r.randint(0, 5); step = lambda: min(D, pick((s, s, 2 * s, s // 2 or 1, 3 * s))); v = lambda: pick((M, 0, r.randint(-9, 9), r.randint(1, 5)))
            return [x0 + r.randint(-8, 2) * s // 2, y0 + r.randint(-2, 8) * s // 2, step(), step(), rows, *(x for _ in range(rows) for x in (cols, *(v() for _ in range(cols))))]
        maps = a_map(), a_map(); a = model.shape_chains(pond(o)); a = a[7] if len(a) > 1 else 0
        q = pond(o, *maps, pick((0, 1, 10_826, r.randint(0, 50_000), r.randint(0, 10 ** 6))), min(10 ** 17, max(0, pick((9_000_000, 10 ** 17, 0, a, a + 1, a - 1)))), pick((0, 0, 1))); case(str(i), q, *model.shape_chains(q))
        if i % 5 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, 65, 10 ** 18)); case(f'{i} with a change', q, *model.shape_chains(q))

# {1 Section 6}  The outline [HERE] of the rule is a hundredth of a degree wide and high, around (78.005, 13.5). [long_] is the length of an edge by sites section 2: the whole number d of
# thousandths of a mm for which (2 d - 1) squared is at most 4,000,000 q, and (2 d + 1) squared is more. K13 is the area of a cell of the strip from 13.5 on, from the rule; the
# strip in front of it has 1,197,795,383 by overlaps section 3.
HERE = rect(78, '13.495', '78.01', '13.505'); K13, K12 = 1_197_746_466, 1_197_795_383
def path(*c): return [ring(*c)]
def river_question(lines, lakes=(), o=HERE):
    """[lines] are (name, parts) and [lakes] (name, outline)."""
    return [6, *put(o), len(lines), *(v for n, parts in lines for v in (*said(n), len(parts), *(x for q in parts for x in (len(q), *flat(q))))), len(lakes), *(v for n, l in lakes for v in (*said(n), *put(l)))]
def streams(rivers, areas=(), east='78.005', north='13.5', kx=KX, ky=KY):
    """[rivers] are (first line, exact length in thousandths of a mm)."""
    return [0, len(rivers), *(v for i, l in rivers for v in (i, (F(l) / 1000 + F(1, 2)).__floor__())), *((F(a) + F(1, 2)).__floor__() for a in areas), nano(east), nano(north), kx, ky]
def long_(dx, dy, kx=KX, ky=KY):
    q = 10 ** 6 * ((F(dx) * kx) ** 2 + (F(dy) * ky) ** 2); d = int(math.isqrt(int(4 * q)) + 1) // 2; assert (d == 0 or (2 * d - 1) ** 2 <= 4 * q) and 4 * q < (2 * d + 1) ** 2; return d
def level(y, a='77.99', b='78.03'): return path((a, y), (b, y))
def ground(square, k=K13): return 100_000 * k * F(square)

def rule_6():
    """The examples of the rule, by their numbers there."""
    global group; group = 'section 6 of the rule'; mm = lambda n: 1000 * n
    seven = [('Asha Nadi', level('13.5')), (M, level('13.5')), ('asha-nadi', level('13.501')), ('Asha Nadi', level('13.499')), ('Kala', path((78, '13.49'), (78, '13.51'))), ('Bela', path(('78.01', '13.49'), ('78.01', '13.51'))), ('NA', level('13.6'))]
    case('6.1', river_question(seven), *streams([(1, mm(3_247_904)), (6, 0), (5, mm(1_106_348)), (2, mm(1_082_635))])); lake = rect('78.005', '13.5', '78.015', '13.505')
    case('6.2', river_question([], [('Lake', lake), ('Far', rect(80, 14, 81, 15)), ('Lake', lake), ('Empty', [])]), *streams([], [2_994_366_165, 0, 2_994_366_165, 0]))
    case('6.3', river_question([]), *streams([])); case('6.4', river_question([('Asha', path((78, '13.5'))), ('Asha', [])]), *streams([(1, 0)])); case('6.5', river_question([('Asha', level('13.5') * 2)]), *streams([(1, mm(2_165_270))])); case('6.6', river_question([], o=[]), CENTRE)

def flows():
    """Lengths: which part of an edge is in, and what is added up before it is rounded."""
    global group; group = 'lengths'; whole = long_('0.01', 0)
    def one(name, parts, length, o=HERE, **more): case(name, river_question([('A', parts)], o=o), *streams([(1, length)], **more))
    for name, a, b, v in (('west', (78, '13.495'), (78, '13.505'), 1), ('east', ('78.01', '13.495'), ('78.01', '13.505'), 0), ('south', (78, '13.495'), ('78.01', '13.495'), 1), ('north', (78, '13.505'), ('78.01', '13.505'), 0)):
        for w, c, d in (('', a, b), (', the other way', b, a)): one(f'along the {name} side{w}', path(c, d), v * long_(F(b[0]) - F(a[0]), F(b[1]) - F(a[1])))
    one('all of it in', level('13.5', '78.001', '78.004'), long_('0.003', 0)); one('from corner to corner', path((78, '13.495'), ('78.01', '13.505')), long_('0.01', '0.01')); one('a quarter of a slanted edge', path(('77.995', '13.49'), ('78.035', '13.53')), F(long_('0.04', '0.04'), 4))
    one('outside', level('13.6'), 0); one('beside it, at its latitudes', level('13.5', 77, '77.9'), 0); one('a part without a corner', [[]], 0); one('one corner', path(('78.005', '13.5')), 0); one('two equal corners', path(('78.005', '13.5'), ('78.005', '13.5')), 0)
    # Three corners make two edges: the way back is not one. And two parts are not joined.
    one('the last corner is joined to none', path(('78.001', '13.5'), ('78.004', '13.5'), ('78.004', '13.502')), long_('0.003', 0) + long_(0, '0.002')); one('there and back', path(('78.001', '13.5'), ('78.004', '13.5'), ('78.001', '13.5')), 2 * long_('0.003', 0))
    one('two parts', level('13.5', '78.001', '78.002') + level('13.501', '78.005', '78.008'), long_('0.001', 0) + long_('0.003', 0))
    hole = [[HERE[0][0], box('78.004', '13.499', '78.006', '13.501')]]
    one('through a hole', level('13.5', 78, '78.01'), F(whole * 8, 10), hole)
    one('on the west side of a hole', path(('78.004', '13.499'), ('78.004', '13.501')), 0, hole); one('on the east side of a hole', path(('78.006', '13.499'), ('78.006', '13.501')), long_(0, '0.002'), hole)
    one('two parts on each other count once', level('13.5', 78, '78.01'), whole, HERE * 2); one('a hole in one of two parts', level('13.5', 78, '78.01'), whole, hole + HERE)
    # A line of 11,084 units is 1.2 thousandths of a mm long, which is 1, and half of it is in. 900 of them are 450 thousandths, which is 0 mm; not rounded first they would be 540.
    tiny = [[(78 * D - 5542, 27 * D // 2), (78 * D + 5542, 27 * D // 2)]]; one('each edge is rounded before the share', tiny * 900, 450); one('and once more at the half', tiny * 1000, 500); one('one below the half', tiny * 999, F(999, 2))
    # A line to the east of 0.001 degree is 108,263.475 mm long. Five lines of 108,263,475 thousandths each are 541,317.375 mm, and rounded one by one 541,315.
    step = level('13.5', '78.001', '78.002'); one('five parts are added up first', step * 5, 5 * 108_263_475); case('five lines are added up first', river_question([('A', step)] * 5), *streams([(1, 5 * 108_263_475)]))
    # Other latitudes, and a centre that is not in the middle of the ranges.
    for y, kx, ky in ((0, 111319491, 110574276), ('-13.5', KX, KY), ('28.6', 97811668, 110829194), ('-28.6', 97811668, 110829194)):
        o = around(10, y, '0.0002', '0.0004'); one(f'to the east at {y}', path(('9.9999', y), ('10.0001', y)), long_('0.0002', 0, kx, ky), o, east=10, north=y, kx=kx, ky=ky); one(f'to the north at {y}', path((10, F(y) - F('0.0002')), (10, F(y) + F('0.0002'))), long_(0, '0.0004', kx, ky), o, east=10, north=y, kx=kx, ky=ky)
    # An outline that stands on a corner: with x to the east and y to the north of its west corner, in thousandths of a degree, it is |x - 5| + |y| <= 5. At y = 2.5 it goes from
    # x = 2.5 to 7.5, half of the edge. The edge y = x / 2 - 2.5 is in from 5 / 3 to 25 / 3, and y = x / 2 - 1 from 2 / 3 to 22 / 3, each time two thirds of it.
    slanted = [[ring((78, '13.5'), ('78.005', '13.495'), ('78.01', '13.5'), ('78.005', '13.505'))]]; one('through slanted sides', level('13.5025', 78, '78.01'), F(whole, 2), slanted)
    for name, a, b in (('through the middle', '13.4975', '13.5025'), ('beside the middle', '13.499', '13.504')):
        for way, c in (('', ((78, a), ('78.01', b))), (', the other way', (('78.01', b), (78, a)))): one(f'slanted, through slanted sides, {name}{way}', path(*c), F(long_('0.01', '0.005') * 2, 3), slanted)
    twice = HERE[0][0]; one('an outline that goes round twice', level('13.5'), 0, [[twice * 2]])

def names():
    """Which lines are one river, and in which order the rivers come."""
    global group; group = 'names'; step = level('13.5', '78.001', '78.002'); k = 108_263_475
    def one(name, l, *rivers): case(name, river_question([(n, step) for n in l]), *streams([(i, n * k) for i, n in rivers]))
    one('one name in many spellings', ['Asha Nadi', 'asha-nadi', 'ASHA_NADI', ' asha   nadi ', '\tAsha\tNadi\n', 'asha\rnadi', '-asha- -nadi_', 'Asha nadi'], (1, 8))
    one('without a name', ['B', M, '', '  ', '-', 'NA', 'na', 'N/A', 'n/a ', 'No Data', 'no-data', '_NO__DATA\t'], (1, 1), (2, 11))
    one('nearly without a name', ['n a', 'na na', 'nodata', 'no data x', 'n/a/', 'M', 'nan', 'none', '0'], (9, 1), (6, 1), (1, 1), (5, 1), (2, 1), (7, 1), (4, 1), (3, 1), (8, 1))
    one('none is a name, and comes in its place', ['z', 'none', 'nil', M], (3, 1), (2, 1), (1, 1), (4, 1)); one('the beginning of another one comes first', ['Asha1', 'Asha', 'Asha 1', 'Ash'], (4, 1), (2, 1), (3, 1), (1, 1)); one('by the first sign that differs', ['b', 'ab', 'aaz', 'ba', 'aab'], (5, 1), (3, 1), (2, 1), (1, 1), (4, 1))
    # The order is that of the numbers of the signs: digits, a to z, letters with accents, other scripts, and signs above 65,535 last.
    one('the order of the signs', ['\U0001f30a', '\uffff', '\u0917', '\u00e9', 'z', 'a', '9', '10', '!', M, '\U0010ffff'], (9, 1), (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (11, 1), (10, 1)); one('an accent makes another name', ['e', '\u00e9', '\u00c9', 'E'], (1, 2), (3, 1), (2, 1))
    one('a long dash and a no-break space are signs', ['a b', 'a\u2013b', 'a\u00a0b'], (1, 1), (3, 1), (2, 1)); one('without a name first in the list', [M, 'z', M, 'a', ''], (4, 1), (2, 1), (1, 3))
    every = [f'River {chr(97 + 7 * i % 26)}{i % 3}' for i in range(78)]; order = sorted(set(every)); assert len(order) == 78; one('78 rivers', every, *((every.index(n) + 1, 1) for n in order)); one('78 rivers, three lines each', every * 3, *((every.index(n) + 1, 3) for n in order))
    one('the last capital letter, and the signs beside the capitals', ['Z', 'z', '@', '`', '[', '{'], (3, 1), (5, 1), (4, 1), (1, 2), (6, 1))
    long = ['x' * 999 + 'b', 'x' * 999 + 'a', 'x' * 999, 'x' * 998 + 'b']; one('names of 1,000 signs', long, (4, 1), (3, 1), (2, 1), (1, 1))
    # The first line of a river is one that adds nothing, and the others stand behind other rivers.
    case('the first line is outside', river_question([('b', step), ('a', level(14)), ('c', []), ('a', step), ('b', []), ('A', step), ('c', level(14))]), *streams([(2, 2 * k), (1, k), (3, 0)])); case('60 lines of one river, of which one is inside', river_question([('a', step if i == 41 else level(14)) for i in range(60)]), *streams([(1, k)]))
    # The name of a polygon plays no part, and a river that is there as a line and as a polygon stands in both.
    case('a polygon with the name of a river', river_question([('a', step)], [('a', rect(78, '13.5', '78.001', '13.501'))]), *streams([(1, k)], [ground('0.000001')]))

def waters():
    """Areas of polygons, each for itself."""
    global group; group = 'polygons'
    def one(name, l, area, o=HERE, **more): case(name, river_question([], [(M, l)], o), *streams([], [area], **more))
    square = rect('78.002', '13.5', '78.004', '13.503'); six = ground('0.000006'); one('all of it in', square, six); one('the other way round', [[square[0][0][::-1]]], six)
    one('over two strips', rect('78.002', '13.498', '78.004', '13.503'), six + ground('0.000004', K12)); one('the strip in the south', rect('78.002', '13.498', '78.004', '13.5'), ground('0.000004', K12)); all_ = ground('0.00005') + ground('0.00005', K12); one('the outline itself', HERE, all_); one('around all of it', rect(77, 13, 79, 14), all_)
    # A quarter of a cell: 0.0025 times 0.001 square degrees are 299,436,616.5, and the half goes up.
    one('a half goes up', rect('78.002', '13.5', '78.0045', '13.501'), ground('0.0000025')); assert ground('0.0000025') == F('299436616.5')
    for name, b in (('west', (77, 13, 78, 14)), ('east', ('78.01', 13, 79, 14)), ('south', (77, 13, 79, '13.495')), ('north', (77, '13.505', 79, 14))): one(f'beside it in the {name}', rect(*b), 0)
    for name, b in (('west', ('77.999', '13.5', '78.001', '13.501')), ('east', ('78.009', '13.5', '78.011', '13.501')), ('north', ('78.002', '13.504', '78.003', '13.506'))): one(f'over the side in the {name}', rect(*b), ground('0.000001'))
    one('a hole', [[*square[0], box('78.003', '13.501', '78.0035', '13.502')]], six - ground('0.0000005')); one('a hole that reaches out of it', [[*square[0], box('78.003', '13.501', '78.005', '13.502')]], ground('0.000006'))
    one('two parts on each other', square * 2, six); one('two parts beside each other', square + rect('78.005', '13.5', '78.006', '13.501'), six + ground('0.000001')); one('a triangle', [[ring(('78.002', '13.5'), ('78.004', '13.5'), ('78.004', '13.503'))]], six / 2)
    hole = [[HERE[0][0], box('78.004', '13.499', '78.006', '13.501')]]; one('the outline has a hole', rect('78.004', '13.5', '78.007', '13.501'), ground('0.000001'), hole); one('the outline has two parts on each other', square, six, HERE * 2); one('in the hole of the outline', rect('78.004', '13.499', '78.006', '13.501'), 0, hole)
    for name, l in (('no part', []), ('a part without a ring', [[]]), ('one corner', [[ring(('78.005', '13.5'))]]), ('two corners', [[ring(('78.002', '13.5'), ('78.004', '13.503'))]])): one(name, l, 0)
    one('at the equator', rect('9.999', '-0.001', '10.001', '0.002'), ground('0.000006', 1_230_907_202), rect(9, -1, 11, 1), east=10, north=0, kx=111319491, ky=110574276)
    # Polygons are not put together, whatever their names are, and each of many has its own area.
    case('three with one name', river_question([], [('Lake', square), ('lake', square), ('LAKE', rect('78.002', '13.5', '78.003', '13.501'))]), *streams([], [six, six, ground('0.000001')]))
    row = [(M if i % 2 else 'x', rect('78.001', '13.5', F('78.001') + F(i, 10 ** 4), '13.501')) for i in range(60)]; case('60 polygons', river_question([], row), *streams([], [ground(F(i, 10 ** 7)) for i in range(60)])); case('60 polygons, of which one is inside', river_question([], [(M, square if i == 41 else rect(1, 1, 2, 2)) for i in range(60)]), *streams([], [six if i == 41 else 0 for i in range(60)]))
    parts = [[box(F('78.001') + F(i, 5000), '13.5', F('78.001') + F(2 * i + 1, 10 ** 4), '13.501')] for i in range(40)]; one('40 parts', parts, ground(F(40, 10 ** 7))); one('40 holes', [[box('78.001', '13.5', '78.009', '13.501'), *(q[0] for q in parts)]], ground(F(40, 10 ** 7)))

def rare():
    """Two things together, and more than two of a kind on one place: holes of later parts, three parts, sides that cross, other latitudes."""
    global group; group = 'rare, section 6'; ends = level('13.5', '78.001', '78.009')
    # Two parts of 3 by 2 thousandths of a degree, a thousandth from each other, each with a hole of 1 by 1, once in the first, once in the second and once in both. The latitude 13.5 goes through all of them.
    west, east = box('78.001', '13.4995', '78.004', '13.5005'), box('78.006', '13.4995', '78.009', '13.5005'); in_w, in_e = box('78.002', '13.4995', '78.003', '13.5005'), box('78.007', '13.4995', '78.008', '13.5005'); both = lambda a: ground(F(a) / 2) + ground(F(a) / 2, K12); one_ = long_('0.008', 0)
    # The centre: of 3 at 2.5 and 3 at 7.5 with the holes, 1 at 2.5 and 1 at 7.5, taken away.
    for name, o, wide, east_ in (('no hole', [[west], [east]], 6, '78.005'), ('a hole in the second part', [[west], [east, in_e]], 5, F(78) + F(3 * F('2.5') + 2 * F('7.5')) / 5 / 1000), ('a hole in the first part', [[west, in_w], [east]], 5, F(78) + F(2 * F('2.5') + 3 * F('7.5')) / 5 / 1000), ('a hole in each part', [[west, in_w], [east, in_e]], 4, '78.005')):
        case(f'the outline: {name}', river_question([('a', ends)], [(M, rect(78, '13.4995', '78.01', '13.5005'))], o), *streams([(1, F(one_ * wide, 8))], [both(F(wide, 10 ** 6))], east=east_)); case(f'a polygon: {name}', river_question([], [(M, o)]), *streams([], [both(F(wide, 10 ** 6))]))
    lake = rect('78.002', '13.5', '78.004', '13.503'); six = ground('0.000006')
    for n in (3, 4, 6): case(f'a polygon with one part {n} times', river_question([], [(M, lake * n)]), *streams([], [six])); case(f'an outline with one part {n} times', river_question([('a', ends)], [(M, lake)], HERE * n), *streams([(1, one_)], [six]))
    case('a ring that crosses itself', river_question([], [(M, [[ring(('78.002', '13.5'), ('78.004', '13.503'), ('78.004', '13.5'), ('78.002', '13.503'))]])]), *streams([], [six / 2])); case('a ring of a third part crosses itself', river_question([], [(M, rect('78.005', '13.5', '78.006', '13.501') + rect('78.007', '13.5', '78.008', '13.501') + [[ring(('78.002', '13.5'), ('78.004', '13.503'), ('78.004', '13.5'), ('78.002', '13.503'))]])]), *streams([], [six / 2 + ground('0.000002')])); case('three rings in each other', river_question([], [(M, [[lake[0][0], box('78.0025', '13.5005', '78.0035', '13.5025'), box('78.0028', '13.501', '78.0032', '13.502')]])]), *streams([], [ground('0.0000044')]))
    # A triangle of 6 by 6, whose slanting side cuts the polygon: from 2 to 3 above its foot it is 3 wide, and then 3 down to 0.
    case('sides of both cross', river_question([], [(M, rect(78, '13.5', '78.003', '13.504'))], [[ring((78, '13.498'), ('78.006', '13.498'), (78, '13.504'))]]), *streams([], [ground('0.0000075')], east='78.002'))
    # South of the equator the strip from -13.5 on is that of 13.49, and that of 28.6 is in the table of overlaps section 3.
    for y, k, kx, ky in (('-13.5', K12, KX, KY), ('28.6', 1_083_988_314, 97811668, 110829194)): case(f'a polygon at {y}', river_question([], [(M, rect('9.998', y, '10.002', F(y) + F('0.001')))], around(10, y, '0.004', '0.004')), *streams([], [ground('0.000004', k)], east=10, north=y, kx=kx, ky=ky))
    wide = rect('77.1', '12.6', '78.9', '14.4'); case('a line of 1.6 degrees', river_question([('a', level('13.5', '77.2', '78.8'))], [(M, rect('77.2', '13.5', '78.8', '13.51'))], wide), *streams([(1, long_('1.6', 0))], [ground('0.016')], east=78))
    # A long line, of 100 degrees, of which a ten thousandth is in, and one of three known names that differs in the last of 1,000 signs only.
    case('a line of 100 degrees', river_question([('a', level('13.5', 28, 128))]), *streams([(1, F(long_(100, 0), 10_000))])); case('a polygon of 100 degrees', river_question([], [(M, rect(28, '13.5', 128, '13.503'))]), *streams([], [ground('0.00003')]))
    case('a name behind 999 blanks', river_question([(' ' * 999 + 'a', ends), ('a' + '-' * 999, ends), ('b' * 500 + ' ' * 400 + 'c', ends), ('b' * 500 + '_c', ends)]), *streams([(1, 2 * one_), (3, 2 * one_)])); case('a line without a name and without a part', river_question([(M, []), ('a', ends), (M, ends)]), *streams([(2, one_), (1, one_)]))
    case('lines and polygons without a name', river_question([(M, ends)], [(M, lake), ('NA', lake), ('', lake)]), *streams([(1, one_)], [six] * 3))

def many_flows():
    """Lines with many members of each kind, of which the first, a middle one or the last alone is in."""
    global group; group = 'many, section 6'; step = level('13.5', '78.001', '78.002')[0]; far = level(14)[0]; k = 108_263_475
    for j in (0, 17, 39):
        case(f'40 parts, one inside, {j}', river_question([('a', [step if i == j else far for i in range(40)])]), *streams([(1, k)])); case(f'40 rivers, one inside, {j}', river_question([(f'{i:02}', [step if i == j else far]) for i in range(40)]), *streams([(i + 1, k if i == j else 0) for i in range(40)]))
        # 41 corners: all edges run far to the east of the outline, but one, which goes along the latitude 13.5 through it and back again.
        c = [(80, F(14) + F(i, 100)) for i in range(41)]; c[j + 1:j + 1] = [(80, '13.5'), (77, '13.5'), (77, 14)]; case(f'44 corners, one edge inside, {j}', river_question([('a', path(*c))]), *streams([(1, F(long_(3, 0), 300))]))
    # An outline of 40 parts, or with 40 holes, each 0.0001 degree wide and as far from the next one, from 78.001 on: a line and a polygon through all of them, and a line and a polygon in the last one.
    bars = [[box(F('78.001') + F(i, 5000), '13.4995', F('78.001') + F(2 * i + 1, 10 ** 4), '13.5005')] for i in range(40)]; lines = [('a', level('13.5', '78.001', '78.009')), ('b', level('13.5', '78.0088', '78.0089'))]; both = lambda a: ground(F(a) / 2) + ground(F(a) / 2, K12)
    lakes = [(M, rect('78.001', '13.4995', '78.009', '13.5005')), (M, rect('78.0088', '13.4995', '78.0089', '13.5005'))]; one_, all_ = long_('0.0001', 0), long_('0.008', 0)
    case('an outline of 40 parts', river_question(lines, lakes, bars), *streams([(1, F(all_, 2)), (2, one_)], [both('0.000004'), both('0.0000001')], east='78.00495')); block = box('78.001', '13.4995', '78.009', '13.5005')
    case('an outline with 40 holes', river_question(lines, lakes, [[block, *(q[0] for q in bars)]]), *streams([(1, F(all_, 2)), (2, 0)], [both('0.000004'), 0], east='78.00505'))
    case('60 equal lines', river_question([('a', [step])] * 60), *streams([(1, 60 * k)])); case('a line through 40 lines of latitude', river_question([('a', path(*(('78.005', F('13.496') + F(i, 5000)) for i in range(41))))]), *streams([(1, 40 * long_(0, '0.0002'))]))

def faults_6():
    """The ends of each range, two faults in one question, and lines that are no question of section 6."""
    global group; group = 'faults of section 6'; step = level('13.5', '78.001', '78.002'); lake = rect('78.002', '13.5', '78.004', '13.503'); fine = streams([(1, 108_263_475)], [ground('0.000006')]); ask_ = lambda n='a', way=step, m='b', shore=lake, o=HERE: river_question([(n, way)], [(m, shore)], o)
    case('one of each', ask_(), *fine); case('a name of 1,000 signs', ask_('x' * 1000), *fine); case('a name of 1,001 signs', ask_('x' * 1001), SIZE); case('1,001 blanks', ask_(' ' * 1001), SIZE); case('a polygon with a name of 1,000 signs', ask_(m='x' * 1000), *fine); case('a polygon with a name of 1,001 signs', ask_(m='x' * 1001), SIZE)
    for x, y in ((180, 0), (-180, 0), (0, 60), (0, -60)):
        c, d = (deg(x), deg(y)), (deg(x) + (x > 0) - (x < 0), deg(y) + (y > 0) - (y < 0)); case(f'a line to the end, {x} {y}', ask_(way=step + [[c]]), *fine); case(f'a line beyond, {x} {y}', ask_(way=step + [[c, d]]), RANGE); case(f'a polygon to the end, {x} {y}', ask_(shore=lake + [[[c]]]), *fine)
        case(f'a polygon beyond, {x} {y}', ask_(shore=lake + [[[c], [d]]]), RANGE); case(f'the outline beyond, {x} {y}', ask_(o=HERE + [[[d]]]), RANGE)
    many = [('a', step)] * 40; case('the last of 41 lines is beyond', river_question([*many, ('a', [[(0, 61 * D)]])]), RANGE); case('the last of 41 lines has a long name', river_question([*many, ('x' * 1001, [])]), SIZE); case('the last of 41 polygons is beyond', river_question([], [('a', lake)] * 40 + [('a', [[[(181 * D, 0)]]])]), RANGE); case('the last of 41 polygons has a long name', river_question([], [('a', lake)] * 40 + [('x' * 1001, [])]), SIZE)
    S, R, C = [dict(n='x' * 1001), dict(m='x' * 1001)], [dict(way=[[(0, 61 * D)]]), dict(shore=[[[(0, 61 * D)]]]), dict(o=[[[(0, 61 * D)]]])], [dict(o=[])]
    for i, l in enumerate((S, R, C)):
        for r in (S, R, C)[i:]:
            for u in l:
                for z in r:
                    if u is z or not set(u) & set(z): case(f'{list(u)} and {list(z)}, {i}', ask_(**z | u), (SIZE, RANGE, CENTRE)[i])
    for name, o, ok in (('exactly 2 degrees', rect(77, 13, 79, 14), 1), ('a unit more', [[[(77 * D, 13 * D), (79 * D + 1, 13 * D), (79 * D + 1, 14 * D), (77 * D, 14 * D)]]], 0), ('no area', [[ring((78, 13), (79, 14))]], 0)): case(f'the outline: {name}', ask_(o=o), *(streams([(1, 108_263_475)], [ground('0.000006')], east=78) if ok else [CENTRE]))
    q = ask_()
    for name, x in (('6 alone', [6]), ('as section 5', [5, *q[1:]]), ('as section 7', [7, *q[1:]]), ('one more', q + [0]), ('one more M', q + [M])): case(name, x, NOTHING)
    for i in range(1, len(q)): case(f'{i} words', q[:i], NOTHING)
    names_ = [i for i, v in enumerate(q) if v in (97, 98) and q[i - 1] == 1]; assert len(names_) == 2
    for i in range(len(q)): case(f'M at {i}', q[:i] + [M] + q[i + 1:], NOTHING)
    for name, i in (('parts of the outline', 1), ('rings', 2), ('corners', 3), ('lines', 12), ('parts of a line', 15), ('corners of a line', 16), ('polygons', 21), ('parts of a polygon', 24), ('rings of a polygon', 25), ('corners of a polygon', 26)):
        for v in (q[i] - 1, q[i] + 1, -1, 2 ** 64 + q[i]): case(f'{v} as the count of {name}', q[:i] + [v] + q[i + 1:], NOTHING)
    for i in names_:
        for v, ok in ((0, 1), (55295, 1), (55296, 0), (57343, 0), (57344, 1), (1_114_111, 1), (1_114_112, 0), (-1, 0)): case(f'the sign {v} at {i}', q[:i] + [v] + q[i + 1:], *(fine if ok else [NOTHING]))
    for name, l in (('lines', [6, *put(HERE), -1, 0]), ('polygons', [6, *put(HERE), 0, -1]), ('signs of a name', [6, *put(HERE), 1, -1, 0, 0]), ('parts of a line', [6, *put(HERE), 1, M, -1, 0]), ('corners of a line', [6, *put(HERE), 1, M, 1, -1, 0]), ('parts of a polygon', [6, *put(HERE), 0, 1, M, -1])): case(f'-1 {name}', l, NOTHING)

def rivers_by_chance(count, seed):
    """Section 6: corners on a grid that the outline shares, names from a few in several spellings, and a few with a fault."""
    global group; group = 'by chance, section 6'; r = random.Random(seed); pick = r.choice
    for i in range(count):
        s = pick((D // 1000, D // 100, D // 4, 1)); x0, y0 = pick((78, -5, 0)) * D, pick((27 * D // 2, -28 * D, 0)); corner = lambda: (x0 + r.randint(-3, 3) * s, y0 + r.randint(-3, 3) * s)
        def a_ring():
            if r.random() < .5: (a, b), (c, d) = corner(), corner(); return [(a, b), (c, b), (c, d), (a, d)][::pick((1, -1))]
            return [corner() for _ in range(pick((0, 1, 2, 3, 4, 5)))]
        shape = lambda: [[a_ring() for _ in range(pick((1, 1, 1, 2, 3)))] for _ in range(pick((1, 1, 2, 3, 6)))]
        for _ in range(pick((1, 5, 5, 5))):
            o = shape()
            if model.centred(o): break
        name = lambda: pick((M, 'NA', '', 'a', 'A', 'a b', 'A-b', 'b', 'ab', ' a', 'n/a', '\u0917', 'z'))
        q = river_question([(name(), [[corner() for _ in range(pick((0, 1, 2, 2, 3, 5)))] for _ in range(pick((0, 1, 1, 2)))]) for _ in range(r.randint(0, 7))], [(name(), shape() if r.random() < .9 else []) for _ in range(r.randint(0, 3))], o); case(str(i), q, *model.shape_chains(q))
        if i % 5 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, 65, 10 ** 18)); case(f'{i} with a change', q, *model.shape_chains(q))

def text(l): return ' '.join('M' if x is None else str(x) for x in l)
def answers(folder, questions, work):
    file, out = work / 'in', work / 'out'; file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([str(pathlib.Path(folder) / 'shape_chains_2'), file, out], check=True, stdout=subprocess.DEVNULL, timeout=600); return out.read_text().split('\n')[:-1]
def long_and_large():
    """Section 6 where the numbers are far apart, or a rule for few would show. K13 is the area of a square of 10^-5 degree in a strip, in units of cm², and KX that of a degree to the east."""
    global group; group = 'long and large'; k = 108_263_475; step = level('13.5', '78.001', '78.002')
    def one(name, parts, length, o=HERE, **more): case(name, river_question([('a', parts)], o=o), *streams([(1, length)], **more))
    # Open to the east between 13.498 and 13.502 from 78.005 on: 100 - 20 = 80 squares, so the centre is at (100 * 5 - 20 * 7.5) / 80 = 4.375. A line along 78.008 from 13.496 to 13.504 is in for 2 and 2 of its 8 parts.
    c = [[ring((78, '13.495'), ('78.01', '13.495'), ('78.01', '13.498'), ('78.005', '13.498'), ('78.005', '13.502'), ('78.01', '13.502'), ('78.01', '13.505'), (78, '13.505'))]]
    one('both ends are in, the middle is out', path(('78.008', '13.496'), ('78.008', '13.504')), 4 * long_(0, '0.001'), c, east='78.004375')
    one('a hundredth of a degree of a line of 360', level('13.5', -180, 180), F(long_(360, 0), 36_000)); one('a hundred-thousandth of a degree of a line of 360', level('13.5', -180, 180), F(long_(360, 0), 36_000_000), rect(78, '13.499995', '78.00001', '13.500005'), east='78.000005')
    # A line that is 3,001.5 mm long, of which exactly the last third is in: 1,000.5 mm, which goes up. A third with 9 or 15 digits is less, and would go down.
    u = 9_241_343_860; third = [[(78 * D - 2 * u, 27 * D // 2), (78 * D + u, 27 * D // 2)]]; assert long_(F(3 * u, D), 0) == 3_001_500; one('a third is a third', third, 1_000_500)
    one('1,500 parts', step * 1500, 1500 * k); loop = [('78.002', '13.499'), ('78.004', '13.499'), ('78.004', '13.501'), ('78.002', '13.501'), ('78.002', '13.499')]; round_ = 2 * long_('0.002', 0) + 2 * long_(0, '0.002')
    one('a line that ends where it began', path(*loop), round_); one('once round and one side again', path(*loop, loop[1]), round_ + long_('0.002', 0))
    names_ = ['na.', 'Asha River', 'NA', 'Asha Nadi', 'Asha']; case('nadi, river and na.', river_question([(n, step) for n in names_]), *streams([(i, k) for i in (5, 4, 2, 1, 3)]))
    def pond_(name, l, area, o=HERE, **more): case(name, river_question([], [(M, l)], o), *streams([], [area], **more))
    pond_('a pond of half a square metre', rect('78.002', '13.5', '78.00201', '13.500005'), ground(F(5, 10 ** 11)))
    # A slope of 100 stairs of 0.00001 degree: 1 + 2 + ... + 100 = 5,050 squares, with 202 corners.
    t = F(1, 10 ** 5); stairs = [[ring(('78.001', '13.5'), ('78.002', '13.5'), *(c for i in range(100) for c in ((F('78.002') - i * t, F('13.5') + (i + 1) * t), (F('78.002') - (i + 1) * t, F('13.5') + (i + 1) * t))))]]; pond_('a pond of 202 corners', stairs, ground(5050 * t * t))
    # From the equator 50 strips to each side, 1.5 degrees wide. The 50 values of K, by the formula of overlaps section 3, are 61,544,600,156 together.
    lake = rect(78, '-0.5', '79.5', '0.5'); pond_('a lake of 18,463 square km', lake, 2 * ground(F('1.5') * F('0.01'), 61_544_600_156), lake, east='78.75', north=0, kx=111_319_491, ky=110_574_276)

def rivers_again():
    """Section 6 once more: names, repetition, and outlines and polygons of many parts, holes and corners."""
    global group; group = 'rivers again'; k = 108_263_475; step = level('13.5', '78.001', '78.002')
    def one(name, lines, *rivers): case(name, river_question(lines), *streams(rivers))
    one('a line and the same line the other way round', [('a', step), ('b', []), ('A', level('13.5', '78.002', '78.001'))], (1, 2 * k), (2, 0)); one('two lines of a river that nearly meet', [('a', step), ('a', level('13.5', '78.002005', '78.003'))], (1, k + long_('0.000995', 0)))
    one('150 rivers', [(f'{i:03}', step) for i in range(150)], *((i + 1, k) for i in range(150))); one('1,500 lines of one river, of two edges each', [('a', path(('78.001', '13.5'), ('78.002', '13.5'), ('78.001', '13.5')))] * 1500, (1, 3000 * k))
    # Only tab, line feed, carriage return, hyphen and low line are blanks. 0, 11, 12 and 127 are signs like others and stand in the order of their numbers, and so does every sign that is
    # there without a picture. `unnamed` is a name.
    one('signs without a picture, and unnamed', [(n, step) for n in ('ab', 'a\x0bb', 'a\x0cb', 'a b', 'a\x00b', 'a\x7fb', 'unnamed', M)], *((i, k) for i in (5, 2, 3, 4, 1, 6, 7, 8)))
    # A hole from 78.004 to 78.006 that stands out in the south and the north: 10 by 10 less 2 by 20 squares. Within the part its places are in two rings and out, beyond it they are in one and in.
    band = [[box(78, '13.495', '78.01', '13.505'), box('78.004', '13.49', '78.006', '13.51')]]; lake = lambda s, n: (M, rect(78, s, '78.01', n))
    case('a hole whose corners are all outside its part', river_question([('a', level('13.5', 78, '78.01')), ('b', level('13.507', 78, '78.01'))], [lake('13.5', '13.501'), lake('13.507', '13.508')], band), *streams([(1, 8 * k), (2, 2 * k)], [ground('0.000008'), ground('0.000002')]))
    # 100 bars or 100 holes, each 0.00004 degree wide and as far from the next one: from 78.001 to 78.00896. The bars have half of 0.008 by 0.001, with the centre at 78.00498. The holes leave the other half, with the centre at 78.00502.
    bars = [[box(F('78.001') + F(i, 12500), '13.4995', F('78.001') + F(2 * i + 1, 25000), '13.5005')] for i in range(100)]; line = [('a', level('13.5', '78.001', '78.009'))]; pond_ = [(M, rect('78.001', '13.5', '78.009', '13.5005'))]
    case('an outline of 100 parts', river_question(line, pond_, bars), *streams([(1, 4 * k)], [ground('0.000002')], east='78.00498')); case('an outline with 100 holes', river_question(line, pond_, [[box('78.001', '13.4995', '78.009', '13.5005'), *(b[0] for b in bars)]]), *streams([(1, 4 * k)], [ground('0.000002')], east='78.00502'))
    # The outline of the rule with 6,000 corners, of which 5,998 are on its south side. The first 5,000 alone hold no point.
    south = [*((F(78) + F(i, 625_000), '13.495') for i in range(5997)), ('78.01', '13.495')]; case('an outline of 6,000 corners', river_question([('a', step)], o=[[ring(*south, ('78.01', '13.505'), (78, '13.505'))]]), *streams([(1, k)]))
    # 600 stairs of 0.000005 degree: 600 * 601 / 2 = 180,300 squares, with 1,202 corners.
    t = F(1, 2 * 10 ** 5); stairs = [[ring(('78.001', '13.5'), ('78.004', '13.5'), *(c for i in range(600) for c in ((F('78.004') - i * t, F('13.5') + (i + 1) * t), (F('78.004') - (i + 1) * t, F('13.5') + (i + 1) * t))))]]; case('a pond of 1,202 corners', river_question([], [(M, stairs)]), *streams([], [ground(180_300 * t * t)]))
    # At 13.5 a degree to the east has 108,263,474.6446 mm, and 0.000000321 degree further north 108,263,474.49990: a mm less when rounded.
    case('the scale is that of the centre in 10^-9 degree', river_question([('a', step)], o=rect(78, '13.495000321', '78.01', '13.505000321')), *streams([(1, k - 1)], north='13.500000321', kx=108_263_474))

def by_hand_6(): rule_6(); flows(); names(); waters(); rare(); many_flows(); long_and_large(); rivers_again(); faults_6()
def by_hand(): asked.clear(); words(); places(); stamps(); kinds(); steps(); refusals(); rule_5(); scales(); pixels(); faults_5(); many_of_each(); alone(); by_hand_6(); return asked
def all_cases(count=3000, seed=1): by_hand(); by_chance(count, seed); bodies_by_chance(count // 2, seed); rivers_by_chance(count // 2, seed); return asked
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
