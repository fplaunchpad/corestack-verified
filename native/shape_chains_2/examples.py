"""The examples of the rule and others at the ends of each range, with answers worked out by hand from the words, and questions made by chance with the answers of model.py.
examples.py FOLDER [COUNT SEED] runs them all with the program shape_chains_2 in FOLDER. Each stands as [case(name, question, answer)]; M is missing. No answer of [words],
[places], [stamps], [kinds], [steps], [refusals], [rule_5], [scales], [pixels], [faults_5] and [many_of_each] is taken from model.py: each step of the rule has one there in which it shows when the step is left out."""
import pathlib, random, subprocess, sys, tempfile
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
            o = [[a_ring() for _ in range(pick((1, 1, 1, 2, 3)))] for _ in range(pick((1, 1, 1, 2)))]
            if model.centred(o): break
        def a_map():
            rows, cols = r.randint(0, 5), r.randint(0, 5); step = lambda: min(D, pick((s, s, 2 * s, s // 2 or 1, 3 * s))); v = lambda: pick((M, 0, r.randint(-9, 9), r.randint(1, 5)))
            return [x0 + r.randint(-8, 2) * s // 2, y0 + r.randint(-2, 8) * s // 2, step(), step(), rows, *(x for _ in range(rows) for x in (cols, *(v() for _ in range(cols))))]
        maps = a_map(), a_map(); a = model.shape_chains(pond(o)); a = a[7] if len(a) > 1 else 0
        q = pond(o, *maps, pick((0, 1, 10_826, r.randint(0, 50_000), r.randint(0, 10 ** 6))), min(10 ** 17, max(0, pick((9_000_000, 10 ** 17, 0, a, a + 1, a - 1)))), pick((0, 0, 1))); case(str(i), q, *model.shape_chains(q))
        if i % 5 == 0: q[r.randrange(len(q))] = pick((M, -1, 0, 1, 2, 65, 10 ** 18)); case(f'{i} with a change', q, *model.shape_chains(q))

def text(l): return ' '.join('M' if x is None else str(x) for x in l)
def answers(folder, questions, work):
    file, out = work / 'in', work / 'out'; file.write_text(''.join(text(q) + '\n' for q in questions)); subprocess.run([str(pathlib.Path(folder) / 'shape_chains_2'), file, out], check=True, stdout=subprocess.DEVNULL); return out.read_text().split('\n')[:-1]
def by_hand(): asked.clear(); words(); places(); stamps(); kinds(); steps(); refusals(); rule_5(); scales(); pixels(); faults_5(); many_of_each(); return asked
def all_cases(count=3000, seed=1): by_hand(); by_chance(count, seed); bodies_by_chance(count // 2, seed); return asked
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
