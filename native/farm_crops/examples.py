"""The examples of the rule and others for ties, both sides of the limits and every reason: examples.py PROGRAM. They are run and not proved.
Each is a line and the line that is expected, worked out by hand from the words of the rule. model.py has to agree with each."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import answer, flat
E = []
def put(name, q, want): E.append((name, q if isinstance(q, str) else ' '.join(map(str, q)), want if isinstance(want, str) else ' '.join(map(str, want))))
M, T, DAY = -10**18, 10**10, 86_400

# {1 Section 2}  Lengths in units of t, if [u] is not given.
def box(a, b, c, d): return [(a, b), (c, b), (c, d), (a, d)]
def shed(*rings): return [list(rings)]  # one part
def asks(land, *points, t=T, u=T): return [2, t, *flat([[[[(round(x * u), round(y * u)) for x, y in r] for r in p] for p in s] for s in land]), len(points), *(round(v * u) for p in points for v in p)]
A = shed(box(0, 0, 100, 100)); gap = [A, shed(box(102, 0, 200, 100))]
put('2, 1', asks(gap, (101, 50), (100, 50), (50, 50), (101, 100), (101, 100.5), (300, 50)), '0 2 1 1 2 0 0'); put('2, 1, no width', asks(gap, (101, 50), t=0), '0 0')
wide = [A, [[[(102 * T + 1, 0), (200 * T, 0), (200 * T, 100 * T), (102 * T + 1, 100 * T)]]]]; wide[0] = [[[(x * T, y * T) for x, y in A[0][0]]]]
put('2, 2, one unit more', asks(wide, (101 * T, 50 * T), u=1), '0 0'); put('2, 2, at 103', asks([A, shed(box(103, 0, 200, 100))], (101.5, 50)), '0 0')
put('one unit less', [2, T, *flat([wide[0], [[[(102 * T - 1, 0), (200 * T, 0), (200 * T, 100 * T), (102 * T - 1, 100 * T)]]]]), 1, 101 * T, 50 * T], '0 2')
slant = lambda h: [shed([(0, 0), (100, 0), (100, 100)]), shed([(0, h), (100, 100 + h), (0, 100 + h)])]
put('2, 3, h = 4', asks(slant(4), (50, 52)), '0 2'); put('2, 3, h = 5', asks(slant(5), (50, 52.5)), '0 0'); put('2, 3, h = 4 and one unit', [2, T, *flat([[[[(x * T, y * T) for x, y in slant(4)[0][0][0]]]], [[[(0, 4 * T + 1), (100 * T, 104 * T + 1), (0, 104 * T + 1)]]]]), 1, 50 * T, 52 * T], '0 0')
put('2, 4', asks([shed([(0, 0), (20, 0), (20, 15), (10, 5), (0, 15)])], (10, 5), (10, 5.5), (10, 6), (10, 6.5)), '0 1 2 2 0'); put('2, 4, just above', asks([shed([(0, 0), (20, 0), (20, 15), (10, 5), (0, 15)])], (10, 6 + 1e-10)), '0 0')
hole = lambda s: [shed(box(0, 0, 10, 10), box(4, 4, 4 + s, 4 + s))]
put('2, 5, side 2', asks(hole(2), (5, 5)), '0 2'); put('2, 5, side 3', asks(hole(3), (5.5, 5.5), (4.01, 4.01), (4, 5)), '0 0 0 1')
ring = box(0, 0, 10, 10); put('2, 6, one part', asks([shed(ring, ring)], (5, 5), (0, 5)), '0 0 1'); put('2, 6, two parts', asks([[[ring], [ring]]], (5, 5)), '0 1'); put('two watersheds', asks([shed(ring), shed(ring)], (5, 5)), '0 1')
E15 = 10**15; put('2, 7', [2, T, *flat([shed(box(180 * E15 - 100 * T, 0, 180 * E15 - T, 100 * T))]), 1, 180 * E15 - T // 2, 50 * T], '0 0')
put('an area of nothing', asks([shed([(0, 0), (4, 4), (4, 4)])], (2, 2), (4, 4), (2, 3), (5, 5), t=1, u=1), '0 1 1 0 0'); put('three corners alike', asks([shed([(3, 3)] * 3)], (3, 3), (3, 4), t=0, u=1), '0 1 0')
put('the first corner again', asks([shed([*ring, ring[0]])], (5, 5), (11, 5), t=0, u=1), '0 1 0'); put('sides that cross', asks([shed([(0, 0), (10, 10), (10, 0), (0, 10)])], (2, 5), (8, 5), (5, 2), (5, 8), (5, 5), t=0, u=1), '0 1 1 0 0 1')
put('twice around', asks([shed([*box(0, 0, 10, 10), *box(0, 0, 10, 10)])], (5, 5), t=0, u=1), '0 0'); put('a ray through a corner', asks([shed([(0, 0), (5, -5), (10, 0), (5, 5)])], (-1, 0), (1, 0), (11, 0), (-1, 5), t=0, u=1), '0 0 1 0 0')
put('an island in a hole', asks([[[box(0, 0, 30, 30), box(5, 5, 25, 25), box(10, 10, 20, 20)]]], (15, 15), (7, 7), (2, 2), t=0, u=1), '0 1 0 1')
# The gap from 10 to 12 in x ends in one from 10 to 13 in y. There is room for a free square of side 2 above y = 10 only. Lengths are doubled, so t is 2.
twice = lambda land: [[[[(2 * x, 2 * y) for x, y in r] for r in p] for p in s] for s in land]
put('a gap that opens into a wider one', asks(twice([shed(box(0, 0, 10, 10)), shed(box(12, 0, 20, 10)), shed(box(0, 13, 20, 20))]), (22, 18), (22, 20), (22, 22), (22, 25), (22, 26), t=2, u=1), '0 2 2 0 0 1')
put('no point', asks([A]), '0'); put('large and only at the border', asks([shed(ring)], (12, 5), (11, 5), t=100, u=1), '0 0 0'); put('a corner of land on each side', asks([shed([(0, 0), (10, 5), (0, 10)]), shed([(12, 5), (22, 0), (22, 10)])], (11, 5), (11, 9), t=1, u=1), '0 2 0')
# The rule knows no direction: the same with x and y exchanged, and seen in a mirror, has the same answers.
ways = {'mirrored in x': lambda x, y: (-x, y), 'mirrored in y': lambda x, y: (x, -y), 'turned round': lambda x, y: (-x, -y), 'x and y exchanged': lambda x, y: (y, x), 'turned left': lambda x, y: (-y, x), 'turned right': lambda x, y: (y, -x), 'exchanged and turned round': lambda x, y: (-y, -x)}
def turned(q, way):
    q = list(map(int, q.split())); at = 2; new = q[:2]
    def number(): nonlocal at; at += 1; new.append(q[at - 1]); return q[at - 1]
    def corners():
        nonlocal at
        for _ in range(number()): new.extend(way(*q[at:at + 2])); at += 2
    for _ in range(number()):
        for _ in range(number()):
            for _ in range(number()): corners()
    corners(); return new
for name, q, want in [e for e in E if e[0] != '2, 7']:
    for how, way in ways.items(): put(f'{name}, {how}', turned(q, way), want)
# Longer lists. Fifty boxes in a row, with gaps of 2, 3 and 2 and so on: gap k is behind box k. Twenty boxes one in the other, as rings of one part and as parts.
row = []; x = 0; middles = []; closed = []
for i in range(50): row.append(shed(box(x, 0, x + 10, 10))); wide_ = 2 + i % 2; middles += [(x + 5, 5), (x + 10 + wide_ / 2, 5)]; closed += [1, 0 if i == 49 else 2 - 2 * (i % 2)]; x += 10 + wide_
put('fifty watersheds', asks(row, *middles), [0, *closed]); put('fifty parts', asks([[p for s in row for p in s]], *middles), [0, *closed])
nest = [box(5 * i, 5 * i, 300 - 5 * i, 300 - 5 * i) for i in range(20)]; inner = [(5 * i + 2.5, 150) for i in range(20)]; put('twenty rings', asks([shed(*nest)], *inner, (150, 150), (95, 150)), [0, *([1, 0] * 10), 0, 1]); put('twenty parts, one in the other', asks([[[r] for r in nest]], *inner, (150, 150)), [0] + [1] * 21)
comb = [(0, 0), (90, 0)] + [c for i in reversed(range(30)) for c in ((3 * i + 1, 1), (3 * i + 1, 11), (3 * i, 11), (3 * i, 1))]; put('a ring of 122 corners', asks([shed(comb)], *(p for i in range(29) for p in ((3 * i + 2, 5), (3 * i + 2, 12), (3 * i + 0.5, 5)))), [0] + [2, 0, 1] * 29)
S1 = flat([shed([(0, 0), (1, 0), (0, 1)])]); put('width -1', [2, -1, *S1, 0], '21'); put('width 10^12', [2, 10**12, *S1, 0], '0'); put('width 10^12 + 1', [2, 10**12 + 1, *S1, 0], '21'); put('no watershed', '2 0 0 0', '22'); put('no watershed, with a wrong point', f'2 0 0 1 {10**20} 0', '22'); put('width before empty', '2 -1 0 0', '21')
put('no part', '2 0 1 0 0', '23'); put('no ring', '2 0 1 1 0 0', '23'); put('two corners', '2 0 1 1 1 2 0 0 5 5 0', '23'); put('a second watershed without a part', [2, 0, 2, *S1[1:], 0, 0], '23'); put('shape before corner', f'2 0 1 1 1 2 0 0 {10**20} 0 0', '23')
for name, x, y, want in (('east', 180 * E15, 0, '0 0'), ('east and more', 180 * E15 + 1, 0, 25), ('west', -180 * E15, 0, '0 0'), ('west and more', -180 * E15 - 1, 0, 25), ('north', 0, 90 * E15, '0 0'), ('north and more', 0, 90 * E15 + 1, 25), ('south', 0, -90 * E15, '0 0'), ('south and more', 0, -90 * E15 - 1, 25)):
    put('a point, ' + name, [2, 0, *S1, 1, x, y], str(want)); put('a corner, ' + name, [2, 0, 1, 1, 1, 3, 0, 0, 0, 0, x, y, 0], '0' if want == '0 0' else '24')
put('corner before point', [2, 0, 1, 1, 1, 3, 0, 0, 0, 0, 10**18, 0, 1, 10**18, 0], '24'); put('half a corner', '2 0 1 1 1 3 0 0 0 0 1.5 0 0', '24'); put('half a point', [2, 0, *S1, 1, '0.5', 0], '25'); put('half a width', ['2', '0.5', *S1, 0], '21'); put('half a count', '2 0 1 1 1 3 0 0 0 0 1 1 0.5', '2'); put('a count below 0', '2 0 1 1 1 -3 0', '2'); put('watersheds below 0', '2 0 -1 0', '2')
put('a point too few', [2, 0, *S1, 2, 0, 0], '2'); put('a number too many', [2, 0, *S1, 0, 5], '2'); put('no number of points', [2, 0, *S1], '2')

# {1 Section 3}
R = [(5, 1, 100, 8, 50), (5, 1, 200, 6, 40), (5, 1, 200, 7, 30), (5, 1, 200, 7, 30), (5, 1, M, 9, 90), (6, 1, M, M, 10), (6, 1, M, 5, 1), (6, 0, 300, 9, 20), (0, 1, 1, 1, 1), (0, 1, 2, 1, 1)]
def farms(cut, one, r): return [3, cut, one, len(r), *(v for x in r for v in x)]
def kept(n, places, *more): return [0, *(int(i in places) for i in range(1, n + 1)), *more]
put('3, 1', farms(1, 0, R), kept(10, (3, 7), 2, 2)); put('3, 2', farms(0, 0, R), kept(10, (3, 8), 2, 2)); put('3, 3', farms(1, 1, R), kept(10, (3, 7, 10), 3, 0)); put('3, 4', farms(1, 0, []), '0 0 0')
put('3, 5, cut', farms(1, 0, R + [(0, 0, 5, 1, 1)]), kept(11, (3, 7), 2, 2)); put('3, 5', farms(0, 0, R + [(0, 0, 5, 1, 1)]), kept(11, (3, 8), 2, 3)); put('3, 6', farms(0, 0, [(8, 1, 50, 5, 3), (8, 1, 50, 5, 4)]), kept(2, (2,), 1, 0)); put('3, 7', farms(0, 0, [(8, 2, 50, 5, 3)]), '32')
put('all alike', farms(0, 0, [(8, 1, M, M, M)] * 3), kept(3, (1,), 1, 0)); put('missing after the smallest', farms(0, 0, [(8, 1, M, 9, 9), (8, 1, -10**12, 0, 0)]), kept(2, (2,), 1, 0)); put('missing area after 0', farms(0, 0, [(8, 1, 1, 1, M), (8, 1, 1, 1, 0)]), kept(2, (2,), 1, 0)); put('missing sure after 0', farms(0, 0, [(8, 1, 1, M, 9), (8, 1, 1, 0, 0)]), kept(2, (2,), 1, 0))
put('newer and less sure', farms(0, 0, [(8, 1, 2, 0, 0), (8, 1, 1, 9, 9)]), kept(2, (1,), 1, 0)); put('sure before area', farms(0, 0, [(8, 1, 2, 1, 5), (8, 1, 2, 2, 0)]), kept(2, (2,), 1, 0)); put('one is cut off, so one is left', farms(1, 0, [(8, 1, 1, 1, 1), (8, 0, 9, 1, 1)]), kept(2, (1,), 0, 0)); put('farms among others', farms(0, 0, [(1, 1, 1, 1, 1), (2, 1, 1, 1, 1), (1, 1, 2, 1, 1), (3, 1, 1, 1, 1), (2, 1, 0, 1, 1)]), kept(5, (2, 3, 4), 2, 0))
put('sixty records', farms(0, 0, [(i % 20 + 1, 1, 7, i // 20, 0) for i in range(60)]), kept(60, range(41, 61), 20, 0)); put('sixty records, the first best', farms(0, 0, [(i % 20 + 1, 1, 7, 7, 9 - i // 20) for i in range(60)]), kept(60, range(1, 21), 20, 0)); put('sixty records of one farm', farms(0, 1, [(0, 1, 7, 7, 7)] * 60), kept(60, (1,), 1, 0)); put('sixty records without a number', farms(0, 0, [(0, 1, 7, 7, 7)] * 60), kept(60, (), 0, 60)); put('sixty farms', farms(1, 0, [(i, 1, M, M, M) for i in range(1, 61)]), kept(60, range(1, 61), 0, 0))
one = lambda **k: farms(0, 0, [tuple(({'farm': 5, 'inside': 1, 'when': 0, 'sure': 0, 'area': 0} | k).values())])
for k, low, high, why in (('farm', 0, 10**9, 31), ('inside', 0, 1, 32), ('when', -10**12, 10**12, 33), ('sure', 0, 10**18, 33), ('area', 0, 10**18, 33)):
    for v in (low, high): put(f'{k} is {v}', one(**{k: v}), '0 0 0 1' if k == 'farm' and v == 0 else '0 1 0 0')
    for v in (low - 1, high + 1): put(f'{k} is {v}', one(**{k: v}), str(why))
    put(f'{k} is missing', one(**{k: M}), '0 1 0 0' if why == 33 else str(why)); put(f'{k} is almost missing', one(**{k: M + 1}), str(why)); put(f'{k} is no whole number', one(**{k: '0.5'}), str(why))
put('farm before inside, of two records', farms(0, 0, [(5, 2, 0, 0, 0), (-1, 1, 0, 0, 0)]), '31'); put('inside before value, of two records', farms(0, 0, [(5, 1, 0, -1, 0), (5, 2, 0, 0, 0)]), '32'); put('a wrong value that is cut off', farms(1, 0, [(5, 0, 0, -1, 0)]), '33'); put('a wrong value without a farm', farms(1, 0, [(0, 1, 0, 0, -1)]), '33')
put('cut is 2', farms(2, 0, []), '2'); put('blank is 2', farms(0, 2, []), '2'); put('a record too few', '3 0 0 1', '2'); put('a record too many', '3 0 0 0 5 1 0 0 0', '2'); put('fewer than no record', '3 0 0 -1', '2'); put('half of a record', '3 0 0 1 5 1 0', '2')

# {1 Section 4}
B18, B19, B20, B21 = (d * DAY for d in (17_713, 18_078, 18_444, 18_809))
def year(a, b, shift=0): return [4, a, b, shift]
put('4, 1', year(18_082 * DAY, 18_201 * DAY), '0 1 2019 10281600'); put('4, 2', year(B20 - 30 * DAY, B20 + 30 * DAY), '0 1 2019 2592000'); put('4, 2, one more', year(B20 - 30 * DAY, B20 + 30 * DAY + 1), '0 1 2020 2592001'); put('4, 3', year(B18, B21), '0 1 2019 31622400')
put('4, 4', year(1_561_939_199, 1_561_939_200), '0 1 2018 1'); put('4, 4, next', year(1_561_939_200, 1_561_939_201), '0 1 2019 1'); put('4, 5', year(1_561_919_400, 1_561_919_401), '0 1 2018 1'); put('4, 5, in India', year(1_561_919_400, 1_561_919_401, 19_800), '0 1 2019 1'); put('4, 5, a second before', year(1_561_919_399, 1_561_919_400, 19_800), '0 1 2018 1')
put('4, 6', year(5, 5), '0 0'); put('end before start', year(6, 5), '0 0'); put('4, 7', year(-2_208_988_800, -2_208_902_400), '0 1 1899 86400'); put('4, 8', year(M, 5), '41')
put('behind UTC', year(1_561_939_200, 1_561_939_201, -1), '0 1 2018 1'); put('two whole years of 365 days', year(B20, B20 + 731 * DAY), '0 1 2020 31536000'); put('the last year', year(4_102_444_798, 4_102_444_799), '0 1 2099 1')
# 1 July 1900 is day -25,386, since 1900 has no 29 February: 181 days after day -25,567. 1 July 2000 is day 11,139: 182 days after day 10,957.
put('1900 is no leap year', year(-25_386 * DAY - 1, -25_386 * DAY + 1), '0 1 1899 1'); put('1900, from then on', year(-25_386 * DAY, -25_386 * DAY + 1), '0 1 1900 1'); put('2000 is a leap year', year(11_139 * DAY, 11_139 * DAY + 1), '0 1 2000 1'); put('2000, a second before', year(11_139 * DAY - 1, 11_139 * DAY), '0 1 1999 1'); put('all years', year(-2_208_988_800, 4_102_444_799), '0 1 1903 31622400')
for v, good in ((-2_208_988_800, 1), (-2_208_988_801, 0), (4_102_444_799, 1), (4_102_444_800, 0)): put(f'start is {v}', year(v, -2_208_988_800), '0 0' if good else '41'); put(f'end is {v}', year(4_102_444_799, v), '0 0' if good else '41')
for v, good in ((-50_400, 1), (-50_401, 0), (50_400, 1), (50_401, 0)): put(f'shift is {v}', year(5, 5, v), '0 0' if good else '42'); put(f'shift is {v} for crops', [5, v, 0, 0], '0' if good else '51')
put('time before shift', year(M, 5, 10**6), '41'); put('no whole start', '4 1.5 2 0', '41'); put('no whole shift', '4 1 2 5h', '42'); put('a word too few', '4 1 2', '2'); put('a word too many', '4 1 2 0 0', '2')

# {1 Section 5}
def crops(first, *l, shift=0): return [5, shift, first, len(l), *(v for p in l for v in p)]
def p(a, long, s1, farm=7, c1=1): return (farm, a, a + long, c1, 0, 0, s1, 0, 0)
rice, nut = (7, 18_082 * DAY, 18_201 * DAY, 1, 0, 0, 95 * 10**16, 0, 0), (7, 18_231 * DAY, 18_357 * DAY, 2, 1, 0, 40 * 10**16, 30 * 10**16, 0)
put('5, 1, long', crops(0, rice, nut), [0, 7, 2019, 2, 2, 1, 0, 40 * 10**16, 30 * 10**16, 0, 18_231, 18_357, 10_886_400, 2]); put('5, 1, sure', crops(1, rice, nut), [0, 7, 2019, 1, 1, 0, 0, 95 * 10**16, 0, 0, 18_082, 18_201, 10_281_600, 2])
B = B19; line = lambda place, s1, part, n, last=18_078, first=18_078, farm=7, y=2019: [farm, y, place, 1, 0, 0, s1, 0, 0, first, last, part, n]
ties = p(B + 50, 100, M), p(B + 50, 100, 5), p(B + 40, 100, 5), p(B + 40, 100, 5), p(B, 99, 9)
put('5, 2, long', crops(0, *ties), [0, *line(3, 5, 100, 5)]); put('5, 2, sure', crops(1, *ties), [0, *line(5, 9, 99, 5)]); put('5, 3', crops(0, p(B + 50, 100, M), p(B + 40, 100, M)), [0, *line(2, M, 100, 2)])
put('5, 4', crops(0, p(B, 100, 5, c1=0), p(B, 0, 5), p(B, 100, 5, farm=0)), '0'); put('5, 5', crops(0, p(B20, 100, 5, farm=8), p(B21, 100, 5), p(B20, 100, 5)), [0, *line(3, 5, 100, 1, 18_444, 18_444, 7, 2020), *line(2, 5, 100, 1, 18_809, 18_809, 7, 2021), *line(1, 5, 100, 1, 18_444, 18_444, 8, 2020)])
put('5, 6, overlap', crops(1, p(B, 100, 5), p(B, 200, 5)), [0, *line(2, 5, 200, 2)]); put('5, 6, start and place', crops(1, p(B + 50, 100, 5), p(B + 40, 100, 5), p(B + 40, 100, 5)), [0, *line(2, 5, 100, 3)])
for first in (0, 1): put(f'5, 7, {first}', crops(first, p(B, 200, 5), p(B - 100, 300, 5)), [0, *line(2, 5, 200, 2, first=18_077)])
# 300 days, of which the last 160 are in 2019, lose to 170 days from its start on: day 18,078 to day 18,248.
D_ = 86_400; far, inner = p(B - 140 * D_, 300 * D_, 5), p(B, 170 * D_, 5)
for first in (0, 1): put(f'longer, but less of it in the year, {first}', crops(first, far, inner), [0, *line(2, 5, 170 * D_, 2, last=18_248, first=18_078)]); put(f'less of it in the year, the other way round, {first}', crops(first, inner, far), [0, *line(1, 5, 170 * D_, 2, last=18_248, first=18_078)])
put('5, 8, time', crops(0, p(B, 100, 5), (0, B, M, 1, 0, 0, 5, 0, 0)), '53'); put('5, 8, crop', crops(0, p(B, 100, 5), (0, B, B + 1, M, 0, 0, 5, 0, 0)), '54')
put('missing after 0', crops(1, p(B, 100, M), p(B, 100, 0)), [0, *line(2, 0, 100, 2)]); put('no prediction', crops(0), '0'); put('the last day in India', crops(0, p(B - 19_800, DAY, 5), shift=19_800), [0, *line(1, 5, DAY, 1, 18_079)]); put('the last day, a second less', crops(0, p(B - 19_800, DAY - 1, 5), shift=19_800), [0, *line(1, 5, DAY - 1, 1)])
put('days before 1970', crops(0, p(-1, 1, 5)), [0, *line(1, 5, 1, 1, 0, -1, y=1969)]); put('the largest farm and all numbers', crops(0, (10**9, B, B + 1, 10**9, 10**9 - 1, 3, 10**18, M, 4)), [0, 10**9, 2019, 1, 10**9, 10**9 - 1, 3, 10**18, M, 4, 18_078, 18_078, 1, 1]); put('1899 and 2099', crops(0, p(4_102_444_798, 1, 5), p(-2_208_988_800, 1, 5)), [0, *line(2, 5, 1, 1, -25_567, -25_567, y=1899), *line(1, 5, 1, 1, 47_481, 47_481, y=2099)])
put('not usable is not counted', crops(0, p(B, 100, 5), p(B, 500, 5, c1=0), p(B + 9, 0, 9), p(B, 500, 5, farm=9)), [0, *line(1, 5, 100, 1), *line(4, 5, 500, 1, farm=9)])
put('sixty predictions for one year', crops(0, *(p(B, 100 + i, 5) for i in range(60))), [0, *line(60, 5, 159, 60)]); put('sixty predictions, the first best', crops(1, *(p(B, 100, 60 - i) for i in range(60))), [0, *line(1, 60, 100, 60)]); put('sixty predictions alike', crops(0, *[p(B, 100, 5)] * 60), [0, *line(1, 5, 100, 60)])
put('sixty farms, the last first', crops(0, *(p(B, 100, 5, farm=60 - i) for i in range(60))), [0, *(v for i in range(60) for v in line(60 - i, 5, 100, 1, farm=i + 1))])
july = lambda y: 365 * (y - 1970) + (y - 1969) // 4 + 181 + (y % 4 == 0)  # from 1901 to 2099, where every fourth year is a leap year
put('a farm in 199 years', crops(0, *(p(july(y) * DAY, 1, 5) for y in range(2099, 1900, -1))), [0, *(v for y in range(1901, 2100) for v in line(2100 - y, 5, 1, 1, july(y), july(y), y=y))])
for y in range(1901, 2100): put(f'crop year {y}', year(july(y) * DAY - 2, july(y) * DAY + 1), f'0 1 {y - 1} 2'); put(f'crop year {y}, from 1 July', year(july(y) * DAY - 1, july(y) * DAY + 2), f'0 1 {y} 2')
for i, name, low, high, why in ((0, 'farm', 0, 10**9, 52), (1, 'start', -2_208_988_800, 4_102_444_799, 53), (2, 'end', -2_208_988_800, 4_102_444_799, 53), *((j, f'c{j - 2}', 0, 10**9, 54) for j in (3, 4, 5)), *((j, f's{j - 5}', 0, 10**18, 55) for j in (6, 7, 8))):
    set_ = lambda v: crops(0, tuple(v if j == i else w for j, w in enumerate((0, 0, 0, 0, 0, 0, 0, 0, 0))))
    for v in (low, high): put(f'{name} is {v}', set_(v), '0')
    for v in (low - 1, high + 1, 'x'): put(f'{name} is {v}', set_(v), str(why))
    put(f'{name} is missing', set_(M), '0' if why == 55 else str(why))
z = lambda **k: tuple(({'f': 0, 'a': 0, 'b': 0, 'c': 0, 'd': 0, 'e': 0, 's': 0, 't': 0, 'u': 0} | k).values())
put('shift before farm', crops(0, z(f=-1), shift=10**6), '51'); put('farm before time, of two', crops(0, z(a=M), z(f=-1)), '52'); put('time before crop, of two', crops(0, z(c=-1), z(b=M)), '53'); put('crop before sure, of two', crops(0, z(s=-1), z(e=-1)), '54')
put('first is 2', '5 0 2 0', '2'); put('a prediction too few', '5 0 0 1', '2'); put('a number too many for crops', '5 0 0 0 1', '2'); put('fewer than none', '5 0 0 -1', '2')

# {1 Section 6}
def series(first, covers): n = len(covers); return [0, n, *(v for i, y in enumerate(covers) for v in (first + 364 * i, first + 364 * i + 364, y)), first + 364 * n, *(first + 14 * i for i in range(26 * n + 1 if n else 0))]
put('6, 1', '6 17348 20634', series(17_348, range(2017, 2026))); put('6, 2, one window', '6 17348 17712', series(17_348, [2017])); put('6, 2, none', '6 17348 17711', '0 0 17348'); put('6, 3', '6 17532 18260', series(17_532, [2018, 2018])); put('6, 3, a day less', '6 17532 18259', series(17_532, [2018]))
put('last before first', '6 100 99', '0 0 100'); put('the same day', '6 100 100', '0 0 100'); put('from 31 December 1999', '6 10956 11320', series(10_956, [1999])); put('from 1 January 2000', '6 10957 11321', series(10_957, [2000])); put('from 31 December 2000', '6 11322 11686', series(11_322, [2000])); put('from 1 January 2001', '6 11323 11687', series(11_323, [2001]))
put('from 31 December 1900', '6 -25203 -24839', series(-25_203, [1900])); put('from 1 January 1901', '6 -25202 -24838', series(-25_202, [1901]))
# From 1900 to 2099: window k begins 364 k days after 1 January 1900. 1 January is 181 days before 1 July, or 182.
new_year = lambda y: -25_567 if y == 1900 else july(y) - 181 - (y % 4 == 0); put('200 windows', '6 -25567 47481', series(-25_567, [max(y for y in range(1900, 2100) if new_year(y) <= -25_567 + 364 * k) for k in range(200)]))
for y in range(1901, 2099): d = new_year(y); put(f'from 1 January {y}', ['6', d, d + 364], series(d, [y])); put(f'from 31 December {y - 1}', ['6', d - 1, d + 363], series(d - 1, [y - 1]))
for v, good in ((-25_567, 1), (-25_568, 0), (47_481, 1), (47_482, 0)): put(f'first is {v}', ['6', v, -25_567], f'0 0 {v}' if good else '61'); put(f'last is {v}', ['6', 47_481, v], '0 0 47481' if good else '61')
put('a word for a day', '6 0 June', '61'); put('one day', '6 0', '2'); put('three days', '6 0 0 0', '2')

# {1 Lines and words}
put('nothing', '', '2'); put('no section 1', '1 0', '2'); put('no section 7', '7', '2'); put('no whole section', '6.0 1 2', '2'); put('blanks', '  6\t100  99 ', '0 0 100'); put('zeros in front', '06 0100 -00', '0 0 100'); put('a plus', '6 +1 0', '61'); put('a minus alone', '6 - 0', '61'); put('two of them', '6 --1 0', '61'); put('two in one word', '6 1-1 0', '61')

# The only wrong thing is the last of sixty. The good list is asked first, so nothing else in it is wrong.
def last_of(good, bad, n=60): return [good] * (n - 1) + [bad]
def spoiled(name, ask, good, answer_, *bads):
    put(f'sixty good ones, {name}', ask([good] * 60), answer_)
    for bad, why in bads: put(f'the last of sixty, {name} {why}', ask(last_of(good, bad)), str(why))
far = (180 * E15 + 1, 0); near = (0, 0); tri = [near, (T, 0), (0, T)]; outer = [near, (T, 0), far]; two = tri[:2]; sheds = lambda l: [2, T, *flat(l), 0]
spoiled('corners', lambda l: sheds([[[l]]]), near, '0', (far, 24)); spoiled('rings', lambda l: sheds([[l]]), tri, '0', (two, 23), (outer, 24)); spoiled('parts', lambda l: sheds([l]), [tri], '0', ([], 23), ([two], 23), ([outer], 24)); spoiled('watersheds', sheds, [[tri]], '0', ([], 23), ([[two]], 23), ([[outer]], 24))
spoiled('points', lambda l: [2, T, *flat([[[tri]]]), len(l), *(v for p in l for v in p)], (10 * T, 10 * T), [0] * 61, (far, 25))
spoiled('records', lambda l: farms(0, 0, l), (5, 1, 1, 1, 1), kept(60, (1,), 1, 0), ((-1, 1, 1, 1, 1), 31), ((5, 2, 1, 1, 1), 32), ((5, 1, 10**12 + 1, 1, 1), 33), ((5, 1, 1, -1, 1), 33), ((5, 1, 1, 1, -1), 33))
spoiled('predictions', lambda l: crops(0, *l), z(), '0', *((z(**{k: v}), why) for k, v, why in (('f', -1, 52), ('a', M, 53), ('b', M, 53), ('c', -1, 54), ('d', -1, 54), ('e', -1, 54), ('s', -1, 55), ('t', -1, 55), ('u', -1, 55))))
# Each two reasons of a section at once: the smaller one is given. They are in one item, or in two, in both orders.
def pairs(name, base, bad, ask):
    for a in bad:
        for b in bad:
            if a[0] < b[0]:
                put(f'{name}, {a[0]} and {b[0]} in one', ask([tuple(y if y != g else x for g, x, y in zip(base, a[1], b[1]))]), str(a[0]))
                put(f'{name}, {a[0]} in front of {b[0]}', ask([a[1], base, b[1]]), str(a[0])); put(f'{name}, {a[0]} behind {b[0]}', ask([b[1], base, a[1]]), str(a[0]))
pairs('records', (5, 1, 1, 1, 1), [(31, (-1, 1, 1, 1, 1)), (31, (10**9 + 1, 1, 1, 1, 1)), (32, (5, 2, 1, 1, 1)), (33, (5, 1, 10**12 + 1, 1, 1)), (33, (5, 1, 1, -1, 1)), (33, (5, 1, 1, 1, -1))], lambda l: farms(0, 0, l))
pairs('predictions', z(), [(52, z(f=-1)), (53, z(a=M)), (53, z(b=M)), (54, z(c=-1)), (54, z(d=-1)), (54, z(e=-1)), (55, z(s=-1)), (55, z(t=-1)), (55, z(u=-1))], lambda l: crops(0, *l))
for name, one in (('farm', z(f=-1)), ('time', z(b=M)), ('crop', z(d=-1)), ('sure', z(t=-1))): put(f'shift before {name}', crops(0, one, shift=50_401), '51')
def wrong_land(*why): return [2, -1 if 21 in why else 0, *flat([] if 22 in why else [[[tri] + ([two] if 23 in why else []) + ([outer] if 24 in why else [])]]), 1, *(far if 25 in why else near)]
for a in range(21, 26):
    for b in range(a + 1, 26):
        if (a, b) not in ((22, 23), (22, 24)): put(f'points, {a} and {b}', wrong_land(a, b), str(a))  # without a watershed there is no corner
put('time and shift', year(4_102_444_800, 5, 50_401), '41')
# The first crop decides: a second or a third one alone is no crop, and does not count.
for c2, c3 in ((2, 0), (0, 3), (2, 3)):
    alone = (7, B, B + 100, 0, c2, c3, 5, 5, 5)
    for first in (0, 1): put(f'no first crop, but {c2} and {c3}', crops(first, alone), '0'); put(f'no first crop, but {c2} and {c3}, beside a crop', crops(first, alone, p(B, 50, 4)), [0, *line(2, 4, 50, 1)])
# A square may stick out of the map. The land ends one [T] in front of its edge, and a point half way is outside, though 2 T of the map are not free there.
edge_, top = 180 * E15, 90 * E15
for name, land, x, y in (('west', box(T - edge_, 0, 100 * T - edge_, 100 * T), T // 2 - edge_, 50 * T), ('north', box(0, top - 100 * T, 100 * T, top - T), 50 * T, top - T // 2), ('south', box(0, T - top, 100 * T, 100 * T - top), 50 * T, T // 2 - top),
    ('at the west end', box(T - edge_, 0, 100 * T - edge_, 100 * T), -edge_, 50 * T), ('at the east end', box(edge_ - 100 * T, 0, edge_ - T, 100 * T), edge_, 50 * T), ('at the north end', box(0, top - 100 * T, 100 * T, top - T), 50 * T, top), ('at the south end', box(0, T - top, 100 * T, 100 * T - top), 50 * T, -top)):
    put(f'beside the edge of the map, {name}', [2, T, *flat([shed(land)]), 1, x, y], '0 0')
put('a gap up to the edge of the map', [2, T, *flat([shed(box(0, top - 100 * T, 10 * T, top)), shed(box(11 * T, top - 100 * T, 20 * T, top))]), 3, *(v for y in (top - 50 * T, top - T, top) for v in (10 * T + T // 2, y))], '0 2 2 2')
# A missing number comes after every number, also after 0 and after those below 0.
for i, v in ((2, 0), (2, -5), (2, -10**12), (3, 0), (4, 0)):
    has, not_ = [5, 1, 1, 1, 1], [5, 1, 1, 1, 1]; has[i], not_[i] = v, M
    put(f'missing and {v} at {i}', farms(0, 0, [not_, has]), kept(2, (2,), 1, 0)); put(f'{v} and missing at {i}', farms(0, 0, [has, not_]), kept(2, (1,), 1, 0))
put('times below 0', farms(0, 0, [(5, 1, -6, 1, 1), (5, 1, -5, 1, 1), (5, 1, -7, 1, 1)]), kept(3, (2,), 1, 0))
for first in (0, 1): put(f'missing and 0, {first}', crops(first, p(B, 100, M), p(B, 100, 0)), [0, *line(2, 0, 100, 2)]); put(f'0 and missing, {first}', crops(first, p(B, 100, 0), p(B, 100, M)), [0, *line(1, 0, 100, 2)])
def check(run):
    with tempfile.TemporaryDirectory(prefix='farm-crops-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(q + '\n' for _, q, _ in E)); subprocess.run([run, a, b], check=True, capture_output=True); got = b.read_text().split('\n')
    bad = int(len(got) != len(E) + 1)
    if bad: print('lines', len(got), len(E))
    for (name, q, want), g in zip(E, got):
        by_model = answer(q)
        if g != want or by_model != want: bad += 1; print(f'{name}: {q[:200]}\n   program {g[:200]}\n   model   {by_model[:200]}\n   wanted  {want[:200]}')
    print(f'examples: {len(E)} lines, {bad} wrong'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
