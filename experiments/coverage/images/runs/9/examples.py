"""The examples of rule 9. The answers were worked out by hand from the words first, but for the values of tanh and of the gamma distribution."""
import sys, pathlib
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
from rule import *
runs = bad = 0
def same(name, got, want):
    global runs, bad; runs += 1
    if got != want: bad += 1; print('DIFFERENT', name, got, 'expected', want)
def refused(name, word, f):
    try: got = f()
    except Refused as x: got = str(x)
    same(name, got, word)
W = ('one', 0, 16); P = [([], [], [], M)]; Q16 = [([16], [], [], M)]
im = lambda *v: [(i, 1, (), p, q) for i, (p, q) in enumerate(v)]
f = lambda images, what='median', s=P, w=W, **k: figures(w, s, images, what, **k)[0]
half, third = (3, 1), (2, 1)
# A series
same('1', f(im(half, third)), (416667, 0, 2, 2)); same('1 rounded once', f(im(half, third), a=1), (0, 0, 2, 2)); same('1 rounded twice', nearest(F(nearest(F(1, 2)) + nearest(F(1, 3)), 2)), 1)
same('2', f(im(half, half, (1, 1)), 'mean', a=1), (0, 0, 3, 3)); same('2 rounded twice', nearest(F(1 + 1 + 0, 3)), 1); same('2 fine', f(im(half, half, (1, 1)), 'mean'), (333333, 0, 3, 3))
same('3', f(im(half, (M, 1), (-1, 3), (0, 0), third)), (416667, 0, 5, 2)); same('3 zero', f(im(half, (M, 1), (-1, 3), (0, 0), third), zero='zero'), (333333, 0, 5, 3))
same('3 clouds', f([(0, 1, (0,), 3, 1), (1, 1, (16,), 2, 1), (2, 1, (M,), 2, 1), (3, 1, (8,), 1, 1)], s=Q16), (250000, 0, 4, 2))
same('3 none', f([]), (M, 1, 0, 0)); same('3 all missing', f(im((M, 1), (1, -1))), (M, 2, 2, 0))
same('3 windows', figures(('steps', 0, 32, 16, 16, 'cut'), P, [(0, 1, (), 3, 1), (16 * DAY, 1, (), 2, 1), (32 * DAY, 1, (), 1, 1)], 'median'), [(500000, 0, 1, 1), (333333, 0, 1, 1), (M, 1, 0, 0)])
L8 = [([16], [OLI['near']], [OLI['red']], M)]; S2 = [([3072], [UNIT4, MSI['near']], [UNIT4, MSI['red']], M)]; raw = [([3072], [MSI['near']], [MSI['red']], M)]
same('4', f([(0, 1, (0,), (10066330, 25), (13421773, 27))], s=L8), (469513, 0, 1, 1)); same('4 as millionths', f([(0, 1, (0,), 300000, 100000)], s=[([16], [('forth', 1, 0, 10**6), OLI['near']], [('forth', 1, 0, 10**6), OLI['red']], M)]), (469512, 0, 1, 1))
same('4 S2', f([(0, 1, (0,), 3000, 500)], s=S2), (721290, 0, 1, 1)); same('4 S2 as the code', f([(0, 1, (0,), 3000, 500)], s=raw), (726493, 0, 1, 1))
same('4 two sensors', f([(0, 1, (0,), 3000, 500), (1, 2, (16,), 1, 1), (2, 2, (3072,), 3, 1)], s=S2 + Q16), (F(0) + nearest((index(*bands((0, 1, (0,), 3000, 500), S2)) + F(1, 2)) / 2 * 10**6), 0, 3, 2))
N8 = [([63, 2072], [REFLECT], [REFLECT], (0, 1, 1))]
same('5', f([(0, 1, (64, 0), 20000, 9000), (1, 1, (64, 0), 20000, 7272), (2, 1, (72, 0), 20000, 9000), (3, 1, (64, 8), 20000, 9000), (4, 1, (64, 4), 20000, 9000)], 'mean', N8), (761006, 0, 5, 2))
# the index of the means
same('6', f(im((2, 1), (1, 1)), 'of means'), (200000, 0, 2, 2, 2)); same('6 mean of the indices', f(im((2, 1), (1, 1)), 'mean'), (166667, 0, 2, 2)); same('6 once', f(im((2, 1), (1, 1)), 'of means', a=10), (2, 0, 2, 2, 2)); same('6 twice', nearest(F(nearest(F(3, 2)) - 1, nearest(F(3, 2)) + 1) * 10), 3)
same('7', f(im((M, 1), (3, 1)), 'of means'), (500000, 0, 2, 1, 2)); same('7 below', f(im((-1, 1), (3, 1)), 'of means'), (0, 0, 2, 2, 2)); same('7 mean below', f(im((3, -1)), 'of means'), (M, 3, 1, 1, 1)); same('7 null', f(im((0, 0)), 'of means'), (M, 4, 1, 1, 1)); same('7 null zero', f(im((0, 0)), 'of means', zero='zero'), (0, 4, 1, 1, 1))
same('7 none', f([], 'of means'), (M, 1, 0, 0, 0)); same('7 one band', f(im((M, 1)), 'of means'), (M, 2, 1, 0, 1)); same('7 bits', f([(0, 1, (32, 0), 3, 1), (1, 1, (16, 0), 9, 1), (2, 1, (0, 1), 9, 1)], 'of means', [([31, 65535], [], [], M)]), (500000, 0, 3, 1, 1))
# the kernel
same('8', f(im(half), 'kernel'), (244919, 0, 1, 1)); same('8 once', f(im((1, 0), third), 'kernel', a=10), (4, 0, 2, 2)); same('8 twice', nearest(F(f(im((1, 0)), 'kernel', a=10)[0] + f(im(third), 'kernel', a=10)[0], 2)), 5)
same('9', f(im((1, 4), third, half), 'kernel'), (244919, 0, 3, 3)); same('9 kernel of the median', f(im(third), 'kernel'), (110656, 0, 1, 1)); same('9 flat', f(im((1, 1), (2, 2)), 'kernel'), (0, 0, 2, 2)); same('9 missing', f(im((M, 1)), 'kernel'), (M, 2, 1, 0)); same('9 none', f([], 'kernel'), (M, 1, 0, 0))
E7 = [([24], [REFLECT, ('forth', 114061, -1630, 10**5)], [REFLECT, ('forth', 101991, -210, 10**5)], M)]; same('9 as the code', f([(0, 1, (0,), 20000, 9000)], 'kernel', E7), (547469, 0, 1, 1))
# four cells
mm = lambda images, place, w=('one', 0, 31), **k: evaporation(w, place, images, **k)[0]; X = (250_000_000, 500_000_000)
same('10', mm([(0, 8, [80, 160, 80, 160])], X), (13, 0, 1, 8)); same('10 gone', mm([(0, 8, [80, 160, 80, M])], X), (11, 0, 1, 8)); same('10 too large', mm([(0, 8, [80, 160, 80, 32701])], X), (11, 0, 1, 8)); same('10 none', mm([(0, 8, [80, 160, 80, M])], X, short='none'), (M, 2, 0, 0))
same('10 centre', mm([(0, 8, [80, M, M, M])], (0, 0), short='none'), (10, 0, 1, 8)); same('10 all gone', mm([(0, 8, [M] * 4)], X), (M, 2, 0, 0)); same('10 no image', mm([(31, 8, [80] * 4)], X), (M, 1, 0, 0))
two = [(0, 8, [10, M, 10, M]), (8, 8, [20, 40, 20, 40])]; Y = (500_000_000, 0); same('11', mm(two, Y, a=8), (20, 0, 2, 16)); same('11 none', mm(two, Y, a=8, short='none'), (30, 0, 1, 8)); same('11 the mean first', nearest(F(F(10 + 20, 2) + 40, 2)), 28)
same('12', mm([(0, 8, [12] * 4), (8, 8, [11] * 4)], X), (1, 0, 2, 16)); same('12 twice', nearest(F(nearest(F(12, 8)) + nearest(F(11, 8)), 2)), 2)
same('13', mm([(27, 8, [80, 160, 80, 160])], X, by='days', what='total'), (50, 0, 1, 4)); same('13 mean', mm([(27, 8, [80, 160, 80, 160])], X, by='days'), (13, 0, 1, 4)); same('13 least', mm([(27, 8, [80] * 4)], X, by='days', least=5), (M, 3, 1, 4))
# trees
T = [[(2, 500_000_000, 1, 2), (1_000_000,), (2_250_000,)], [(1_200_000,)]]; sky = lambda v: [v] * 17; g = 10**9; calm = [(6 * 3600000, sky([[g]] * 4))]; s1 = (0, [0, 0, 0, 1, 3, 1, 1, 1]); s2 = (1, [0, 0, 0, 1, 4, 1, 1, 1])
month = lambda scenes, weather=calm, trees=T, w=('one', 0, 31), place=X, **k: forest_month(w, scenes, weather, place, trees, **{'b': 10**6, **k})[0]
same('14', month([s1, s2]), (1, 0, 2, 2)); same('14 fine', month([s1, s2], b=100), (14125, 0, 2, 2)); same('14 twice', nearest(F(month([s1])[0] + month([s2])[0], 2)), 2)
same('15 band', month([s1, (1, [0, 0, 0, 1, 4, 1, M, 1])]), (1, 0, 2, 1)); same('15 no weather', month([s1, (DAY, s2[1])]), (1, 0, 2, 1)); same('15 early', month([(18 * 3600000, s1[1]), (18 * 3600000 + 1, s2[1])], b=100), (11000, 0, 2, 1)); same('15 only', month([s1], []), (M, 2, 1, 0)); same('15 none', month([]), (M, 1, 0, 0)); same('15 two weeks', month([s1, (31 * DAY, s2[1])]), (1, 0, 1, 1))
R = [[(9, 1_600_000_000, 1, 2), (1_000_000,), (2_000_000,)]]; corner = lambda *c: [(0, sky([[M if v is M else v * g for v in x] for x in c]))]
same('16', month([s1], corner([1], [3], [1], [3]), R), (1, 0, 1, 1)); same('16 gone', month([s1], corner([1], [3], [M], [3]), R), (2, 0, 1, 1)); same('16 none', month([s1], corner([1], [3], [M], [3]), R, short='none'), (M, 2, 1, 0)); same('16 cells', month([s1], corner([1, 1, 1, 9], [3] * 4, [1] * 4, [3] * 4), R, side=2), (2, 0, 1, 1)); same('16 a cell gone', month([s1], corner([1, 1, 1, M], [3] * 4, [1] * 4, [3] * 4), R, side=2), (1, 0, 1, 1))
# maps by date
A = 17348; Z = {2017: [8, 8], 2018: [6, 8]}; crop = [[8, 9, 10, 11]]; d = lambda images, maps=Z, w=(3, 1), **k: by_date(A, 364, w, maps, crop, images, **k)
same('17', d([(A, [10, 20]), (A + 364, [10, 20]), (A + 365, [10, 20]), (A + 728, [10, 20])]), [[2017, (13, 0, 2, 4)], [2017, (13, 0, 2, 4)], [2018, (20, 0, 1, 1)], [2018, (20, 0, 1, 1)]]); refused('17 map', 'Map', lambda: d([(A + 729, [1, 1])])); refused('17 date', 'Date', lambda: d([(A - 1, [1, 1])]))
same('18', d([(A, [M, 20]), (A, [M, M])]), [[2017, (20, 0, 1, 1)], [2017, (M, 3, 0, 0)]]); same('18 class', d([(A, [10, 20])], {2017: [M, 6]}), [[2017, (M, 2, 0, 0)]]); same('18 least', d([(A, [M, 20])], least=250001), [[2017, (M, 4, 1, 1)]])
same('19', d([(A, [5, 4])], w=(1, 1), b=10), [[2017, (0, 0, 2, 2)]]); same('19 twice', nearest(F(nearest(F(5, 10)) + nearest(F(4, 10)), 2)), 1)
# steeper than 30 degrees
same('20', [steep(0, x, 0, 0, 0) for x in (106, 107, -107)], [0, 1, 1]); same('20 at 60', [steep(0, x, 0, 0, 60 * g) for x in (53, 54)] + [steep(0, 0, y, 0, 60 * g) for y in (106, 107)], [0, 1, 0, 1]); same('20 on it', [steep(0, 3, 0, 4, 0, 1, 2500, (1, 1)), steep(0, 3, 0, 3, 0, 1, 2500, (1, 1))], [1, 0]); same('20 missing', [steep(0, 200, M, 0, 0), steep(0, 200, 0, 0, 0, own=M)], [M, M])
v = steep(0, 103, 0, 22, 10_372_916_667); same('21', v, 0); same('21 label', crops(5, v, 200000)[:2], (5, 0)); same('21 rounded', crops(5, 1, 200000)[:2], (7, 3)); same('21 gap', crops(5, M, 149999)[:2], (7, 2)); same('21 no image', crops(5, 1, M)[:2], (6, 1)); same('21 no label', crops(M, 1, 0)[:2], (M, 0))
# the kind of crop
own = [(0, 1, (), 3, 1), (32 * DAY, 1, (), 2, 2)]; mod = lambda q=0, v=4500, x=(): [(0, 6000, 0), (16 * DAY, v, q), (32 * DAY, 3000, 1), *x]; C8, C9 = (8, [(1, 1), (1, 2), (1, 3)]), (9, [(1, 1), (3, 3), 0])
k = lambda images=own, m=mod(), c=(C8, C9), **o: kind(0, 32, 16, 16, 'whole', P, images, m, list(c), **{'fewest': 2, 'fit_to': 3, **o})
same('22', k(), ((8, 0, 1, 15625, 9, 15625, 3), [(500000, 0, 10, 0), (250000, 1, 8, 0), (0, 0, 10, 0)])); same('22 other order', k(c=(C9, C8))[0], (9, 0, 1, 15625, 8, 15625, 3)); same('22 nearer', k(c=(C8, (9, [(1, 1), (5, 4), 0])))[0], (9, 0, 2, 3906, 8, 15625, 3))
same('23', k(m=mod(1, 3000))[0], (8, 0, 1, 78125, 9, 140625, 3)); same('23 series', k(m=mod(1, 3000))[1][1], (0, 1, 5, 0)); same('23 low', k(m=mod(2, 3000))[1][1], (250000, 1, 2, 1)); same('23 low, no neighbour', k(m=mod(2, 3000), reach=10), ((M, 1, M, M, M, M, 2), [(500000, 0, 10, 0), (M, 1, 2, 4), (0, 0, 10, 0)]))
same('24', k(m=mod(0, M))[1][1], (250000, 2, M, 1)); same('24 no line', k(fewest=3)[1][1], (250000, 3, M, 1)); same('24 end', k(own[:1], mod(2, 3000))[1], [(500000, 0, 10, 0), (500000, 3, M, 2), (500000, 3, M, 2)]); same('24 end none', k(own[:1], single='none')[0], (M, 1, M, M, M, M, 1)); same('24 nothing', k([], [])[0], (M, 1, M, M, M, M, 0))
same('25', k(c=((8, [(1, 1), M, (1, 3)]), C9))[0], (9, 0, 2, 15625, M, M, 3)); same('25 left out', k(c=((12, [(1, 1), (1, 2), 0]), C9))[0], (9, 0, 2, 15625, M, M, 3)); same('25 no centre', k(c=())[0], (M, 2, M, M, M, M, 3))
near6 = lambda v: ((2 * v * 2**40 + 10**7) // (2 * 10**7), 40); c = [(8, [near6(3333330)]), (9, [near6(3333336)])]; same('26', kind(0, 0, 16, 16, 'whole', P, [(0, 1, (), 2, 1)], [], c)[0][0], 9); same('26 rounded', min((abs(F(333333, 10**6) - number(w[0])), q) for q, w in c)[1], 8)
# scores of cells
rain = lambda now, past: [(0, now)] + [(i, p) for i, p in enumerate(past, 1)]; past = [[10, 10], [20, 20], [30, 30]]; h = [(1, 2), (2, 3), (3, 4)]; s = lambda now, p=past, w=(1, 1), **o: spi_mean(rain(now, p), list(w), (0, 1), h, **o)
same('27', s([20, 30]), ((65, 0, 2), [(14, 0), (115, 0)])); same('27 weights', s([20, 30], w=(3, 1))[0], (39, 0, 4)); same('27 hundredths', s([5, 28])[0][0], -74); same('27 thousandths', s([5, 28], fine=1000)[0][0], -75)
same('28', s([20, M])[0], (14, 0, 1)); same('28 none', s([20, M], short='none')[0], (M, 2, 1)); same('28 a past year', s([20, 30], [[10, 10], [M, 20], [30, 30]])[0], (115, 0, 1)); same('28 dry', s([20, 30], [[0, 10], [20, 20], [30, 30]])[0], (115, 0, 1)); same('28 no cell', s([M, M])[0], (M, 1, 0)); same('28 flat', s([20, 30], [[10, 10], [10, 20], [10, 30]])[0], (115, 0, 1))
# refusals
bad_line = [([], [('forth', 0, 0, 1)], [], M)]; refused('29', 'Window', lambda: figures(('one', 1, 0), bad_line, [], 'mean')); refused('29 b', 'Size', lambda: figures(W, [], [], 'mean')); refused('29 c', 'Sensor', lambda: figures(W, bad_line, [(-1, 1, (), 1, 1)], 'mean')); refused('29 d', 'Time', lambda: figures(W, P, [(-1, 1, (), 1, (1, 150))], 'mean')); refused('29 e', 'Quality', lambda: figures(W, Q16, [(0, 1, (65536,), 1, (1, 150))], 'mean')); refused('29 f', 'Value', lambda: figures(W, P, [(20 * DAY, 1, (), M, (1, 150))], 'mean', a=0)); refused('29 g', 'Scale', lambda: figures(W, P, [], 'mean', a=0))
refused('30', 'Place', lambda: mm([(0, 9, [1] * 4)], (0, g + 1))); refused('30 b', 'Image', lambda: mm([(0, 8, [10**7] * 4), (7, 8, [1] * 4)], X)); refused('30 c', 'Value', lambda: mm([(0, 8, [10**7] * 4)], X, least=0)); refused('30 d', 'Tree', lambda: month([s1], trees=[[(2, 0, 1, 1), (1,)]], a=0)); refused('30 e', 'Height', lambda: steep(-1001, 0, 0, 0, 61 * g)); refused('30 f', 'Latitude', lambda: steep(0, 0, 0, 0, 61 * g, 0)); refused('30 g', 'Mark', lambda: k(mark=11, reach=401)); refused('30 h', 'Scale', lambda: s([20, 30], fine=1001))
print(runs, 'examples,', bad, 'different')
