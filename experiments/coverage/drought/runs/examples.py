"""The examples of ../rule_1.md and ../rule_2.md, each checked: python examples.py. Needs only Python."""
import calendar, itertools
from fractions import Fraction as F
import rule_1 as A, rule_2 as B
E15 = 10 ** 15
def is_(name, got, want): assert got == want, (name, got, want); print(name, got)
def refused(f, *a, **k):
    try: f(*a, **k)
    except A.Refused as e: return str(e)
    return None

# ---- rule 1
def rect(x0, y0, x1, y1): return [[(x0, y0), (x1, y0), (x1, y1), (x0, y1)]]
P = (740, 5140, 3, 4)                    # north-west corner 77 E, 13 N; centres 77.025 ... 77.175 E, 12.975 ... 12.875 N
q = lambda a, b, c, d: [rect(77 + F(a, 20), 13 - F(d, 20), 77 + F(c, 20), 13 - F(b, 20))]          # columns a to c, rows b to d
r, i = A.regions(P, [(4, q(0, 0, 1, 1)), (1, q(3, 2, 4, 3)), (0, q(1, 0, 4, 1))], [q(0, 0, 3, 3)], [1] * 11 + [0]); is_('1.1 regions', (r, i), ([4, 4, 4, 1, 4, 4, 1, 1, 4, 1, 1, 0], [True] * 3 + [False] + [True] * 3 + [False] + [True] * 3 + [False]))
r, i = A.regions(P, [(4, q(0, 0, 4, 3)), (1, q(0, 0, 2, 3))], [], [1] * 12); is_('1.2 two on one cell', r, [1, 1, 4, 4] * 3)
half = F(1, 2); r, _ = A.regions(P, [(2, q(half, half, 2 + half, 2 + half))], [], [1] * 12); known = [k for k in range(12) if A.in_outline(q(half, half, 2 + half, 2 + half), *A.centre(740 + k // 4, 5140 + k % 4))]; is_('1.3 centres on the sides', known, [4, 5, 8, 9])
is_('1.4 no region', refused(A.regions, P, [(0, q(0, 0, 4, 3))], [], [1] * 12), 'No region')

def world(years, region=4, row=740, wet=lambda y, d: 0, stations=lambda y, d: 6 if d >= 14 else 0):
    n = 1; rain = [[[wet(y, d)] for d in range(117)] for y in range(years)]; st = [[[15_000] * stations(y, d) + [14_999] * (12 - stations(y, d)) for d in range(117)] for y in range(years)]
    return A.Onset((row, 5140, 1, 1), [region], [True], rain, st)
get = lambda o: (o['earliest'], o['day'], o['week'], o['mark'])
is_('2.1 Kerala, 21 and 22 May', world(1).kerala, [15]); is_('2.2 a pair on 20 and 21 May', refused(world, 1, stations=lambda y, d: 6 if d in (13, 14) else 0), 'Kerala')
is_('2.3 peninsula, row 740', get(world(1, wet=lambda y, d: 500 if d >= 30 else 0).onset(0, 0)), (21, 31, 23, 1))
is_('2.4 first day of the pair before the earliest', get(world(1, wet=lambda y, d: 500 if d in (20, 21) else 0).onset(0, 0)), (21, 21, 22, 1))
is_('2.5 499 a day', get(world(1, wet=lambda y, d: 499).onset(0, 0)), (21, 21, 22, 3)); is_('2.6 Ladakh, row 320', get(world(1, 7, 320, wet=lambda y, d: 9000).onset(0, 0)), (47, 47, 25, 2))
w = lambda y, d: 500 if d >= (40, 45, 20)[y] else 0
o = world(3, wet=w); is_('2.7 lags 26 and 31, median 28.5, less 5, up', (o.lag(0, 0), o.lag(1, 0), o.usual(2, 0), get(o.onset(2, 0))), (26, 31, F(57, 2), (39, 39, 24, 1)))
late = lambda y, d: 6 if d in (113, 114) else 0
is_('2.8 earliest after 31 August', get(world(1, stations=late, wet=lambda y, d: 500).onset(0, 0)), (120, 116, 35, 3)); is_('2.9 no rain test then', get(world(1, 7, 740, stations=late).onset(0, 0)), (118, 116, 35, 2))
box = A.Onset((740, 5140, 1, 3), [4, 4, 4], [True, True, False], [[[1000, -1, 9000]] * 117], [[[15_000] * 12] * 117]); is_('2.10 a cell without rain counts, one outside does not', get(box.onset(0, 0)), (21, 21, 22, 1))

d = lambda t: [t] + [0] * 27
is_('3.1 40 of 100', A.shown(A.deviation([d(40)], [[d(100)]], [1])), -6000); v = A.deviation([d(40)], [[d(100)]], [1]); is_('    class', (A.rain_class(v), A.rain_class(v, 'old')), (2, 2))
for t, want in ((81, (-1900, 0, 0)), (80, (-2000, 1, 1)), (41, (-5900, 1, 1)), (40, (-6000, 2, 2)), (0, (-10000, 2, 2)), (250, (15000, 0, 0))): v = A.deviation([d(t)], [[d(100)]], [1]); is_(f'3.2 {t} of 100', (A.shown(v), A.rain_class(v), A.rain_class(v, 'old')), want)
v = A.deviation([d(405)], [[d(1000)]], [1]); is_('3.3 405 of 1000', (A.shown(v), A.rain_class(v), A.rain_class(v, 'old')), (-5950, 1, 2))
v = A.deviation([d(799_999)], [[d(1_999_997)]], [1]); is_('3.4 just above -60', (A.shown(v), A.rain_class(v)), (-6000, 1))
v = A.deviation([d(1)], [[d(1)], [d(0)], [d(1)]], [1]); is_('3.5 mean 2/3', A.shown(v), 5000)
two = dict(season=[d(100), d(0)], past=[[d(100), d(300)]], weights=[1, 1]); is_('3.6 two cells, totals and ratios', (A.shown(A.deviation(**two)), A.shown(A.deviation(**two, mean='ratios'))), (-7500, -5000))
gap = dict(season=[d(100), [-1] + [0] * 27], past=[[d(100), d(300)]], weights=[1, 1]); is_('3.7 one day missing, skip, strict, ratios', (A.shown(A.deviation(**gap)), A.shown(A.deviation(**gap, gaps='strict')), A.shown(A.deviation(**gap, mean='ratios'))), (-5000, A.NONE, 0))
is_('3.8 normal 0', A.shown(A.deviation([d(5)], [[d(0)]], [1])), A.NONE)

z = lambda x0, y0, x1, y1: [rect(F(x0), F(y0), F(x1), F(y1))]
for name, b in (('4.1 Ayodhya', ('82', '26.5', '82.5', '26.9')), ('4.2 Rajasthan', ('74', '25.8', '74.4', '26.15'))): is_(name, (A.zone(z(*b))[0], A.zone(z(*b), 'largest')[0]), {'4.1 Ayodhya': (0, 3), '4.2 Rajasthan': (0, 1)}[name])
is_('4.3 Andaman', refused(A.zone, z('92', '11', '93', '12')), 'No zone')
is_('4.4 percentiles of 1 to 5', [(p, str(A.percentile([5, 3, 1, 2, 4], p, 'line')), A.percentile([5, 3, 1, 2, 4], p, 'step')) for p in (0, 50, 69, 100)], [(0, '1', 1), (50, '3', 3), (69, '94/25', 4), (100, '5', 5)])
def two_years(t): return [[1100 if 154 <= k <= 161 else 1000 if 161 < k <= 300 else 0 for k in range(1, 366)], [1 if t <= k <= 300 else 0 for k in range(1, 366)]]
zo = lambda t, **k: (lambda o: (o['week'], o['day'], o['passed'], o['rose']))(A.zone_onset(two_years(t), 75, **k))
is_('4.5 rain from day 155, 158, 161', [zo(t) for t in (155, 158, 161)], [(22, 155, True, False), (22, 157, True, True), (22, 155, True, False)]); is_('4.6 the day of the rise', zo(158, day='on'), (22, 158, True, True)); is_('4.7 weeks of seven days', zo(158, bins='seven'), (22, 157, True, True))
o = A.zone_onset([[9 if k < 50 else 0 for k in range(1, 366)]], 95); is_('4.8 no week from 18 on', (o['week'], o['day'], o['passed'], o['rose']), (18, 127, False, False))
o = A.zone_onset([[0] * 365], 75); is_('4.9 no rain at all', (o['week'], o['day'], o['passed'], o['rose'], o['limit']), (18, 127, True, False, 0))

# ---- rule 2
S = B.SIDE; G = dict(x0=0, y0=4 * S, side=S, down=4, across=5)
R = lambda a, b, c, d_: [[(a, b), (c, b), (c, d_), (a, d_)]]          # x from a to c, y from b to d
s = lambda k: k * S // 10                                            # tenths of a pixel
one = lambda o, **k: B.members([o], G, **k)[0]
is_('5.1 a square of 2 by 2', one([R(0, 0, 2 * S, 2 * S)]), ([10, 11, 15, 16], False)); is_('5.2 sides through centres', one([R(s(5), s(5), s(25), s(25))]), ([10, 11, 15, 16], False))
is_('5.3 no centre inside', one([R(s(6), s(6), s(14), s(14))]), ([10, 11, 15, 16], True)); is_('5.4 along the side of a pixel', one([R(S, s(1), s(14), s(4))]), ([16], True))
is_('5.5 a line', one([[[(s(1), s(1)), (s(9), s(1))]]]), ([15], True)); is_('5.6 outside the grid', one([R(-3 * S, 0, -S, S)]), ([], False)); is_('5.7 no corner', one([]), ([], False))
two = [[R(0, 0, 2 * S, S)], [R(S, 0, 3 * S, S)]]; is_('5.8 two on one pixel, each and last', ([m[0] for m in B.members(two, G)], [m[0] for m in B.members(two, G, 'last')]), ([[15, 16], [16, 17]], [[15], [16, 17]]))
is_('5.9 hole', (one([R(0, 0, 3 * S, 3 * S) + R(S, S, 2 * S, 2 * S)])[0], B.plane_area([R(0, 0, 3 * S, 3 * S) + R(S, S, 2 * S, 2 * S)])), ([5, 6, 7, 10, 12, 15, 16, 17], 171_726_939))

g, a, b, w = [0, 0, 0, 1, 1, 2], [10, None, 15, 7, 8, None], [20, 5, 0, None, 0, 4], [1, 9, 3, 2, 2, 5]
is_('6.1 mean by weight', [None if x is None else str(x) for x in B.mean(g, a, w, 4)], ['55/4', '15/2', None, None]); is_('6.2 ratio', [None if x is None else str(x) for x in B.ratio(g, a, b, 4)], ['5/4', None, None, None])
is_('6.3 median', B.median(g, a, w, 4), [15, 7, None, None]); is_('6.4 median, half reached', B.median([0] * 3, [1, 2, 3], [1, 1, 2], 1), [2])

for v, k, kind, half, want in ((F('39.6'), 1, 'int16', 'even', (40, 'kept')), (F('2.5'), 1, 'int16', 'even', (2, 'kept')), (F('2.5'), 1, 'int16', 'up', (3, 'kept')), (F('-2.5'), 1, 'int16', 'even', (-2, 'kept')), (F('-2.5'), 1, 'int16', 'up', (-2, 'kept')), (F('-3.5'), 1, 'int16', 'even', (-4, 'kept')), (F('-3.5'), 1, 'int16', 'up', (-3, 'kept')),
    (F('32767.4'), 1, 'int16', 'even', (32767, 'kept')), (F('32767.5'), 1, 'int16', 'even', (32767, 'high')), (F(-40000), 1, 'int16', 'even', (-32767, 'low')), (None, 10, 'int16', 'even', (-32768, 'missing')), (F('-0.5'), 1, 'uint16', 'even', (0, 'kept')), (F(-1), 1, 'uint16', 'even', (0, 'low')), (F(65535), 1, 'uint16', 'even', (65534, 'high')), (None, 1, 'uint16', 'even', (65535, 'missing'))):
    is_(f'7.1 {v} times {k}, {kind}, {half}', B.store(v, k, kind, half), want)
is_('7.2 moved', (B.moved(F('39.6'), 1, 'int16', 40, 'below'), B.moved(F('50.4'), 1, 'int16', 50, 'upto'), B.moved(F('-1.5024'), 100, 'int16', F(-3, 2), 'below'), B.moved(F('39.4'), 1, 'int16', 40, 'below')), (True, True, True, False))

m = lambda o, reach: (lambda t: (t[1], t[2], t[3]))(B.mask(o, reach, 0, 10 * S, S))
is_('8.1 mask, reach of half a pixel', m([R(3 * S + s(2), 3 * S + s(2), 3 * S + s(4), 3 * S + s(4))], s(5)), (6, 2, [[1, 1], [1, 1]]))
is_('8.2 reach 0', m([R(3 * S, 3 * S, 4 * S, 4 * S)], 0), (6, 3, [[1]])); is_('8.3 corners too far', m([[[(3 * S + s(5), 3 * S + s(5))] * 3]], s(6)), (5, 2, [[0, 1, 0], [1, 1, 1], [0, 1, 0]]))
tile = lambda k: [[k * 10 + 1, k * 10 + 2], [k * 10 + 3, k * 10 + 4]]
is_('9.1 tiles', B.mosaic([(0, 0, 5, tile(1)), (1, 0, 5, tile(2)), (1, 0, 7, tile(3)), (0, 1, 5, tile(4))], 2, 1, 1, 2, 3, [[1, 1, 1], [1, 1, 0]], -9), ([[14, 33, 34], [42, -9, -9]], [(1, 1)]))
is_('9.2 below 0', B.mosaic([(-1, 0, 1, tile(1))], 2, 0, -1, 1, 2, [[1, 1]], -9), ([[12, -9]], [(0, 0)])); is_('9.3 a tile of another size', refused(B.mosaic, [(0, 0, 1, [[1]])], 2, 0, 0, 1, 1, [[1]], -9), 'Tile')

lab = lambda *l: [0] * (25 - len(l)) + list(l)
is_('10.1', B.counts(lab(0, 1, 2, 3, 3), 39), dict(weeks=5, in_class=[1, 1, 1, 2], often=[5, 4, 3, 2], strong=[1800, 2250, 2667, 3000])); is_('10.2 no such week', (B.counts([0] * 25, 43)['strong'], B.counts([0] * 25, 43, empty='zero')['strong']), ([0, -1, -1, -1], [0] * 4))
is_('10.3 16 weeks', B.counts(lab(*[1] + [0] * 15), 28)['strong'][0], 63); is_('10.4', (B.counts([0] * 25, -1), B.counts([0] * 25, 30, 0)), (None, dict(weeks=14)))
C = B.CUTS; is_('11.1 VCI at the limits', [[B.step(v, C[k]['vci']) for v in (3999, 4000, 4001, 6000, 6001)] for k in C], [[3, 3, 2, 2, 1], [3, 2, 2, 1, 1]])
is_('11.2 SPI', [B.step(v, B.SPI_CUTS) for v in (-2000, -1999, -1500, -1000, 0, 1, 1000, 1500, 2000, 2001)], [8, 7, 7, 6, 5, 4, 4, 3, 2, 1])
is_('11.3 ties and none', (B.usual_class([1000, 7000, -1, 7000, 1000], C['script']['vci'], 0, 10_000), B.usual_class([-1], C['script']['vci'], 0, 10_000), B.usual_class([-1], C['script']['vci'], 0, 10_000, 'worst')), ((3, 2), (0, 0), (3, 0)))

calm = (0, 0, 0, 8000, 9000)
c = B.causes(21, [calm] * 5 + [(1, 1, -2000, 3000, 4000)] * 3 + [(0, 1, 0, 5000, 6000)] + [calm] * 13, 80, 100); is_('12.1', [(B.text(k), n) for k, n in c['worse']] + [c['bad'], c['mild']], [('severe: dry spell + scanty rain + SPI; VCI severe, MAI severe, area sown moderate', 3), ('moderate: scanty rain; VCI moderate, MAI moderate, area sown moderate', 1), 7, []])
c = B.causes(21, [calm] * 5 + [(1, 0, 0, 3000, 4000)] * 2 + [calm] * 15, 100, 100); is_('12.2 five weeks', c, dict(bad=5, year=0)); c = B.causes(21, [calm] * 5 + [(1, 0, 0, 3000, 4000)] * 2 + [calm] * 15, 100, 100, least=5); is_('12.3 with least 5', (c['year'], c['worse_windows']), (1, 2))
c = B.causes(19, [(1, 0, 0, 5000, 6000), (0, 1, 0, 5000, 6000), (0, 0, -1501, 5000, 6000), (1, 1, 0, 5000, 6000), (1, 0, 0, 1000, 1000)] + [calm] * 17, 80, 100); is_('12.4 all once', [B.text(k) for k, _ in c['worse']] + [c['worse_kinds']], ['severe: dry spell; VCI severe, MAI severe, area sown moderate', 'moderate: SPI; VCI moderate, MAI moderate, area sown moderate', 'moderate: dry spell + scanty rain; VCI moderate, MAI moderate, area sown moderate', 5])
is_('12.5 an SPI of -1.5, and none', [B.causes(19, [(0, 0, v, 1000, 1000)] * 22, 50, 100)['bad'] for v in (-1500, -10**6)], [0, 0])
# The order of the texts, said in codes: class falling, triggers in this order, then VCI, MAI and area sown with moderate, normal, severe.
T = [(0, 0, 1), (1, 0, 1), (1, 1, 1), (1, 1, 0), (1, 0, 0), (0, 1, 1), (0, 1, 0)]; I = [1, 0, 2]
every = [(c, t, l) for c in (3, 2, 1) for t in T for l in itertools.product(I, repeat=3)]; assert every == sorted(every, key=lambda k: (-k[0], B.text(k))); print('12.6 the order in codes is that of the texts, for all', len(every))
