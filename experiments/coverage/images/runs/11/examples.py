"""The examples of rule 11, worked out by hand from the words, but for the cosine of 13.4 degrees."""
import math, pathlib, sys
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
import rule as r
from rule import F, M
runs = bad = 0
def same(name, got, want):
    global runs, bad; runs += 1
    if got != want: bad += 1; print('DIFFERENT', name, got, 'expected', want)
def refused(name, word, f):
    try: got = f()
    except r.Refused as x: got = str(x)
    same(name, got, word)
W = ('one', 0, 31); pt = lambda lon, lat, under=1: ('point', lon, lat, under)
P = lambda form, block, v, **k: r.pet(W, form, block, [(8 * i, 8, q) for i, q in enumerate(v)], **k)
# position
same('1', r.position(('grid', 78, 14, 1, 4, 0, 1)), (F(157, 8), F(25, 8))); same('1 b', r.position(('grid', 7800, 1400, 25, 100, 1, 2)), (F(78375, 1000), F(13375, 1000)))
# MODIS
B = (43199, 21599, 2, 2); same('2', P(pt(0, 0), B, [[80, 160, 80, 160]]), ([(15, 0, 1, 8)], 43199, 21599))
same('3', P(pt(1, 60 * 480, 480), (43199, 7199, 2, 2), [[80, 160, 80, 160]]), ([(18, 0, 1, 8)], 43199, 7199)); same('3 as at the equator', P(pt(1, 0, 480), (43200, 21599, 1, 2), [[160, 160]]), ([(20, 0, 1, 8)], 43200, 21599))
C = (180 + 78.05 * math.cos(math.radians(13.4))) * 240 - .5; u = C - 61421; same('4 place', round(u, 6), .537751)
Q = pt(78050, 13400, 1000); T = (61421, 18383, 2, 2); got = P(Q, T, [[0, 32000, 0, 32000]], a=100)[0][0][0]; same('4', got, round(u * 32000 / 8 * 100)); fine = P(Q, T, [[0, 32000, 0, 32000]], a=10**8)[0][0][0]
cut = r.nearest(F(round(F(u) * 10**6), 10**6) * 4000 * 10**8); same('4 a place in millionths is another answer', fine != cut, True); print('  example 4: place', f'{u:.9f}', 'answers', got, fine)
same('5', P(Q, T, [[80, M, 80, 32701]]), ([(10, 0, 1, 8)], 61421, 18383)); same('5 none', P(Q, T, [[80, M, 80, 32701]], short='none')[0], [(M, 2, 0, 0)]); same('5 all', P(Q, T, [[M] * 4])[0], [(M, 2, 0, 0)]); same('5 no image', P(Q, T, [])[0], [(M, 1, 0, 0)])
same('6', P(pt(0, 0), B, [[M, 160, 80, M]]), ([(15, 0, 1, 8)], 43199, 21599)); same('6 corner', P(pt(0, 0), B, [[M, 160, 80, 80]])[0], [(13, 0, 1, 8)])
same('7', P(Q, (61400, 18380, 30, 5), [[1000 * (i % 30 in (21, 22)) for i in range(150)]], a=1)[0], [(125, 0, 1, 8)]); refused('7 cells', 'Cells', lambda: P(Q, (61422, 18383, 2, 2), [[0] * 4])); refused('7 rows', 'Cells', lambda: P(pt(1, 0, 480), (43200, 21599, 1, 1), [[80]]))
# weather
def block(c, w, h, f): return [f(c[0] + i, c[1] + j) for j in range(h) for i in range(w)]
G = (1028, 304, 8, 8); whole = lambda c, q: 1 + (c >= 1032) + 2 * (q < 308); same('8', r.weather(Q, G, [[block(G, 8, 8, whole)]]), [F(335, 100)]); same('8 alike', r.weather(Q, G, [[block(G, 8, 8, whole)]], parts='alike'), [F(335, 100)])
same('9', r.weather(Q, G, [[block(G, 8, 8, lambda c, q: (c == 1032) + 2 * (q == 305))]], cells='quarter'), [F(7, 10) + F(2, 10)]); same('9 small', r.weather(Q, (1031, 305, 2, 2), [[[2, 3, 0, 1]]], cells='quarter'), [F(9, 10)])
one = [M] * 16; one[0] = one[1] = one[4] = one[5] = 10; one[2] = 50; half = pt(155, 25, 2)
same('10', r.weather(half, (1028, 308, 4, 4), [[one]]), [F(5750, 319)]); same('10 alike', r.weather(half, (1028, 308, 4, 4), [[one]], parts='alike'), [F(18)]); same('10 two images', r.weather(half, (1028, 308, 4, 4), [[one], [[20] * 16]], parts='alike'), [F(19)]); same('10 none', r.weather(half, (1028, 308, 4, 4), [[[M] * 16]]), [M]); same('10 three and two', r.weather(half, (1028, 308, 4, 4), [[[1, 1, 2, 2, 1, M, M, M] + [M] * 8]]), [F(191 + 256, 319)])
coast = lambda c, q: 100 if c < 1032 and q >= 308 else M; same('11', r.weather(Q, G, [[block(G, 8, 8, coast)]]), [F(100)]); same('11 none', r.weather(Q, G, [[block(G, 8, 8, coast)]], short='none'), [M])
refused('11 cells', 'Cells', lambda: r.weather(Q, (1028, 304, 8, 7), [[[1] * 56]]))
# zone
sq = lambda w, s, e, n: [[[(w, s), (e, s), (e, n), (w, n)]]]; area = sq(0, 0, 10, 10); hole = [[sq(-20, -20, 30, 30)[0][0], sq(-5, -5, 15, 15)[0][0]]]; Z = lambda *z: r.first_zone(area, list(z))
same('12', Z((3, sq(10, 10, 12, 12)), (8, sq(2, 2, 40, 40))), [3, 8]); same('12 order', Z((8, sq(2, 2, 40, 40)), (3, sq(10, 10, 12, 12))), [8, 3]); same('12 gap', Z((3, sq(11, 10, 12, 12)), (8, sq(2, 2, 40, 40))), [8]); same('12 hole', Z((3, hole)), []); same('12 in it', Z((3, sq(4, 4, 5, 5))), [3]); same('12 around', Z((3, sq(-9, -9, 50, 50))), [3]); same('12 side', Z((3, sq(10, 2, 12, 3))), [3]); same('12 line', Z((3, [[[(-5, 5), (15, 5)]]])), [3]); same('12 corner of the hole', Z((3, [[hole[0][0], sq(-5, -5, 10, 15)[0][0]]])), [3])
# a pixel on one day
S = [0, 0, 0, 1, 3, 1, 1, 1]; tree = lambda limit: [[(9, limit, 1, 2), (1_000_000,), (2_000_000,)]]; sky = [[g * 10**9 for g in block(G, 8, 8, whole)] for _ in range(17)]; H = 3600000
A = lambda images=((6 * H, sky),), zones=((8, sq(2, 2, 40, 40)),), forests=None, scene=S, form=Q, **k: r.aet(0 + 12 * H, scene, form, G, list(images), area, list(zones), forests or [(8, tree(3_350_000_000))], **{'b': 10**4, **k})
same('13', A(), (100, 0, 8)); same('13 just above', A(forests=[(8, tree(3_349_999_999))]), (200, 0, 8)); same('13 a billionth of the place', A(form=pt(78050000001, 13400000000, 10**9)), (200, 0, 8))
same('14', A(zones=((3, sq(10, 10, 12, 12)), (8, sq(2, 2, 40, 40)))), (M, 2, 3)); same('14 none', A(zones=((3, sq(20, 10, 22, 12)),)), (M, 1, M)); same('14 band', A(scene=S[:7] + [M]), (M, 3, 8)); same('14 time', A(images=((24 * H, sky),)), (M, 4, 8)); same('14 first moment', A(images=((0, sky),)), (100, 0, 8)); gone = [sky[0]] * 16 + [[M] * 64]; same('14 sky', A(images=((6 * H, gone),)), (M, 5, 8))
refused('15', 'Position', lambda: A(form=pt(181, 0), forests=[(8, [[(9, 0, 1, 1), (1,)]])])); refused('15 b', 'Tree', lambda: A(forests=[(8, [[(9, 0, 1, 1), (1,)]])], b=0)); refused('15 c', 'Position', lambda: P(pt(0, 61), (0, 0, 0, 1), [])); refused('15 d', 'Block', lambda: P(Q, (86399, 0, 2, 1), [[10**7, 0]])); refused('15 e', 'Zone', lambda: A(zones=((8, area), (8, area)), forests=[(8, [[(9, 0, 1, 1), (1,)]])])); refused('15 f', 'Value', lambda: P(Q, (0, 0, 1, 1), [[10**7]]))
print(runs, 'examples,', bad, 'different')
lon, lat = r.places.degrees(147000 + 30 * 1117, 1556100 - 30 * 2428, 44); print('UTM 44 N, easting 180510, northing 1483260:', f'{lon:.13f} {lat:.13f}')
