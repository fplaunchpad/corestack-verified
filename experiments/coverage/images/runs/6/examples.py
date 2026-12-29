"""The examples of rule_6.md and rule_7.md, by their numbers, each against the answer in the text."""
import sys
sys.dont_write_bytecode = True
from rule import *
D_ = 86400000; count = 0
def eq(name, got, want):
    global count; count += 1
    if got != want: print('DIFFERENT', name, got, 'text says', want)
def no(name, want, f, *a, **k):
    global count; count += 1
    try: print('ACCEPTED', name, f(*a, **k))
    except Refused as e:
        if e.args[0] != want: print('DIFFERENT', name, e.args[0], 'text says', want)
t = lambda d: round(d * D_)
OWN = [(t(0), 3, 1), (t(32), 2, 2)]; MOD = [(t(0), 6000, 0), (t(16), 4500, 0), (t(32), 3000, 1)]
def go(own=OWN, mod=MOD, B=32, end='whole', **k): return fill(0, B, 16, 16, end, own, mod, **k)
def at16(*q): return [MOD[0], *q, MOD[2]]
eq('6.1', go(), ([(500000, 0, 10, 1), (250000, 1, 8, 0), (0, 0, 10, 1)], (2, 0, 1, 10**6)))
for q, w in ((1, 5), (2, 2), (3, 2), (M, 2)): eq('6.2', go(mod=at16((t(16), 4500, q)))[0][1], (250000, 1, w, 0))
for q, med, worst in ((1, 10, 5), (3, 10, 2)):
    m = at16((t(10), 4000, 0), (t(20), 5000, q)); eq('6.3', (go(mod=m)[0][1], go(mod=m, quality='worst')[0][1]), ((250000, 1, med, 0), (250000, 1, worst, 0)))
eq('6.4', go(mod=at16((t(8), 4500, 0)))[0][1][0], 250000); eq('6.4', go(mod=at16((t(24), 3000, 1)))[0][1], (M, 2, M, 0)); eq('6.4', go(own=OWN + [(t(32) - 1, 1, 1)])[0][1], (0, 0, 10, 1)); eq('6.4', go(own=OWN + [(t(32), 2, 2)])[0][1][1], 1)
eq('6.5', go(own=OWN + [(t(1), 1, 3)])[0][0], (0, 0, 10, 2)); eq('6.5', go(own=OWN + [(t(1), 1, 3), (t(15), 9, 1)])[0][0], (500000, 0, 10, 3))
eq('6.6', go(own=OWN[:1]), ([(500000, 0, 10, 1), (M, 3, M, 0), (M, 3, M, 0)], (1, 1, M, M)))
eq('6.7', go(mod=[(a, 6000, q) for a, _, q in MOD]), ([(500000, 0, 10, 1), (M, 3, M, 0), (0, 0, 10, 1)], (2, 2, M, M)))
eq('6.8', go(own=[(t(0), 3, 1), (t(32), 3, 1)]), ([(500000, 0, 10, 1), (500000, 1, 8, 0), (500000, 0, 10, 1)], (2, 0, 0, M)))
eq('6.9', go(own=OWN[:1], mod=MOD[:1])[0][1:], [(M, 2, M, 0)] * 2); eq('6.9', go(mod=at16((t(16), M, 0)))[0][1], (M, 2, M, 0))
eq('6.10', go(own=[(t(0), 2, 2), (t(32), 3, 1)]), ([(0, 0, 10, 1), (250000, 1, 8, 0), (500000, 0, 10, 1)], (2, 0, -1, 10**6))); eq('6.10', go(mod=at16((t(16), 12000, 0)))[0][1], (1500000, 1, 8, 0))
eq('6.11', go(own=OWN + [(t(16), 0, 0)])[0][1][1], 1); eq('6.11', go(own=OWN + [(t(16), 0, 0)], zero='zero')[0][1], (0, 0, 10, 1)); eq('6.11', go(own=OWN + [(t(16), 5, -1)], zero='zero')[0][1][1], 1)
eq('6.12', go(end='cut'), ([(500000, 0, 10, 1), (M, 3, M, 0), (M, 3, M, 0)], (1, 1, M, M))); eq('6.13', go(fit_to=0)[1], (1, 1, M, M)); eq('6.13', go(least=3)[1], (2, 1, M, M))
eq('6.14', fill(0, 48, 16, 16, 'whole', [(t(0), 11, 9), (t(16), 13, 7), (t(48), 12, 8)], [(t(0), 1, 0), (t(16), 2, 0), (t(32), 3, 0), (t(48), 4, 0)]), ([(100000, 0, 10, 1), (300000, 0, 10, 1), (214286, 1, 8, 0), (200000, 0, 10, 1)], (3, 0, 1, 107143)))
eq('6.15', go(own=[], mod=[]), ([(M, 2, M, 0)] * 3, (0, 1, M, M)))

fall = [100000 - 1000 * i for i in range(29)]
for thr, w in ((3000, (1450, 0, 1, 7000)), (6000, (1450, 0, 1, 7000)), (6001, (1450, 0, 0, 7000)), (7000, (1450, 0, 0, 7000)), (7001, (M, 2, 0, M))): eq(f'6.16 {thr}', profile(fall, thr), w)
eq('6.16', profile(fall, 7001, starts='first'), (1450, 0, 0, 9000)); eq('6.16', profile(fall, 7001, starts='best'), (1450, 0, 0, 9000)); eq('6.16', profile(fall[::-1], 1), (M, 2, 0, M))
nine = [60, 50, 40, 30, 30, 30, 30, 20, 10]
eq('6.17', profile(nine, 10, starts='first'), (400, 0, 1, 10)); eq('6.17', profile(nine, 11, starts='first'), (M, 2, 1, M)); eq('6.17', profile(nine, 10), (M, 2, 1, M))
seven = [40, 40, 40, 30, 30, 30, 30]; eq('6.18', profile(seven, 3, starts='first'), (250, 0, 0, 3)); eq('6.18', profile(seven, 4, starts='first'), (M, 2, 0, M))
step = [0] * 6 + [-28]; eq('6.19', profile(step, 3, degree=1, starts='first'), (250, 0, 0, 3)); eq('6.19', profile(step, 3, starts='first'), (M, 2, 0, M)); eq('6.19', profile(step, 1, degree=0, starts='first'), (M, 2, 0, M))
eq('6.20', profile([5, 4, 3, 2], 1, starts='best'), (M, 2, 0, M)); eq('6.21', profile(fall[:28] + [M], 3000), (M, 1, M, M)); eq('6.21', profile([-10**6] * 29, 3000), (M, 2, 0, M))

R = dict(ratio=(10**4, 1), area=(1, 1)); keys = ('slope', 'intercept', 'square', 'median slope', 'median intercept', 'error', 'percent')
def ag(p, whole_area=100, **k): a = agreement(p, whole_area, **{**R, **k}); return tuple(a[x][0] if a[x][0] is not M else f'M{a[x][1]}' for x in keys)
eq('6.22', ag([(1, 1), (2, 3), (4, 2)], 40), (2143, 2, 1071, 3333, 1, 1, 250))
eq('6.23', ag([(0, 0), (0, 4), (2, 2), (2, 8)]), (15000, 2, 2571, 15000, 2, 2, 200))
eq('6.24', ag([(5, 1), (5, 2), (5, 4)]), ('M2',) * 5 + (3, 300)); eq('6.24', ag([(1, 3), (2, 3), (4, 3)]), (0, 3, 'M3', 0, 3, 1, 100)); eq('6.24', ag([(5, 3)] * 3), ('M2',) * 5 + (2, 200))
eq('6.25', ag([(1, 2), (2, 4)]), ('M1',) * 5 + (2, 150)); eq('6.25', ag([(1, 2), (2, 4)], least=2), (20000, 0, 10000, 20000, 0, 2, 150)); eq('6.25', ag([(5, 6)]), ('M1',) * 5 + (1, 100))
eq('6.26', ag([(1, 1), (2, 2), (3, 3), (4, 4), (5, 50)]), (100000, -18, 5525, 10000, 0, 0, 0)); eq('6.27', ag([(10, 20), (20, 40), (30, 60)]), (20000, 0, 10000, 20000, 0, 20, 2000))

no('6.28', 'Dates', fill, 5, 4, 16, 16, 'whole', [], []); no('6.28', 'Dates', fill, 0, 32, 0, 16, 'whole', [], [(-1, M, 4)]); no('6.28', 'Size', fill, 0, 400, 1, 16, 'whole', [], []); eq('6.28', len(fill(0, 399, 1, 16, 'whole', [], [])[0]), 400)
no('6.29', 'Size', go, own=[], mod=[(0, M, M)] * 10001); no('6.29', 'Size', go, own=[(0, M, M)] * 10001, mod=[]); no('6.29', 'Time', go, own=[(-1, M, M)], mod=[]); no('6.29', 'Time', go, own=[], mod=[(10**13 + 1, M, M)])
no('6.30', 'Value', go, own=[(t(900), M, 10**15 + 1)], mod=[]); no('6.30', 'Value', go, own=[], mod=[(t(900), 10**9 + 1, M)]); eq('6.30', go(own=[(t(0), M, 10**15)], mod=[])[0][0], (M, 2, M, 0)); no('6.30', 'Quality', go, own=[], mod=[(t(900), M, 4)]); no('6.30', 'Quality', go, own=[], mod=[], fit_to=4); no('6.30', 'Least', go, own=[], mod=[], least=1); no('6.30', 'Scale', go, own=[], mod=[], scale=(1, 0)); no('6.30', 'Time', go, own=[(-1, 10**15 + 1, 0)], mod=[(0, 0, 4)])
no('6.31', 'Size', profile, [1, 2, 3], 1); no('6.31', 'Size', profile, [M] * 65, 0); no('6.31', 'Value', profile, [M, 1, 2, 10**15 + 1], 0); no('6.31', 'Threshold', profile, [M] * 4, 0); no('6.31', 'Degree', profile, [M] * 4, 1, degree=13); no('6.31', 'Rings', profile, [M] * 4, 1, apart=0); no('6.31', 'Scale', profile, [M] * 4, 1, scale=(0, 1))
no('6.32', 'Size', agreement, [], 0); no('6.32', 'Size', agreement, [(0, 0)] * 1001, 1); no('6.32', 'Value', agreement, [(0, 10**15 + 1)], 0); no('6.32', 'Area', agreement, [(0, 0)], 0); no('6.32', 'Least', agreement, [(0, 0)], 1, least=1); no('6.32', 'Scale', agreement, [(0, 0)], 1, area=(0, 1))

def score(now, past, **k): return rain_score([(0, [now])] + [(i, [p]) for i, p in enumerate(past, 1)], [1], (0, 1), [(i, i + 1) for i in range(1, len(past) + 1)], **k)
P8 = [2, 4, 4, 4, 5, 5, 7, 9]; dv = dict(method='deviation')
for x, w in ((9, 200), (5, 0), (2, -150)): eq('7.1', score(x, P8, **dv), (w, 0, (8, 8)))
eq('7.1', score(9, P8, spread='n-1', **dv)[0], 187); eq('7.2', [score(x, P8, scale=(1, 1), **dv)[0] for x in (3, 4, 6, 7)], [-1, 0, 1, 1]); eq('7.2', [score(x, P8, scale=(1, 1), **dv)[0] for x in (2, 8)], [-1, 2])
eq('7.3', score(5, [3, 3, 3], **dv), (M, 4, (3, 3))); eq('7.3', score(3, [0, 0, 3], **dv), (141, 0, (3, 1))); eq('7.3', score(5, [3, 4], **dv), (M, 3, (2, 2)))
eq('7.4', score(0, [0, 10, 20, 30]), (-67, 0, (4, 3))); eq('7.4', score(0, [0, 0, 0, 10, 20, 30]), (0, 0, (6, 3))); eq('7.4', score(0, [10, 20, 30]), (-475, 0, (3, 3))); eq('7.4', score(10**7, [10, 20, 30]), (475, 0, (3, 3)))
eq('7.5', [score(x, [10, 20, 30])[0] for x in (5, 10, 20, 30, 60)], [-246, -129, 14, 115, 324]); eq('7.5', [score(100 * x, [1000, 2000, 3000])[0] for x in (5, 10, 20, 30, 60)], [-246, -129, 14, 115, 324]); eq('7.5', [score(x, [0, 10, 20, 30])[0] for x in (5, 10, 20, 30, 60)], [-66, -46, 43, 132, 332])
eq('7.6', score(5, [0, 0, 0, 10, 20]), (M, 3, (5, 2))); eq('7.6', score(5, [0, 10, 10, 10]), (M, 4, (4, 3))); eq('7.6', score(0, [0, 10, 10, 10]), (M, 4, (4, 3))); eq('7.6', score(0, [0, 10, 10]), (M, 3, (3, 2)))
eq('7.7', score(M, [M, 10, 20]), (M, 1, (2, 2))); eq('7.7', score(5, [M, 10, 20]), (M, 2, (2, 2))); eq('7.7', score(5, [10, 20, 30, M]), (M, 2, (3, 3)))
two = [(0, [1, 2]), (1, [4, 0]), (2, [1, 1]), (3, [2, 4])]; eq('7.8', rain_score(two, [1, 3], (0, 1), [(1, 2), (2, 3), (3, 4)], 'deviation', scale=(1000, 1)), (-71, 0, (3, 3))); eq('7.8', rain_score([(0, [1, M])] + two[1:], [1, 3], (0, 1), [(1, 2), (2, 3), (3, 4)]), (M, 1, (3, 3)))
eq('7.9', rain_score([], [1], (0, 1), [(0, 1)]), (M, 1, (0, 0))); eq('7.9', rain_score([(0, [5]), (2, [7])], [1], (0, 1), [(1, 3)]), (M, 2, (0, 0)))

S = lambda v: (*{'0.2': (2, 3), '0.6': (1, 4), '0.4': (3, 7), '0.5': (1, 3), '0': (1, 1), '1/3': (1, 2), '0.8': (1, 9), 'M': (M, 1)}[v],)
def pic(green, wet=None, q=0): r_, n = S(green); return (r_, n, r_ if wet is None else wet, q)
def years(*im, w=8): return [8 * i for i in range(len(im))], [list(im)], [1], [(8 * i, 8 * i + w) for i in range(len(im))]
Y = ('0.2', '0.6', '0.4'); base = years(*map(pic, Y))
eq('7.10', green_score(*base), (5000, 0, 1, 0)); eq('7.10', green_score(*years(*map(pic, ('0.2', '0.4', '0.6')))), (10000, 0, 1, 0)); eq('7.10', green_score(*years(*map(pic, ('0.6', '0.4', '0.2')))), (0, 0, 1, 0))
eq('7.11', green_score(*years((2, 3, 2, 0), (1, 4, 0, 0), (3, 7, 3, 0))), (2500, 0, 1, 0))
eq('7.12', green_score(*years((2, 3, M, 0), (1, 4, M, 0), (3, 7, M, 0))), (5000, 0, 1, 0)); eq('7.12', green_score(*years((2, 3, M, 0), (1, 4, M, 0), (3, 7, M, 0)), one='none'), (M, 1, 0, 0))
eq('7.13', green_score(*years(*map(pic, ('0.4',) * 3))), (M, 1, 0, 0)); eq('7.13', green_score(*years(*map(pic, ('0.4',) * 3)), flat='zero'), (0, 0, 1, 0)); eq('7.13', green_score(*years(pic('0.4')), flat='zero'), (M, 1, 0, 0)); eq('7.13', green_score(*years(pic('0.4')), flat='zero', least=1), (0, 0, 1, 0))
eq('7.14', green_score(*years(*map(pic, ('0.2', '0.6', 'M')))), (M, 1, 0, 0)); eq('7.14', green_score(*years(*map(pic, ('0.2', 'M', '0.4')))), (10000, 0, 1, 0)); eq('7.14', green_score(*years(*map(pic, ('0.2', 'M', '0.4'))), least=3), (M, 1, 0, 0))
A, B_, C = [pic(v) for v in Y], [pic('0'), pic('0.6'), pic('0.2')], [pic('M')] * 3; d3, _, _, w3 = base          # 1/2, 1/3, missing
eq('7.15', green_score(d3, [A, B_], [1, 1], w3), (4166, 0, 2, 0)); eq('7.15', green_score(d3, [A, B_], [1, 1], w3, how='nearest'), (4167, 0, 2, 0)); eq('7.15', green_score(d3, [A, B_], [3, 1], w3), (4583, 0, 4, 0)); eq('7.15', green_score(d3, [A, C], [1, 3], w3), (5000, 0, 1, 0)); eq('7.15', green_score(d3, [A, C], [1, 3], w3, gone='zero'), (1250, 0, 1, 0)); eq('7.15', green_score(d3, [C, C], [1, 3], w3, gone='zero'), (M, 1, 0, 0))
cl = [pic('0.2'), pic('0.6', q=1), pic('0.4')]
eq('7.16', green_score(*years(*cl)), (5000, 0, 1, 0)); eq('7.16', green_score(*years(*cl), past_clouds='leave'), (10000, 0, 1, 0)); eq('7.16', green_score(*years(*cl), clouds='never'), (10000, 0, 1, 0))
cs = [pic('0.2'), pic('0.4'), pic('0.6', q=1)]
eq('7.17', green_score(*years(*cs)), (10000, 0, 1, 1)); eq('7.17', green_score(*years(*cs), past_clouds='leave'), (10000, 0, 1, 1)); eq('7.17', green_score(*years(*cs), clouds='never'), (M, 1, 0, 0)); eq('7.17', green_score(*years(*cs), clouds='all'), (10000, 0, 1, 0))
two_ = ([0, 8, 16, 24], [[pic('0.2'), pic('0.6'), pic('0.2'), pic('0.6', q=4)]], [1], [(0, 8), (8, 16), (16, 32)])
eq('7.18', green_score(*two_), (0, 0, 1, 0)); eq('7.18', green_score(*two_, clouds='all'), (10000, 0, 1, 0)); eq('7.18', green_score(*two_, clouds='all', figure='mean'), (5000, 0, 1, 0))
for v, w in ((0, True), (3, True), (8, True), (1, False), (2, False), (4, False), (1024, False), (65535, False), (M, False)): eq('7.19', is_clear(v), w)
def shifted(d, **k): return green_score([0, 8, d], [[pic('0.2'), pic('0.6'), pic('0.4')]], [1], [(0, 8), (8, 16), (24, 32)], **k)[1]
eq('7.20', [shifted(20), shifted(19), shifted(28), shifted(29), shifted(20, inside='start'), shifted(24, inside='start'), shifted(31, inside='start'), shifted(32, inside='start')], [0, 1, 0, 1, 1, 0, 0, 1])
eq('7.21', green_score(*years(pic('0.2'), (-1, 3, -1, 0), pic('0.4'))), (10000, 0, 1, 0)); eq('7.21', green_score(*years(pic('0.2'), (4000, 16000, 4000, 0), pic('0.4'))), (5000, 0, 1, 0)); eq('7.21', green_score(*years(pic('0.2'), (4001, 16001, 4001, 0), pic('0.4'))), (10000, 0, 1, 0)); eq('7.21', green_score(*years(pic('0.2'), (0, 0, 0, 0), pic('0.4'))), (10000, 0, 1, 0)); eq('7.21', green_score(*years(pic('0.2'), (0, 0, 0, 0), pic('0.4')), zero='zero'), (10000, 0, 1, 0)); eq('7.21', green_score(*years(pic('0.4'), (0, 0, 0, 0), pic('0.2')), zero='zero'), (5000, 0, 1, 0))
eq('7.22', green_score(*years((2, 3, 2, 0), (1, 4, 1, 0), (3, 7, 3, 0)), water='green'), (5000, 0, 1, 0)); eq('7.22', green_score(*years((2, 3, 2, 0), (1, 4, 1, 0), (1, 4, 1, 0)), water='green'), (0, 0, 1, 0))

one_day = [(1, [5])]; W1 = [(1, 2)]
no('7.23', 'Size', rain_score, [], [], (0, 1), W1); no('7.23', 'Size', rain_score, [], [1], (0, 1), []); no('7.23', 'Size', rain_score, [], [1], (0, 1), W1 * 201); no('7.23', 'Window', rain_score, [], [1], (0, 0), W1); no('7.23', 'Window', rain_score, [], [1], (0, 367), W1); no('7.23', 'Window', rain_score, [], [1], (0, 1), W1 + [(84005, 84006)])
no('7.24', 'Day', rain_score, one_day * 2, [1], (0, 1), W1); no('7.24', 'Rain', rain_score, [(900, [10**7 + 1])], [1], (0, 1), W1); no('7.24', 'Rain', rain_score, [(900, [M, -1])], [1, 0], (0, 1), W1); no('7.24', 'Weight', rain_score, [], [0], (0, 1), W1); no('7.24', 'Least', rain_score, [], [1], (0, 1), W1, least=1); no('7.24', 'Scale', rain_score, [], [1], (0, 1), W1, scale=(1001, 1)); no('7.24', 'Scale', rain_score, [], [1], (0, 1), W1, 'deviation', scale=(1001, 1))
no('7.25', 'Size', green_score, [], [], [], [(0, 1)]); eq('7.25', green_score([], [[]], [1], [(0, 1)]), (M, 1, 0, 0)); no('7.25', 'Size', green_score, [], [[]], [1], []); no('7.25', 'Size', green_score, list(range(1001)), [[(M, M, M, M)] * 1001] * 1000, [1] * 1000, [(0, 1)]); no('7.25', 'Window', green_score, [], [[]], [1], [(0, 1)], inside=9); no('7.25', 'Window', green_score, [], [[]], [1], [(5, 5)])
o = lambda *v: ([900], [[v]], [1], [(0, 1)])
no('7.26', 'Day', green_score, [8, 8], [[(M,) * 4] * 2], [1], [(0, 1)]); no('7.26', 'Band', green_score, *o(M, M, 32768, M)); no('7.26', 'Band', green_score, [], [[]], [1], [(0, 1)], limits=(1, 0)); no('7.26', 'Quality', green_score, *o(M, M, M, 65536)); no('7.26', 'Quality', green_score, *o(M, M, M, -1), clouds='all'); no('7.26', 'Weight', green_score, [], [[]], [0], [(0, 1)]); no('7.26', 'Least', green_score, [], [[]], [1], [(0, 1)], least=0); no('7.26', 'Scale', green_score, [], [[]], [1], [(0, 1)], scale=(1, 0)); no('7.26', 'Band', green_score, *o(32768, M, M, 65536))
print(count, 'answers checked')
