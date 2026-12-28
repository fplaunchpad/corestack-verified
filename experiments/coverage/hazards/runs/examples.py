"""The examples of ../rule.md, worked out by rule.py. Run with any Python 3; it checks every figure that is written there."""
from rule import M, Refused, areas, balance, fires, forest, levels, pixel, CODE


def same(name, have, want):
    print(f'{name:38} {have}'); assert have == want, (name, want)


def run(trees, **k): return forest(trees, dict(CODE, end=len(trees), **k))


same('1 balance', balance([12_500, 0, M, 100_000], [140_000, 96_000, 50_000, M]), [-127_500, -96_000, M, M])
a = dict(CODE, stop=4)
same('2 z', levels([0, 0, 0, 10], a), ([-577, -577, -577, 1732], ['N', 'N', 'N', 'E']))
same('2 z, spread 1', levels([0, 0, 0, 10], dict(a, spread=1)), ([-500, -500, -500, 1500], ['N', 'N', 'N', 'E']))
same('2 z at the limit', levels([0, 10, 0, 10], a), ([-1000, 1000, -1000, 1000], ['O'] * 4))
same('2 z, a year after the window', levels([0, 0, 0, 10, 100, M], a), ([-577, -577, -577, 1732, 22517, M], ['N', 'N', 'N', 'E', 'E', 'U']))
same('2 z, all equal', levels([7, 7, 7, 7, 900], a), ([M] * 5, ['U'] * 5))
same('2 z, one value', levels([M, M, M, 4], a), ([M] * 4, ['U'] * 4))
same('3 above', levels([15_000, 15_001, M], dict(CODE, way=1, edge=15_000)), ([M] * 3, ['N', 'E', 'U']))
same('3 below', levels([-1_000_000, -1_000_001], dict(CODE, way=2, edge=-1_000_000)), ([M] * 2, ['N', 'E']))
same('3 given z', levels([1_000_001, 1_000_000, 999_999, -999_999, -1_000_000, M], dict(CODE, way=3, edge=1_000_000)), ([M] * 6, ['E', 'O', 'N', 'N', 'O', 'U']))
same('4 trees', run([1, 0, 0, 0, 0, 1])[1], (6, 1, 6))
same('4 trees, five years without', run([1, 0, 0, 0, 0, 0, 1])[1], (3, 5, 7))
same('4 trees, fill 1', run([1, 0, 0, 0, 0, 1], fill=1)[1], (1, 6, 6))
same('4 trees, fill 1, two years', run([1, 0, 0, 1], fill=1)[1], (4, 1, 4))
same('4 trees, fill 1, three years', run([1, 0, 0, 0, 1], fill=1)[0], [True, False, True, False, True])
same('4 trees, fill 1, one gap', run([0, 1, 1, 0, 1, 0], fill=1)[1], (0, 0, 0))
same('4 lost', run([1, 1, 1, 0, 0, 0])[1], (0, 0, 0))
same('4 lost, latest 1', run([1, 1, 1, 0, 0, 0], latest=1)[1], (5, 1, 5))
same('4 lost at the end', run([1, 1, 1, 0, 0])[1], (5, 1, 5))
same('4 missing', run([1, M, 1])[1], (3, 1, 3))
same('4 none', run([0, 0])[1], (0, 0, 0))
wind = dict(way=1, edge=10)
one = lambda ye, yn, **k: pixel([0, 0, 20], [1, 1, 1], [400_000, 600_000, ye, yn], **dict(wind, **k))
for name, ye, yn, want in (('5 drop', 400_000, 450_000, (4, -5000, -2000, 1, 2)), ('5 worse', 400_000, 400_000, (4, -5000, -1000, 1, 1)), ('5 recovers', 400_000, 500_000, (4, -5000, 100_000_000, 1, 4)),
                           ('5 at 95%', 475_000, 1, (4, -20_000, M, 2, 0)), ('5 below 95%', 474_999, 475_000, (4, -19_999, -1000, 1, 3)), ('5 equal', 500_000, 0, (4, 500_000_000, M, 3, 0)),
                           ('5 at 105%', 525_000, 0, (4, 20_000, M, 4, 0)), ('5 recovers to 105%', 0, 525_000, (4, -1000, 20_000, 1, 5)), ('5 no next year', 400_000, M, (3, M, M, M, M)), ('5 no event year', M, 400_000, (3, M, M, M, M))):
    same(name, one(ye, yn)['years'][2], want)
r = pixel([0, 0, 0, 20], [1] * 4, [500_000, 500_001, 500_001, 500_000, 500_000], **wind)
same('6 mean 500000 2/3', (r['base'], r['years'][3]), (500_001, (4, -500_000_667, M, 2, 0)))
r = pixel([0, 0, 0, 0, 20], [0, 0, 0, 1, 1], [200_000, 200_000, 500_000, 500_000, 450_000, 500_000], reach=0, **wind)
same('7 farmland before', (r['run'], r['base'], r['years'][4]), ((2, 4, 5), 500_000, (4, -10_000, 50_000_000, 1, 4)))
r = pixel([0, 0, 0, 0, 20], [0, 0, 0, 1, 1], [200_000, 200_000, 500_000, 500_000, 450_000, 500_000], reach=0, always=1, **wind)
same('7 farmland before, always 1', (r['base'], r['years'][4]), (350_000, (4, 3500, M, 4, 0)))
same('8 no baseline', (lambda r: (r['base'], r['count'], r['years']))(pixel([20, 20], [1, 1], [5, 5, 5], **wind)), (M, 0, [(3, M, M, M, M)] * 2))
same('8 baseline of 0', pixel([0, 20], [1, 1], [0, 5, 5], **wind)['years'][1], (3, M, M, M, M))
same('8 least 3', one(400_000, 450_000, least=3)['years'][2], (3, M, M, M, M))
r = pixel([0, 20, 20, 20, M, 0], [1] * 6, [500_000, 400_000, 400_000, 490_000, 500_000, 500_000, 500_000], **wind)
same('9 three events', ([v[0] for v in r['years']], [v[3:] for v in r['years'] if v[0] == 4], r['mean']), ([2, 4, 4, 4, 1, 2], [(1, 1), (1, 3), (2, 0)], (1, 2)))
r = pixel([0, 20, 0, 20], [1] * 4, [500_000, 400_000, 500_000, 480_000, 500_000], **wind)
same('9 half goes up', ([v[3:] for v in r['years'] if v[0] == 4], r['mean']), ([(1, 4), (2, 0)], (2, 4)))
same('9 no loss, no event', (one(500_000, 0)['mean'], pixel([0], [1], [5, 5], **wind)['mean']), ((3, 0), (M, M)))
n = (M,) * 4
have = areas(2, [1, 1, 1, 1, 0], [9_000_000, 9_000_000, 9_004_999, 9_000_000, 9_000_000], [[(4, -5000, -2000, 1, 2)], [(4, -20_000, M, 2, 0)], [(3,) + n], [(0,) + n], [(4, 1, 1, 1, 1)]])
same('10 areas', have, [[dict(state=[900, 0, 0, 900, 1800], q=[900, 900, 0, 0], s=[0, 900, 0, 0, 0])], [dict(state=[M] * 5, q=[M] * 4, s=[M] * 5)]])
same('11 fires', fires([0, 1000, M, 351], [0, 3, M, 1]), (33_775, 1000, 1000))
same('11 fires, blank 0', fires([0, 1000, M, 351], [0, 3, M, 1], 0), (45_033, 1000, 1333))
same('11 fires, none known', fires([M], [M]), (M, M, M))
for name, f in (('no years', lambda: pixel([], [], [5])), ('short list', lambda: pixel([1], [1], [5])), ('window', lambda: pixel([1], [1], [5, 5], stop=2)), ('negative rain', lambda: pixel([-1], [1], [5, 5]))):
    try: f(); assert False
    except Refused: print('12 refused:', name)
