"""Works out every example of ../rule.md, compares `figures` with `fast` on 3,000 random tables, and tries what is refused."""
import random
import numpy as np
import rule, tables
from rule import M

A = 10**6                                    # 100 m2 in cm2
one = tables.one
def go(n, title, maps, table, ids=None, rows=None, w=None, pick=None):
    ids = ids or [1] * len(maps[0]); rows = rows or [A]; width = len(ids) // len(rows); w = w or max(ids)
    out = rule.figures(w, rows, width, ids, maps, table)
    assert out == rule.fast(w, np.repeat(np.array(rows)[:, None], width, 1), np.array(ids).reshape(len(rows), width), [np.array(m).reshape(len(rows), width) for m in maps], table)
    print(f'{n}. {title}')
    for i, (whole, figs) in enumerate(out, 1):
        for k, f in enumerate(figs):
            if pick is None or k in pick: print(f'     watershed {i}, whole {whole}, figure {k}: area {f[0]}, open {f[1]}, below {f[2]}, share {f[3]}')


area, ALL = tables.area, tables.ALL
crop = lambda j: ('all', [(j, tables.CROP)])
go(1, 'one class', [[8, 8, 6, M]], ([M], [area(tables.single(0, 8), ALL)]))
go(2, 'the same with fill 0', [[8, 8, 6, M]], ([0], [area(tables.single(0, 8), ALL)]))
go(3, 'rows of different area, two watersheds, one pixel outside, the third without a pixel', [[8, 6, 8, 8, 8, 6]], ([M], [area(crop(0), ALL)]), [1, 1, 0, 1, 2, 2], [A, A - 7], 3)
go(4, 'ever in three years, with gaps', [[8, 6, 6, 6], [6, 10, 6, M], [M, 6, 6, 6]], ([M] * 3, [area(('any', [(j, tables.CROP) for j in range(3)]))]))
go(5, 'intensity of three years', [[8, 9, 10, 6], [11, 11, 11, 6], [6, 6, 6, 6]], tables.crops(3), pick=(0, 6, 12, 18))
go(6, 'never a crop', [[6, 6], [7, 1]], tables.crops(2), pick=(0, 6, 12))
go(7, 'intensity with a gap in the second year', [[11, 11], [11, M]], tables.crops(2), pick=(0, 6, 12))
go(8, 'gain of forest', [[0, 0, 0, 0, 1, M], [1, 1, 1, 0, 1, 1], [1, 0, M, 1, 0, 0]], tables.GAIN)
go(9, 'loss and degradation, in the watershed and its fringe', [[6, 7, 6, 3, 6], [-1, -1, 0, -1, -1], [1, 1, 1, 1, M], [1, M, M, 1, 1]], tables.FRINGE)
go(10, 'no fringe', [[6], [-1], [1], [M]], tables.FRINGE, pick=(0, 1, 3))
go(11, 'trees among shrubs', [[1, 1, 1, 1, 2, 0], [0, 0, 0, 1, 0, 0], [6, 6, 6, 6, 12, 12], [8, 6, 13, 6, 7, 12]], tables.SHRUBS, pick=(0, 1, 2, 3, 4, 10, 12, 13))
go(12, 'change of trees', [[-2, -1, 0, 3, 4, 5, M]], tables.CHANGE)
go(13, 'crops, trees and shrubs, most frequent class', [[8, 11, 6, 12, 13, 5, M]], tables.SOIL)
go(14, 'stream order', [[1, 1, 3, M, M, M]], tables.STREAMS, pick=(0, 1, 2))
go(15, 'rounding of a share: 1 of 3, 2 of 3; areas 1 and 1,999,999', [[8, 6, 6]], ([M], [area(crop(0), ALL), area(tables.single(0, 6), ALL)]))
go('15b', 'a half', [[8, 6]], ([M], [area(crop(0), ALL)]), [1, 1], [1, 1999999])
go(16, 'no test: "all" takes every pixel, "any" takes none', [[8, M]], ([M], [area(('all', [])), area(('any', []))]))
go(17, 'a share counts only pixels that are below', [[8, 8, 6], [1, M, 1]], ([M, 0], [area(crop(0), ('all', [(1, one(1))]))]))
go(18, 'two terms that hold on one pixel', [[8, 6]], ([M], [([(1, crop(0)), (2, tables.single(0, 8))], ALL)]))
print('19. refused')
ok = dict(w=1, rows=[A], width=1, ids=[1], maps=[[8]], table=([M], [area(ALL)]))
for name, ch in {'id 2 of 1': dict(ids=[2]), 'class 40,000': dict(maps=[[40000]]), 'area 0': dict(rows=[0]), 'two ids for one pixel': dict(ids=[1, 1]), 'map that is not there': dict(table=([M], [area(tables.single(1, 8))])),
                 'range 9 to 8': dict(table=([M], [area(('all', [(0, [(9, 8)])]))])), 'no range': dict(table=([M], [area(('all', [(0, [])]))])), 'weight 0': dict(table=([M], [([(0, ALL)], None)])), 'no figure': dict(table=([M], [])),
                 'whole area above 10^16': dict(rows=[10**11] * 100001, ids=[1] * 100001, maps=[[8] * 100001])}.items():
    try: rule.figures(**{**ok, **ch}); print('    ', name, ': accepted')
    except rule.Refused as e: print('    ', name, ': refused')

r = random.Random(5); n = 0
def sel(K): return r.choice(('all', 'any')), [(r.randrange(K), sorted((min(a, b), max(a, b)) for a, b in [(r.randint(-2, 4), r.randint(-2, 4)) for _ in range(r.randint(1, 2))])) for _ in range(r.randint(0, 3))]
for _ in range(3000):
    K, W, H, D = r.randint(1, 3), r.randint(1, 3), r.randint(1, 3), r.randint(1, 4)
    maps = [[r.choice([M, -2, -1, 0, 1, 2, 3, 4]) for _ in range(H * D)] for _ in range(K)]; ids = [r.randint(0, W) for _ in range(H * D)]
    rows = [r.randint(1, 10**r.randint(1, 11)) for _ in range(H)]
    t = ([r.choice([M, M, 0, 3]) for _ in range(K)], [([(r.randint(1, 10), sel(K)) for _ in range(r.randint(1, 3))], r.choice([None, sel(K)])) for _ in range(3)])
    a = rule.figures(W, rows, D, ids, maps, t); b = rule.fast(W, np.repeat(np.array(rows)[:, None], D, 1), np.array(ids).reshape(H, D), [np.array(m).reshape(H, D) for m in maps], t)
    assert a == b; n += 1
    # filling the gaps in any way keeps each figure of one term with weight 1 between area and area + open
    filled = [[r.randint(-2, 4) if v == M else v for v in m] for m in maps]
    plain = (t[0], [([(1, f[0][0][1])], None) for f in t[1]]); plain2 = ([M] * K, plain[1])
    for x, y in zip(rule.figures(W, rows, D, ids, maps, plain2), rule.figures(W, rows, D, ids, filled, plain2)):
        for p, q in zip(x[1], y[1]): assert p[0] == q[0] == M or p[0] <= q[0] <= p[0] + p[1]
print(n, 'random tables: both forms agree, and filled gaps stay between area and area + open')
