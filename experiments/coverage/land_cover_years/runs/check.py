"""The rule against CoRE Stack's own functions: all histories of kinds, and random histories of classes."""
import itertools, sys
import numpy as np, project as P, rule as R
rng = np.random.default_rng(1); U = np.uint8
def cols(h): return [np.array(c, U) for c in zip(*h)]
v4 = P.v4()
# all 13^3 windows of the yearly rule with every crop class
h = list(itertools.product(R.CLASSES, R.CLASSES, (0, 8, 9, 10, 11), R.CLASSES)); c = cols(h)
got = v4.correct_block_incremental(*c)[0]
print('v4 one year:', len(h), 'cases, different', sum(int(g) != R.finish(*x) for g, x in zip(got, h)))
# every history of six kinds, with random crop and water classes
for name, h in (('all kinds', list(itertools.product(R.KINDS, repeat=6))), ('random classes', rng.choice(R.CLASSES, (200000, 6)).tolist())):
    h = [[int(rng.integers(2, 5)) if x == 2 and name[0] == 'a' else int(rng.integers(8, 12)) if x == 8 and name[0] == 'a' else x for x in y] for y in h]
    crop = rng.choice((0, 8, 9, 10, 11), (len(h), 6)).tolist()
    out = np.stack(v4.correct_block_6yr(cols(h), cols(crop)), 1).tolist()
    print('v4 six years,', name, len(h), 'different', sum(a != R.six(y, q) for a, y, q in zip(out, h, crop)))
# v3
K = (0, 1, 2, 6, 7, 8, 12); full = (0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12)
def v3(h, which, third=0):
    n = len(h[0]); crop = rng.choice((8, 9, 10, 11, 8, 9, 10, 11, 0), (len(h), n))
    out = P.v3_years(which, np.array(h).T, crop.T).T.tolist()
    return sum(a != R.v3(y, q, third) for a, y, q in zip(out, h, crop.tolist()))
for n in (3, 4, 5, 6):
    h = list(itertools.product(K, repeat=n))
    print('v3 of', n, 'years, all kinds', len(h), 'different: tehsil', v3(h, 'tehsil'), 'basin', v3(h, 'basin'))
for n in (7, 8, 9):
    h = rng.choice(full, (100000, n)).tolist(); g = [[8 if v == 1 else 1 if v == 2 else 6 for v in x] for x in rng.integers(1, 4, (50000, n))]
    print('v3 of', n, 'years, random', len(h + g), 'different: tehsil', v3(h + g, 'tehsil'), 'basin', v3(h + g, 'basin'))
y = np.array([[-1, 8, 8, 12, 8, 8, 8], [0, 8, 8, 12, 8, 8, 8]]); q = np.full(y.shape, 9)
print('a masked year and a year of 0, v3:', P.v3_years('tehsil', y.T, q.T).T.tolist())
# merge of the partial maps, through the v2 task
h = [x for x in itertools.product((-1, 0, 1), (-1, 0, 2, 3, 4), (-1, 0, 7), (-1, 0, 5, 6), (-1, 8, 9, 10, 11), (-1, 1, 5))]
a = np.array(h).T; im = [P.Image(np.maximum(x, 0), x >= 0) for x in a]
for path, name, args, y in (('tehsil_level/lulc_v2.py', 'generate_lulc_v2_tehsil', ('s', 'd', 't', 2018, 2018, 'a'), 2018), ('river_basin_lulc/lulc_v2_river_basin.py', 'lulc_river_basin_v2', (7, 2018, 2018), 2018)):
    f = getattr(P.load(path), name); o = P.run(f, *args, shape=a[0].shape, **{k: {y: i} for k, i in zip(('built', 'water', 'bare', 'plant', 'crop', 'usual'), im)})
    (o,) = o.values(); g = np.where(o.m, o.a, 0).tolist()
    print('merge', name, len(h), 'different', sum(x != R.merge(*q) for x, q in zip(g, h)))
# the year before 2017: the partial maps of 2017-18, the crop class of the year
    e = {k: {2017: i} for k, i in zip(('built', 'water', 'bare', 'plant', 'crop', 'usual'), im)}; own = rng.permutation(im[4].a); e['crop'][2015] = P.Image(own, own > 0)
    args = tuple(2015 if x == 2018 else x for x in args); o = P.run(f, *args, shape=a[0].shape, **e); (o,) = o.values(); g = np.where(o.m, o.a, 0).tolist()
    print('   for 2015', 'different', sum(x != R.merge(*q[:4], int(c) or -1, q[5]) for x, q, c in zip(g, h, own)))
