"""The rule against the project's local functions, on made-up maps in files. Needs rasterio and geopandas."""
import contextlib, io, os, pathlib, tempfile
import numpy as np
import common
module = common.ready()
import geopandas as gpd, rasterio
from rasterio.transform import Affine
from shapely.geometry import box
import rule as R
from rule import M, NONE
L = module('computing.tree_health.ltp_stp.generate_ltp_stp_local'); C = module('computing.tree_health.ltp_stp.generate_ltp_stp_change_local')
O = module('computing.tree_health.local.overall_change_local'); D = module('computing.tree_health.local.ccd_local'); H = module('computing.tree_health.local.canopy_height_local')
rng = np.random.default_rng(5); TMP = tempfile.TemporaryDirectory(); T = pathlib.Path(TMP.name)
S = 8.983152841195215e-05; X, Y = 77.8686638, 13.7177235
quiet = lambda: contextlib.redirect_stdout(io.StringIO())


def write(name, a, step=S, nodata=0, dtype='uint8', x=X, y=Y):
    p = T / name; p.parent.mkdir(parents=True, exist_ok=True)
    with rasterio.open(p, 'w', driver='GTiff', height=a.shape[0], width=a.shape[1], count=1, dtype=dtype, nodata=nodata, crs='EPSG:4326', transform=Affine(step, 0, x, 0, -step, y)) as d: d.write(a.astype(dtype), 1)
    return str(p)
def read(p):
    with rasterio.open(p) as d: return d.read(1).astype(int)
def area(shape, step=S, x=X, y=Y): return gpd.GeoDataFrame({'Name': ['d']}, geometry=[box(x, y - shape[0] * step, x + shape[1] * step, y)], crs='EPSG:4326')
def clumps(H_, W_, codes, p, size):
    """a map of classes in clumps, so that patches of all sizes occur"""
    a = rng.choice(codes, (H_ // size + 1, W_ // size + 1), p=p).repeat(size, 0).repeat(size, 1)[:H_, :W_].copy()
    n = rng.random((H_, W_)) < .12; a[n] = rng.choice(codes, n.sum(), p=p); return a


def ltp(years, scale, name='run'):
    paths = [write(f'{name}/lulc_{k}.tif', y) for k, y in enumerate(years)]; out = T / name / 'out'; out.mkdir(exist_ok=True)
    src = [rasterio.open(p) for p in paths]
    with quiet():
        L.generate_district_tiff('Z', area(years[0].shape), ['d'], src, str(out), 2017, scale)
        tree = L.get_lulc_mode(src, area(years[0].shape), scale)[0]
    [s.close() for s in src]
    return tree.astype(int), read(out / 'ltp_2017_Z_d.tif') if (out / 'ltp_2017_Z_d.tif').exists() else np.full(tree.shape, 255)


if __name__ == '__main__':
    codes, p = [6, 13, 8, 10, 12, 7, 0], [.25, .08, .25, .15, .15, .1, .02]
    for scale in (10, 25):
        n = trees = ties = sizes = wrong = 0; near = []
        for k in range(12):
            base = clumps(200, 200, codes, p, 5 if k % 2 else 8); years = []
            for _ in range(3):
                y = base.copy(); q = rng.random(y.shape) < .25; y[q] = rng.choice(codes, q.sum(), p=p); years.append(y)
            tree, size = ltp(years, scale, f'ltp{scale}_{k}')
            v = np.where((years[0] == years[1]) | (years[0] == years[2]), years[0], years[1])
            if scale == 10: mine, tie = R.usual_map(*years, 'class'), np.zeros(v.shape, bool)
            else:
                mine, tie = R.both_steps(*years, 'class'); assert not (size[mine.shape[0]:] != 255).any() and not (size[:, mine.shape[1]:] != 255).any()
                tree, size = tree[:mine.shape[0], :mine.shape[1]], size[:mine.shape[0], :mine.shape[1]]      # the code can have an empty row more
            n += tree.size; ties += int(tie.sum()); trees += int(((mine == 1) != (tree == 1))[~tie].sum())
            step = S * scale / 10; w, h, a = R.ground(Y, step, step, tree.shape[0])
            got = R.patches(tree, w, h, a)[0]; code = np.where(size == 255, 2, size)      # on the project's own trees
            wrong += int((got != code).sum()); sizes += int((tree == 1).sum())
        print(f'215 to 217 on {scale} m: {n} pixels, trees differ in {trees} without a tie, {ties} ties; size of {sizes} tree pixels differs in {wrong}')

    # 218
    a, b = rng.choice([0, 1, 255], (300, 300)), rng.choice([0, 1, 255], (300, 300))
    for y, m in ((1, a), (2, b)): write(f'25/ltp_{y}/EPAHR/ltp_{y}_EPAHR.tif', m, S * 2.5, 255, 'int16')      # with numpy 2 the code cannot read bytes; the project pins 1.26
    C.LOCAL_OUTPUT_BASE_DIR = str(T)
    with quiet(): C.generate_ltp_stp_change_local(None, 1, 2)
    got, us = read(T / 'ltp_change_1_2/ltp_change_1_2_EPAHR.tif'), R.change(np.where(a == 255, 2, a), np.where(b == 255, 2, b))
    print('218:', got.size, 'pixels, different', int((np.where(us == 8, 255, us) != got).sum()))

    # 213 on one grid of 25 m
    st = S * 2.5; codes = [NONE, -2, -1, 0, 1, 2, 3, 4, 5]
    he, lo, ga = rng.choice(codes, (300, 300)), rng.integers(0, 6, (300, 300)), rng.integers(0, 6, (300, 300))
    out = T / 'overall.tif'
    O._build_overall_change_raster(write('h.tif', he, st, NONE, 'int16'), write('l.tif', lo, st, NONE, 'int16'), write('g.tif', ga, st, NONE, 'int16'), area(he.shape, st), out)
    us = R.overall(lo, ga, np.where(he == NONE, M, he)); print('213:', us.size, 'pixels, different', int((us != read(out)).sum()))

    # 212 on one grid of 25 m, and with land cover of 10 m
    for name, mod, f, k, v in (('density', D, '_clip_and_mask_ccd', 3, 2), ('height', H, '_clip_and_mask_ch', 4, 3)):
        c = rng.integers(0, k, (100, 100)); c[rng.random(c.shape) < .1] = 255; path = write(name + '.tif', c, st, 255); val = np.where(c == 255, M, c)
        for l, lc in (('25 m', rng.choice([6, 13, 8, 12, 0], (100, 100))), ('10 m', clumps(250, 250, [6, 13, 8, 10, 12, 0], [.3, .1, .2, .2, .18, .02], 4))):
            getattr(mod, f)(path, write('lc.tif', lc, st if l == '25 m' else S), area(c.shape, st), out)
            t, tie = (np.where(lc == 0, M, np.isin(lc, (6, 13))), np.zeros(c.shape, bool)) if l == '25 m' else R.coarser(lc, 'class')
            us = R.canopy(val, t, v); us = np.where((us == NONE) | (us == M), 255, us); print(f'212 {name}, land cover of {l}: {us.size} pixels, different {int(((us != read(out)) & ~tie).sum())}, ties {int(tie.sum())}')
