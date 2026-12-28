"""The rule against the project's Earth Engine functions, on made-up maps and the stand-in. Needs shapely."""
import contextlib, io, types
from unittest.mock import patch
import numpy as np, shapely
import common, stand_in as E
module = common.ready(E.ee)
import rule as R
from rule import M, NONE
F = module('computing.forest_fringe.forest_fringe'); U = module('computing.forest_fringe.forest_fringe_utils')
T = module('computing.tree_in_grassland.tree_in_grassland_utils'); O = module('computing.tree_health.gee.overall_change'); C = module('computing.tree_health.gee.ccd'); H = module('computing.tree_health.gee.canopy_height')
rng = np.random.default_rng(8); quiet = lambda: contextlib.redirect_stdout(io.StringIO())
image = lambda a: E.Image(np.where(a == M, 0, a), a != M)
back = lambda i: np.where(i.m, i.v, M).astype(int)
whole = lambda: E.Geometry(shapely.box(0, -E.G['shape'][0] * E.G['h'], E.G['shape'][1] * E.G['w'], 0))


def clumps(shape, codes, p, size, noise=.1):
    a = rng.choice(codes, (shape[0] // size + 1, shape[1] // size + 1), p=p).repeat(size, 0).repeat(size, 1)[:shape[0], :shape[1]].copy()
    n = rng.random(shape) < noise; a[n] = rng.choice(codes, n.sum(), p=p); return a


def modal(years):
    U.PAN_INDIA_LULC_V4_DATASET = 'lulc_'
    for y, a in zip((2017, 2018, 2019), years): E.ASSET[f'lulc_{y}_{y + 1}'] = image(np.where(a == 0, M, a))
    return U.load_tree_mode()


def ground(): h, w = E.G['h'], E.G['w']; n = E.G['shape'][0]; return np.full(n, round(w * 1000)), np.full(n, round(h * 1000)), np.full(n, round(w * h * 1e4))


def fringe_layer(tree, sheds, loss=None, change=None):
    """runs the whole task on watersheds; gives the area of the ring of each, in ha"""
    kept = []; z = np.zeros(E.G['shape'])
    with patch.object(F, 'load_tree_mode', lambda: image(np.where(tree == 1, 1, M))), patch.object(F, 'load_ltp_change', lambda: E.Image(z if loss is None else loss)), \
         patch.object(F, 'load_overall_change', lambda: E.Image(z if change is None else change)), patch.object(F, 'GEE_PATHS', {'MWS': {'GEE_ASSET_PATH': ''}}), \
         patch.object(F, 'get_gee_dir_path', lambda *a, **k: ''), patch.object(F, 'is_gee_asset_exists', lambda a: False), \
         patch.object(F, 'export_vector_asset_to_gee', lambda fc, *_: kept.append(fc)), patch.object(F, '_save_to_db_and_sync_to_geoserver', lambda **k: None), quiet():
        F.generate_forest_fringe_degradation(None, roi=E.Features([E.Feature(E.Geometry(g), {'uid': k}) for k, g in enumerate(sheds)]), asset_suffix='x', asset_folder_list=[])
    return kept[0].f


if __name__ == '__main__':
    # 206
    E.G.update(shape=(300, 300)); y = [rng.integers(0, 14, (300, 300)) for _ in range(3)]
    got, us = back(modal(y)), R.usual_map(*y, 'tree'); known = sum((a > 0).astype(int) for a in y)
    print(f'206: {us.size} pixels, different {int((((got == 1) != (us == 1)) & (known == 3)).sum())} of {int((known == 3).sum())} with three known years; with a gap {int(((got == 1) != (us == 1)).sum())} of {int((known < 3).sum())}, all with one known year: {bool((known[(got == 1) != (us == 1)] == 1).all())}')

    # 207, each large patch by the project's make_fringe, a pixel in the ring when its centre is
    n = bad = trees = 0
    for k in range(30):
        E.G.update(shape=(45, 45), w=rng.uniform(22, 31), h=rng.uniform(29, 31)); t = clumps((45, 45), [1, 0], [.62, .38], int(rng.integers(3, 9)), .06)
        w, h, a = ground(); E.G.update(w=w[0] / 1000, h=h[0] / 1000); a = np.full(45, round(E.G['w'] * E.G['h'] * 1e4))
        big = image(np.where(t == 1, 1, M)).reduceToVectors(geometry=None, eightConnected=True).filter(E.ee.Filter.area(10000, 1e13)); got = np.zeros(t.shape, bool)
        for p in big.f: got |= E.inside(U.make_fringe(p).geometry().g)
        size, ring = R.patches(t, w, h, a); n += t.size; trees += int((size == 1).sum()); bad += int((got != (ring == 1)).sum())
    print(f'207: {n} pixels, {trees} in large patches, ring different in {bad}')

    # 209, away from the border of the tile
    n = bad = 0
    for k in range(20):
        E.G.update(shape=(60, 60), w=round(rng.uniform(24, 31), 3), h=round(rng.uniform(29.5, 30), 3)); c = clumps((60, 60), [6, 13, 12, 8, 0], [.18, .05, .55, .2, .02], int(rng.integers(2, 7)))
        got = back(T.tree_context_all(E.Image(c), whole())); w, h, _ = ground(); us = R.context(np.where(c == 0, 8, c), w, h, 0); s = np.s_[9:-9, 9:-9]; n += got[s].size; bad += int((got != us)[s].sum())
    print(f'209: {n} pixels, different {bad}')
    ctx = [rng.integers(0, 3, (60, 60)) for _ in range(3)]; print('210:', 3600, 'pixels, different', int((back(E.Images([E.Image(x) for x in ctx]).reduce('mode')) != R.usual_context(*ctx)).sum()), '(the mode is that of the stand-in)')

    # 213
    E.G.update(shape=(300, 300)); codes = [M, -2, -1, 0, 1, 2, 3, 4, 5]; he, lo, ga = (rng.choice(x, (300, 300)) for x in (codes, [M, 0, 1, 2, 3, 4, 5], [M, 0, 1, 2, 3, 4, 5]))
    E.ASSET.update({'change_x_Deforestation_2017_2025': image(lo), 'change_x_Afforestation_2017_2025': image(ga)}); P = {'MWS': {'GEE_ASSET_PATH': ''}}
    with patch.object(O, 'GEE_PATHS', P), patch.object(O, 'get_gee_dir_path', lambda *a, **k: ''): got = back(O.mask_raster('MWS', [], 'x', image(he), 2017, 2024))
    us = R.overall(np.where(lo == M, 0, lo), np.where(ga == M, 0, ga), he); print('213:', us.size, 'pixels, different', int((np.where(us == NONE, M, us) != got).sum()), 'with missing loss and gain read as 0')

    # 212
    for name, mod, task, const, k, v in (('density', C, 'tree_health_ccd_raster', 'CCD_RASTER', 3, 2), ('height', H, 'tree_health_ch_raster', 'CH_RASTER', 4, 3)):
        val, lc, kept = rng.integers(0, k, (300, 300)), rng.integers(0, 14, (300, 300)), []; val[rng.random(val.shape) < .1] = M
        roi = E.Features([E.Feature(whole(), {})]); E.ASSET.update({'c_2020': [image(val)], 's_b_2020-07-01_2021-06-30_LULCmap_10m': E.Image(lc), 'filtered_mws_s_b_uid': [], 'roi': roi})
        with patch.object(mod, const, 'c_'), patch.object(mod, 'GEE_PATHS', P), patch.object(mod, 'get_gee_dir_path', lambda *a, **q: ''), patch.object(mod, 'valid_gee_text', lambda x: x), patch.object(E.ee, 'FeatureCollection', lambda *_: roi), \
             patch.object(mod, 'is_gee_asset_exists', lambda a: False), patch.object(mod, 'export_raster_asset_to_gee', lambda image, **q: kept.append(image)), patch.object(mod, 'check_task_status', lambda *_: None), quiet():
            getattr(mod, task)(None, state='a', district='s', block='b', start_year=2020, end_year=2020)
        us = R.canopy(val, np.isin(lc, (6, 13)), v); print(f'212 {name}:', us.size, 'pixels, different', int((np.where(us == NONE, M, us) != back(kept[0])).sum()))

    # 182
    while True:                                       # stand-ins for whatever libraries are not here
        try: A = module('computing.forest_additionality.GEE_Manager'); break
        except ModuleNotFoundError as e: common.load.stub(e.name)
    cls = next(x for x in vars(A).values() if isinstance(x, type) and hasattr(x, 'create_forest_cover_map'))
    g = rng.choice(R.GLC + [0, 250, 15], (300, 300)); E.ASSET['projects/sat-io/open-datasets/GLC-FCS30D/annual'] = [E.Image(g)]
    with patch.object(cls, 'get_district_roi', lambda *a: whole()), patch.object(E.Images, 'filter', lambda s, y: s), quiet(): got = back(cls.create_forest_cover_map(cls.__new__(cls), 's', 'd', 2020))
    us = np.vectorize(lambda x: R.glc(int(x)))(g); print('182:', us.size, 'pixels, different', int((got != us)[g != 0].sum()), 'without fill;', 'class 0, fill, gives', set(got[g == 0].tolist()), 'and the rule', set(us[g == 0].tolist()))
