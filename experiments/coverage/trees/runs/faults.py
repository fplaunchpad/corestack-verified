"""The runs behind faults.md, with the project's own functions. Needs rasterio, geopandas and shapely; about a minute."""
import os
import numpy as np
import project_ee as PE                       # loads the project's code with the stand-in for Earth Engine
import stand_in as E
import project_local as PL
import rule as R
from rule import M, NONE
import shapely, rasterio
from unittest.mock import patch
quiet = PL.quiet; S = PL.S


def head(s): print('\n' + s)


head('1. three years 6, 8, 13 in each pixel')
E.G.update(shape=(10, 10), w=30., h=30.); y = [np.full((10, 10), c) for c in (6, 8, 13)]
print('   trees of the fringe layer:', int((PE.back(PE.modal(y)) == 1).sum()), 'of 100 pixels; of the patches, 10 m:', int(PL.ltp(y, 10, 'f1')[0].sum()), 'of 100')
one = np.array([[8, 6, 6, 8, 8], [13, 8, 13, 8, 8], [8, 13, 8, 8, 8], [8, 8, 8, 8, 8], [8, 8, 8, 8, 8]]); print('   one pixel of 25 m with 56% trees of classes 6 and 13, 44% single crop: tree =', PL.ltp([one] * 3, 25, 'f1b')[0][0, 0])

head('2. forest that is large, with less than 1 ha within 100 m of the watershed')
E.G.update(shape=(20, 40)); t = np.zeros((20, 40), int); t[8:10, 8:30] = 1          # 22 by 2 pixels, 3.96 ha
shed = shapely.box(0, -600, 300, 0)                                                   # its east edge crosses the forest
w, h, a = PE.ground(); ring = R.patches(t, w, h, a)[1]; mine = ((ring == 1) & E.inside(shed)).sum() * .09
print('   ring, ha: layer', round(PE.fringe_layer(t, [shed])[0].p['forest_fringe_area_in_ha'], 3), ' rule', round(float(mine), 3))
far = shapely.box(0, -600, 1200, 0); print('   the same forest in one watershed, area of the drawn ring:', round(PE.fringe_layer(t, [far])[0].p['forest_fringe_area_in_ha'], 3), ' of its pixels', round(float((ring == 1).sum() * .09), 3))

head('3. shrubs near the border of a watershed')
E.G.update(shape=(30, 40)); c = np.full((30, 40), 12); c[:, 22:] = 8; c[15, 22] = 6; shed = shapely.box(0, -900, 600, 0)
alone, land = PE.back(PE.T.tree_context_all(E.Image(c), E.Geometry(shed))), PE.back(PE.T.tree_context_all(E.Image(c), PE.whole())); m = E.inside(shed)
print('   pixels of code 2 in the watershed: worked out for it alone', int(((alone == 2) & m).sum()), ' for all land', int(((land == 2) & m).sum()))

head('4. area of the ring: drawn, and as pixels; a forest of 40 by 40 pixels')
for size in (10., 25., 30.):
    E.G.update(shape=(44, 44), w=size, h=size); t = np.zeros((44, 44), int); t[2:42, 2:42] = 1; w, h, a = PE.ground(); drawn = PE.fringe_layer(t, [PE.whole().g])[0]
    print(f'   pixels of {size:.0f} m: drawn {drawn.p["forest_fringe_area_in_ha"]:.2f} ha, pixels {(R.patches(t, w, h, a)[1] == 1).sum() * size * size / 1e4:.2f} ha')
E.G.update(shape=(44, 44), w=30., h=30.); f = PE.fringe_layer(t, [PE.whole().g], loss=np.full(t.shape, 7))[0].p
print('   all of it lost, 30 m: loss in the ring', round(f['tree_deforestation_fringe_area_in_ha'], 2), 'ha, area of the ring', round(f['forest_fringe_area_in_ha'], 2), 'ha')

head('5. codes averaged where two images overlap')
E.G.update(shape=(1, 6)); im = lambda *v: PE.image(np.array([v])); roi = E.Features([E.Feature(PE.whole(), {})]); kept = []
E.ASSET.update({'c_2020': [im(0, 1, 2, 0, 1, M), im(0, 1, 2, 1, 2, 1)], 's_b_2020-07-01_2021-06-30_LULCmap_10m': E.Image(6)})
with patch.object(PE.C, 'CCD_RASTER', 'c_'), patch.object(PE.C, 'GEE_PATHS', {'MWS': {'GEE_ASSET_PATH': ''}}), patch.object(PE.C, 'get_gee_dir_path', lambda *a, **q: ''), patch.object(PE.C, 'valid_gee_text', lambda x: x), patch.object(E.ee, 'FeatureCollection', lambda *_: roi), \
     patch.object(PE.C, 'is_gee_asset_exists', lambda a: False), patch.object(PE.C, 'export_raster_asset_to_gee', lambda image, **q: kept.append(image)), patch.object(PE.C, 'check_task_status', lambda *_: None), quiet():
    PE.C.tree_health_ccd_raster(None, state='a', district='s', block='b', start_year=2020, end_year=2020)
print('   density in one image 0 1 2 0 1 -, in the other 0 1 2 1 2 1: exported', kept[0].v[0].tolist())

head('6. trees without a density: the local layer')
st = S * 2.5; v = np.array([[0, 1, 2, 255, 1]]); out = PL.T / 'o.tif'; lc = PL.write('six.tif', np.array([[6, 6, 6, 6, 8]]), st)
PL.D._clip_and_mask_ccd(PL.write('d.tif', v, st, 255), lc, PL.area((1, 5), st), out); print('   density 0 1 2 none 1, land cover 6 6 6 6 8, no data 255:', PL.read(out)[0].tolist())
PL.D._clip_and_mask_ccd(PL.write('d.tif', np.where(v == 255, 0, v), st, 0), lc, PL.area((1, 5), st), out); print('   the same, in a file whose value for no data is 0:         ', PL.read(out)[0].tolist(), ' declared no data', rasterio.open(out).nodata)

head('7. a patch close to 1 ha in the middle of a UTM zone')
best = min((abs(17 * float(R.ground(q, st, st, 1)[2][0]) / 1e8 - 1.0004), q) for q in np.arange(15, 25, .001))[1]
big = np.full((50, 50), 8); big[10:15, 10:30] = 6; big[15:18, 10:13] = 6      # 2 by 8 pixels of 25 m and one more
PL.Y = best
with patch.object(PL, 'write', lambda n, a, step=S, nodata=0, dtype='uint8', x=81.0, y=best, w=PL.write: w(n, a, step, nodata, dtype, x, y)), patch.object(PL, 'area', lambda s, step=S, x=81.0, y=best, w=PL.area: w(s, step, x, y)):
    tree, size = PL.ltp([big] * 3, 25, 'f7')
w, h, a = R.ground(best, st, st, tree.shape[0]); print(f'   latitude {best:.3f}: {int(tree.sum())} pixels, {float((tree * a[:, None]).sum()) / 1e8:.5f} ha; code: size {set(size[tree == 1].tolist())}, rule {set(R.patches(tree, w, h, a)[0][tree == 1].tolist())}')

head('8. two years, three districts side by side; the western one has no trees in year 1, the eastern one none in year 2')
def zone(year, trees):
    d = PL.T / f'25/ltp_{year}/EPAHR'; d.mkdir(parents=True, exist_ok=True); [os.remove(p) for p in d.glob('*.tif')]
    for k, on in enumerate(trees):
        if on: PL.write(f'25/ltp_{year}/EPAHR/ltp_{year}_EPAHR_{"abc"[k]}.tif', np.full((4, 4), 1), st, 255, 'int16', x=PL.X + 4 * k * st)
    with quiet(): PL.L.merge_district_tiffs('z', str(d), year, 'EPAHR')
PL.C.LOCAL_OUTPUT_BASE_DIR = str(PL.T)
zone(1, (0, 1, 1)); zone(2, (1, 1, 0))
with quiet(): PL.C.generate_ltp_stp_change_local(None, 1, 2)
p = PL.T / 'ltp_change_1_2/ltp_change_1_2_EPAHR.tif'; d = rasterio.open(p); print('   change in the row, code:', PL.read(p)[0].tolist(), ' first column at district', round((d.transform.c - PL.X) / st / 4), '; right: 5 5 5 5 1 1 1 1 7 7 7 7')
zone(2, (1, 1, 1))
try:
    with quiet(): PL.C.generate_ltp_stp_change_local(None, 1, 2)
except ValueError as e: print('   year 2 with trees in all three:', str(e)[:60])

head('9. change map of 10 m read at 25 m through a level of 20 m with averages, Chintamani, 2017 to 2025')
CD = PE.module('computing.change_detection.change_detection_local')
z = np.load(PE.common.ROOT / 'native/build/zones/maps.npz'); L = z['L']
now, then = CD._compute_deforestation_afforestation_modes([x for x in L]); o = {'Deforestation': CD._build_deforestation_change(now, then), 'Afforestation': CD._build_afforestation_change(now, then)}
lo, ga = o['Deforestation'], o['Afforestation']; ins = z['ins']; H, W = ins.shape; a10 = R.ground(z['t'][5], S, S, H)[2]
r, k = ((np.arange(int(H / 2.5)) + .5) * 2.5).astype(int), ((np.arange(int(W / 2.5)) + .5) * 2.5).astype(int); g = np.ix_(r, k); a25 = R.ground(z['t'][5], st, st, len(r))[2]
mean = lambda x: x[:H // 2 * 2, :W // 2 * 2].reshape(H // 2, 2, W // 2, 2).mean((1, 3)); half = np.ix_(r // 2, k // 2)
def sizes(l, g_): v = R.overall(l, g_, np.zeros(l.shape)); return [round(float((((v == q) & ins[g]).sum(1) * a25).sum()) / 1e8) for q in (-2, 0, 2)]
v = R.overall(lo, ga, np.zeros(lo.shape)); print('   loss, stays, gain in ha: map of 10 m', [round(float((((v == q) & ins).sum(1) * a10).sum()) / 1e8) for q in (-2, 0, 2)])
print('   nearest pixel of 10 m', sizes(lo[g], ga[g])); ml, mg = mean(lo), mean(ga)
for name, f in (('averages', lambda x: x), ('averages, rounded', np.rint), ('averages, cut', np.floor)): print('   nearest pixel of 20 m,', name, sizes(f(ml)[half], f(mg)[half]))
