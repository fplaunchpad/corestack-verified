"""255, areas of the restoration classes, and 340, cropping intensity: native/class_areas beside CoRE Stack. The pixels of a watershed
come from rasterio here, and the ground area of a pixel from the program of native/ground.
usage: . .tools/kept/scripts/places_env.sh; $PY experiments/coverage/leftovers/run_class_areas.py SCRATCH"""
from base import *
import geopandas as gpd, numpy as np, pandas as pd, rasterio
from rasterio.features import geometry_mask
from rasterio.mask import mask
from rasterio.transform import from_origin
from shapely.geometry import Polygon, box, mapping

M = -1_000_000
H = pull('computing/local_compute_helper.py', ['ensure_file_exists', 'compute_pixel_area_grid', 'compute_categorical_raster_areas_for_watersheds', 'compute_cropping_intensity'],
         np=np, pd=pd, rasterio=rasterio, mask=mask, mapping=mapping, Path=Path)
CLASSES = [dict(value=v, label=str(v)) for v in range(4)]
def ids_of(gdf, shape, t):
    """The pixels of each watershed, by their centre. A pixel can have one watershed only, so watersheds that share pixels go to another map of numbers."""
    maps, shared = [], 0
    for k, g in enumerate(gdf.geometry):
        m = geometry_mask([mapping(g)], shape, t, invert=True); free = [i for i in maps if not i[m].any()]; shared += int(sum((i[m] > 0).sum() for i in maps))
        if not free: free = [np.zeros(shape, 'i4')]; maps += free
        free[0][m] = k + 1
    return maps, shared
def ground(t, rows):
    """The area of a pixel of each row on the ellipsoid, in cm2, from native/ground. The numbers of the grid are binary and go in exactly."""
    def exact(v): m, d = float(v).as_integer_ratio(); return f'{m}^{-(d.bit_length() - 1)}'
    out = run('ground/vox/run', stdin=' '.join((exact(t.c), exact(t.f), exact(t.a), exact(-t.e), '0', str(rows))) + '\n').split(); assert out[0] in ('nearest', 'within'), out
    return [int(v) for v in out[1].split(',')]
def sphere(t, rows): return [near(Q(float(v)) * 10 ** 4) for v in H['compute_pixel_area_grid'](t, rows, 1, rasterio.crs.CRS.from_epsg(4326))[:, 0]]
def ask(table, w, area, ids, maps):
    """Figures of each watershed: whole, and then area, open, below and share of each. One run for each map of numbers."""
    if isinstance(ids, list): runs = [ask(table, w, area, i, maps) for i in ids]; return [next((r[k] for r in runs if r[k][0] != M), runs[0][k]) for k in range(w)]
    (TMP / 'h').write_text(f'{table}  {w} {ids.shape[0]} {ids.shape[1]} {len(maps)}  ' + ' '.join(map(str, area)))
    with open(TMP / 'p', 'wb') as f:
        for a in (ids, *maps): f.write(np.asarray(a, '<i4').tobytes())
    out = run('class_areas_proof/run', '-b', TMP / 'h', TMP / 'p'); assert out != 'refused\n'
    return [[int(v) for v in l.split()][1:] for l in out.splitlines()]
def write(a, t, nodata, name='r.tif'):
    with rasterio.open(TMP / name, 'w', driver='GTiff', height=a.shape[0], width=a.shape[1], count=1, dtype=a.dtype, crs='EPSG:4326', transform=t, nodata=nodata) as f: f.write(a, 1)
    return TMP / name
FOUR = '0 1 -1000000 4 ' + ' '.join(f'1 1 1 1 0 1 {v} {v} 0' for v in range(4))
def restoration(gdf, a, t, nodata, tallies, k):
    code = H['compute_categorical_raster_areas_for_watersheds'](gdf, write(a, t, nodata), CLASSES)
    ids, twice = ids_of(gdf, a.shape, t)
    maps = [np.where(a == nodata, M, a.astype('i4')) if nodata is not None else a]
    same, own = ask(FOUR, len(gdf), sphere(t, len(a)), ids, maps), ask(FOUR, len(gdf), ground(t, len(a)), ids, maps)
    for i, (s, o) in enumerate(zip(same, own)):
        for v in range(4):
            c = float(code[str(v)].iloc[i])
            if s[0] == M: tallies[2].equal((c, s[1 + 4 * v]), (0.0, M), (k, i, v)); continue
            n = int(sum(((d == i + 1) & (a == v)).sum() for d in ids)); tallies[0].close(s[1 + 4 * v] / 1e8, c, 1e-8 * (n + 1), (k, i, v))   # half a cm2 for each pixel
            if c: tallies[1].close(o[1 + 4 * v] / 1e8 / c, 1, .007, (k, i, v))
    return same, code, ids, maps

print('255, areas of the classes 0 to 3')
rng = random.Random(255); T = lambda n: [Tally(f'   {n}: with the pixel areas of the code, ha'), Tally(f'   {n}: with those of the ellipsoid, relative'), Tally(f'   {n}: no pixel in the watershed, 0 in the code and missing here')]
made = T('220 made-up maps')
for k in range(220):
    rows, cols, s = rng.randint(1, 12), rng.randint(1, 16), rng.choice((.001, .00054, 1 / 1024)); t = from_origin(rng.uniform(70, 90), rng.uniform(9, 35), s, s)
    x, y, e, n = t.c, t.f, t.c + cols * s, t.f - rows * s; u = x + (e - x) * rng.uniform(.2, .8)
    sheds = [box(x - s, n - s, u, y + s), Polygon([(u, n), (e, n), (e, y), (u, (y + n) / 2)]), box(x - 9 * s, y + s, x - 7 * s, y + 3 * s)]       # beside each other, and one beyond the map
    nodata = rng.choice((255, 255, 0, None)); vals = [0, 1, 2, 3, 7, 255] if k % 9 else [255]
    a = np.array([[rng.choice(vals) for _ in range(cols)] for _ in range(rows)], 'uint8')
    restoration(gpd.GeoDataFrame(dict(uid=list('abc')), geometry=sheds, crs=4326), a, t, nodata, made, k)
for x in made: x.say()
sheds = gpd.read_file(shed_file())
with rasterio.open(BUILD / 'india/2017.tif') as f: lulc, t, crs = f.read(1), f.transform, f.crs
print('   the restoration map is not here: the land cover of Chintamani in 2017 stands for it, class modulo 5, and 4 is the mark of a missing pixel')
real = T('114 watersheds of Chintamani'); same, code, ids, maps = restoration(sheds, (lulc % 5).astype('uint8'), t, 4, real, 0)
for x in real: x.say()
print('   land without a class, of all, by the program:', round(sum(s[2] for s in same) / sum(s[0] for s in same) * 100, 2), 'percent. The code does not give it')
c = Tally('   control: the class 2 asked as 7')
for i, s in enumerate(ask(FOUR.replace('1 2 2 0', '1 7 7 0'), 114, sphere(t, len(lulc)), ids, maps)):
    for v in range(4): c.close(s[1 + 4 * v] / 1e8, float(code[str(v)].iloc[i]), .01, (i, v))
c.say()
a = np.array([[1, 1, 0, 255]], 'uint8'); t1 = from_origin(77, 13, .001, .001); g = gpd.GeoDataFrame(dict(uid=['a', 'b']), geometry=[box(77, 12.999, 77.003, 13), box(77.001, 12.999, 77.004, 13)], crs=4326)
print('   two watersheds that share two pixels: code, class 1', [round(float(v), 3) for v in H['compute_categorical_raster_areas_for_watersheds'](g, write(a, t1, 255), CLASSES)['1']], 'ha; the program takes one watershed for a pixel, so it was run twice', [round(v[5] / 1e8, 3) for v in ask(FOUR, 2, sphere(t1, 1), ids_of(g, a.shape, t1)[0], [a.astype('i4')])])

print('340, cropping intensity')
def intensity(w, area, ids, maps, last, years):
    """Table 118. For each watershed: ever, the areas of each wanted year, and the intensities of the wanted years."""
    out = ask(f'118 {last} {len(years)} ' + ' '.join(map(str, years)), w, area, ids, maps); res = []
    for r in out:
        f = [r[1 + 4 * i:5 + 4 * i] for i in range((len(r) - 1) // 4)]; n = len(years)
        res.append((r[0], f[0], [f[1 + 5 * i:6 + 5 * i] for i in range(n)], f[1 + 5 * n:]))
    return res
rng = random.Random(340); a, none, gap = Tally('   made-up watersheds, no gap'), Tally('   never cropped: 0 in the code and missing here'), Tally('   with gaps in the years: the known crops alone, as in the code')
for k in range(120):
    w, rows, cols, n = 4, rng.randint(1, 5), rng.randint(2, 12), rng.randint(1, 5); area = [rng.randint(1, 10 ** 10) for _ in range(rows)]
    ids = np.array([[rng.randint(0, w) for _ in range(cols)] for _ in range(rows)]); vals = [6, 7, 8, 9, 10, 11, 12, 13] + ([M] if k % 3 == 0 else []) if k % 7 else [6, 7]
    maps = [np.array([[rng.choice(vals) for _ in range(cols)] for _ in range(rows)]) for _ in range(n)]; years = [2017 + i for i in range(n)]
    A = np.repeat(np.array(area, float)[:, None], cols, 1); ever = np.zeros(ids.shape, bool)
    for m in maps: ever |= (m >= 8) & (m <= 11)
    got = intensity(w, area, ids, maps, years[-1], years)
    for i in range(w):
        here = ids == i + 1; part = lambda c: float(A[here & c].sum())
        for y, m in enumerate(maps):
            c = float(H['compute_cropping_intensity']([part((m == 8) | (m == 9))], [part(m == 10)], [part(m == 11)], [part(ever)])[0]); g = got[i][3][y][3]
            if g == M: none.equal(c, 0.0, (k, i, y))
            else: (gap if (np.array(maps) == M).any() else a).close(g / 1e6, c, 5.01e-7, (k, i, y))
for x in (a, gap, none): x.say()
last = 2025; years = list(range(2017, last + 1)); maps = []
for y in years:
    with rasterio.open(BUILD / f'india/{y}.tif') as f: assert f.transform == t and f.shape == lulc.shape; maps.append(f.read(1).astype('i4'))
ids, twice = ids_of(sheds, lulc.shape, t); got = intensity(114, ground(t, len(lulc)), ids, maps, last, years)
b, p = Tally('   114 watersheds of Chintamani, 9 years: compute_cropping_intensity on the areas of the published layer'), Tally('   the same: the published intensity')
r = sheds.to_dict('list')
for i in range(114):
    for y, Y in enumerate(years):
        c = float(H['compute_cropping_intensity']([r[f'single_cropped_area_{Y}'][i]], [r[f'doubly_cropped_area_{Y}'][i]], [r[f'triply_cropped_area_{Y}'][i]], [r[f'total_cropable_area_ever_hydroyear_2017_{last}'][i]])[0])
        b.close(got[i][3][y][3] / 1e6, c, .01, (i, Y)); p.close(got[i][3][y][3] / 1e6, float(r[f'cropping_intensity_{Y}'][i]), .01, (i, Y))
b.say(); p.say()
less = intensity(114, ground(t, len(lulc)), ids, maps[:8], 2024, years[:8]); c = Tally('   control: the last year left out of the land ever cropped')
for i in range(114):
    for y in range(8): c.close(less[i][3][y][3] / 1e6, float(r[f'cropping_intensity_{years[y]}'][i]), .01, (i, years[y]))
c.say(); print(f'   pixels in two watersheds of Chintamani: {twice}, so the program was run {len(ids)} times for each question')
