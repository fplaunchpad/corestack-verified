"""The maps of Chintamani through the program, compared with the rule in numpy.

  python real.py prepare       needs rasterio; writes build/suitability/chintamani.npz
  python3 real.py check [NDVI]   needs scipy; NDVI is one value for all pixels, 0.3 if not given

There is no NDVI map, and the land cover is version 4 with class 13 (boundary.md). A road is on
every pixel that its line touches."""
import json, math, pathlib, subprocess, sys
import numpy as np
from rule import *
native = pathlib.Path(__file__).parent.parent.resolve()
build, maps = native / 'build/suitability', native / 'build/pipelines/E'
MEASURED = ['annualPrecipitation', 'meanAnnualTemperature', 'aridityIndex', 'referenceEvapoTranspiration', 'topsoilPH', 'topsoilOC',
            'topsoilCEC', 'topsoilBD', 'subsoilPH', 'subsoilOC', 'subsoilCEC', 'subsoilBD', 'elevation', 'slope', 'aspect']
CODES = ['topsoilTexture', 'subsoilTexture', 'drainage', 'AWC']
MARGIN = 10   # pixels of 30 m around the watersheds, more than the 240 m of the largest limit


def ground(lat, dy, dx):
    """cm2 of a pixel on the WGS 84 ellipsoid with its northern edge at lat."""
    b, e = 6356752.314245179, 0.0818191908426215
    def q(d):
        s = np.sin(np.radians(d))
        return b * b / 2 * (s / (1 - (e * s) ** 2) + np.arctanh(e * s) / e)
    return np.rint(math.radians(dx) * np.abs(q(lat) - q(lat - dy)) * 1e4).astype(int)


def prepare():
    import rasterio
    from rasterio.features import rasterize
    base = rasterio.open(maps / 'slope.tif')
    t, (H, W) = base.transform, base.shape
    shapes = [f['geometry'] for f in json.load(open(native / 'build/india/watersheds.json'))['features']]
    inside = rasterize(shapes, (H, W), transform=t, dtype='uint8')
    ys, xs = np.nonzero(inside)
    y0, y1 = max(ys.min() - MARGIN, 0), min(ys.max() + 1 + MARGIN, H)
    x0, x1 = max(xs.min() - MARGIN, 0), min(xs.max() + 1 + MARGIN, W)
    lon, lat = t.c + (np.arange(x0, x1) + .5) * t.a, t.f + (np.arange(y0, y1) + .5) * t.e
    def sample(name):
        d = rasterio.open(maps / f'{name}.tif'); a = d.read(1).astype(float)
        c = np.floor((lon - d.transform.c) / d.transform.a).astype(int); r = np.floor((lat - d.transform.f) / d.transform.e).astype(int)
        assert c.min() >= 0 and r.min() >= 0 and c.max() < d.width and r.max() < d.height, name
        v = a[np.ix_(r, c)]
        return v
    tenth = lambda v: (np.sign(v) * np.floor(np.abs(v) * 10_000 + .5)).astype('i4')
    out = dict(inside=inside[y0:y1, x0:x1], measured=np.stack([tenth(sample(n)) for n in MEASURED]),
               codes=np.stack([sample(n).astype('i4') for n in CODES]))
    order = sample('distToDrainage'); out['streams'] = ((order >= 3) & (order <= 7)).astype('i4')
    roads = [f['geometry'] for f in json.load(open(maps / 'roads.geojson'))['features'] if f['geometry']]
    out['roads'] = rasterize(roads, (H, W), transform=t, all_touched=True, dtype='uint8')[y0:y1, x0:x1]
    h, w = y1 - y0, x1 - x0
    years = np.full((3, 3 * h, 3 * w), NO_CODE, 'i4')
    for k, year in enumerate((2020, 2021, 2022)):
        d = rasterio.open(native / f'build/india/{year}.tif'); a = d.read(1)
        c = (d.transform.c - t.c) / d.transform.a - 3 * x0; r = (d.transform.f - t.f) / d.transform.e - 3 * y0
        assert abs(c - round(c)) < .01 and abs(r - round(r)) < .01, 'the grids do not fit'
        c, r = round(c), round(r)
        a = a[max(-r, 0):, max(-c, 0):]; r, c = max(r, 0), max(c, 0)
        part = years[k, r:r + a.shape[0], c:c + a.shape[1]]
        part[:] = a[:part.shape[0], :part.shape[1]]
    out['years'] = years
    out['areas'] = ground(t.f + np.arange(y0, y1) * t.e, -t.e, t.a)
    out['small_areas'] = ground(t.f + (3 * y0 + np.arange(3 * h)) * t.e / 3, -t.e / 3, t.a / 3)
    np.savez_compressed(build / 'chintamani.npz', **out)
    print(f'{w} by {h} pixels, {out["inside"].sum()} inside')


def squared(yes, step):
    """Smallest squared distance in pixels at every place, or at each centre of three by three."""
    from scipy.ndimage import distance_transform_edt
    at = distance_transform_edt(~yes, return_distances=False, return_indices=True)
    y, x = np.indices(yes.shape)
    n = (at[0] - y) ** 2 + (at[1] - x) ** 2
    return n[1::3, 1::3] if step == 3 else n


def by_table(k, below, equal, shape):
    tests, otherwise = TABLES[k]
    label = np.full(shape, otherwise)
    for limit, kept, l in reversed(tests):
        label = np.where(below(limit) | (equal(limit) & kept), l, label)
    return np.where(label == NONE, 1, label)


def check(ndvi):
    d = np.load(build / 'chintamani.npz')
    inside = d['inside'].astype('i4'); h, w = inside.shape
    measured = [*d['measured'], np.full((h, w), round(ndvi * 10_000), 'i4')]
    codes, years = list(d['codes']), d['years']
    case = dict(inside=inside, measured=measured, codes=codes, roads=d['roads'].astype('i4'), streams=d['streams'], years=list(years),
                areas=d['areas'], small_areas=d['small_areas'], tables=TABLES, lines=LINES, weights=WEIGHTS,
                choices=dict(missing='best', unlisted='best', tie='lowest', total='refuse', scale='five', other='leave'), sites=[])
    source, target = build / 'chintamani.in', build / 'chintamani.out'
    with open(source, 'wb') as f: flat(case).tofile(f)
    print(subprocess.run(['/usr/bin/time', '-l', str(build / 'run'), source, target], check=True, capture_output=True, text=True).stdout.strip())
    got = np.fromfile(target, '<i4'); source.unlink(); target.unlink()
    assert got[0] == 1; got = got[1:].reshape(h, w, 9)
    a, b, c = np.where((years >= 1) & (years <= 13), years, 99)
    low = np.minimum(np.minimum(a, b), c)
    land = np.where((a == b) & (a < 99), a, np.where((a == c) & (a < 99), a, np.where((b == c) & (b < 99), b, np.where(low < 99, low, 0))))
    m = [by_table(k, lambda v: measured[k] < v, lambda v: measured[k] == v, (h, w)) for k in range(16)]
    code = lambda k, g: np.array([dict(LINES[k]).get(v, 1) for v in range(256)])[g]
    s = [code(k, codes[k]) for k in range(4)]
    cover = land[1::3, 1::3]; ground_label = np.where(cover == 0, 1, code(4, cover))
    def away(n, area):
        far = n * area[:, None].astype('i8')
        return by_table(16, lambda v: far < (v // 10_000) ** 2 * 10_000, lambda v: far == (v // 10_000) ** 2 * 10_000, (h, w))
    far = [away(squared(d['roads'] == 1, 1), d['areas']), away(squared(d['streams'] == 1, 1), d['areas']), away(squared(land == 1, 3), d['small_areas'][1::3])]
    group = lambda g, labels: sum(q * l for q, l in zip(WEIGHTS[g], labels))
    themes = [100 * group('climate', m[:4]),
              group('soil', [group('topsoil', [m[4], m[5], m[6], s[0]]), group('subsoil', [m[8], m[9], m[10], s[1]]),
                             group('rooting', [m[4], m[7], m[8], m[11]]), 100 * s[2], 100 * s[3]]),
              100 * group('topography', m[12:15]), 100 * group('ecology', [m[15], ground_label]), 100 * group('distances', far)]
    f = group('final', themes)
    shown = (cover == 5) | (cover >= 7)
    cls = np.where(shown, 1 + sum((f >= v).astype(int) for v in (1_500_000, 2_500_000, 3_500_000, 4_500_000)), NONE)
    want = np.stack([np.where(shown, 4, 2), cls, cover, *themes, f], -1)
    want[inside == 0] = [1] + [NONE] * 8
    same = (got == want).all(-1)
    print(f'NDVI {ndvi}: {same.sum()} of {h * w} pixels agree, {inside.sum()} of them inside')
    area = inside == 1
    print('classes inside:', dict(zip(*(v.tolist() for v in np.unique(got[area][:, 1], return_counts=True)))), 'scores', got[area][:, 8].min(), 'to', got[area][:, 8].max())
    for name, g in zip(('road', 'drainage line', 'settlement'), far): print(name, 'labels', dict(zip(*(v.tolist() for v in np.unique(g[area], return_counts=True)))))
    return same.all()


if __name__ == '__main__':
    if sys.argv[1:] == ['prepare']: prepare()
    elif sys.argv[1:2] == ['check']: sys.exit(not check(float(sys.argv[2]) if len(sys.argv) > 2 else .3))
    else: sys.exit(__doc__)
