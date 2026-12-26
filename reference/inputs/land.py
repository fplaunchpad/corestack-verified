"""Land units: the area of each (class, soil code, slope bin) in each watershed and year.

Land cover: the published maps. Soil: HYSOGs250m. Slope: ee.Terrain.slope of SRTM 1 arc second, in
degrees, turned into a gradient. Soil and slope are those of the source pixel under the centre of the
10 m pixel. A pixel is in a watershed when its centre is, and its area is that of the WGS 84 ellipsoid,
as in native/areas."""
import numpy as np
from common import *
# Slope enters the curve number only through f = exp(-13.86 slope), from 1 on flat land towards 0.
# Bins of equal width in f bound the error of the correction for every slope alike.
BINS = 50
def lat_area(lat):
    b, e = 6356752.314245179, 0.0818191908426215; s = np.sin(np.radians(lat))
    return b * b / 2 * (s / (1 - e * e * s * s) + np.arctanh(e * s) / e)

def fetch(ee, name, image, grid, box, step):
    crs, x, y, dx, dy = grid
    c0, c1 = int((box[0] - x) / dx), int((box[2] - x) / dx) + 1
    r0, r1 = int((y - box[3]) / dy), int((y - box[1]) / dy) + 1
    out = np.zeros((r1 - r0, c1 - c0), np.int32)
    for r in range(r0, r1, step):
        for c in range(c0, c1, step):
            h, w = min(step, r1 - r), min(step, c1 - c)
            with cost(ee, f'{name} {r} {c}'):
                got = cached(f'{name}-{r}-{c}.json', lambda: read_grid(ee, image, grid, c, r, w, h, True))
            out[r - r0:r - r0 + h, c - c0:c - c0 + w] = next(iter(got.values()))
    return out, (x + c0 * dx, y - r0 * dy, dx, dy)

if __name__ == '__main__':
    ee = connect()
    first, (x, y, dx, dy) = land_cover(SEASONS[0]); h, w = first.shape
    box = [x, y - h * dy, x + w * dx, y]
    soil, sg = fetch(ee, 'soil', ee.Image('projects/ext-datasets/assets/datasets/HYSOGs250m').toInt(), SOIL, box, 256)
    slope, tg = fetch(ee, 'slope', ee.Terrain.slope(ee.Image('USGS/SRTMGL1_003')).multiply(100).round().toInt(), SRTM, box, 500)
    print('soil codes', dict(zip(*map(np.ndarray.tolist, np.unique(soil, return_counts=True)))))
    print('slope, degrees: median', np.median(slope) / 100, 'highest', slope.max() / 100, 'missing', (slope < 0).sum())
    maps = [land_cover(s)[0] for s in SEASONS]
    row = np.round(np.radians(dx) * np.abs(lat_area(y - np.arange(h) * dy) - lat_area(y - (np.arange(h) + 1) * dy)) * 1e4).astype(np.int64)
    codes = sorted(set(np.unique(soil).tolist())); where = np.zeros(256, int) - 1; where[codes] = range(len(codes))
    def under(a, g, r, c):
        return a[((g[1] - (y - (r + .5) * dy)) / g[3]).astype(int), ((x + (c + .5) * dx - g[0]) / g[2]).astype(int)]
    units, starts = [], [0]; weight = np.zeros((BINS, 2))
    for i, shape in enumerate(shapes()):
        r, c = members(shape, x, y, dx, dy, w, h)
        s = where[under(soil, sg, r, c)]; t = np.tan(np.radians(under(slope, tg, r, c) / 100))
        f = np.exp(-13.86 * t); b = np.minimum(((1 - f) * BINS).astype(int), BINS - 1)
        weight[:, 0] += np.bincount(b, row[r], BINS); weight[:, 1] += np.bincount(b, row[r] * f, BINS)
        key = np.stack([np.bincount(((m[r, c].astype(int) * len(codes) + s) * BINS + b), row[r], 14 * len(codes) * BINS) for m in maps])
        for k in np.flatnonzero(key.any(0)):
            units.append([k // BINS // len(codes), codes[k // BINS % len(codes)], k % BINS, *key[:, k].astype(np.int64)])
        starts.append(len(units))
    u = np.array(units, np.int64)
    save('unit_start', starts, 'index', ['watershed + 1'], 'units of watershed i are rows start[i] to start[i+1] - 1')
    save('unit_kind', u[:, :3], 'code', ['unit', 'class, soil, slope bin'], 'class 0 is a pixel without data in the map')
    save('unit_area', u[:, 3:], 'cm2', ['unit', 'year 2017 to 2025'], 'hydrological year from 1 July')
    middle = 1 - (np.arange(BINS) + .5) / BINS
    save('slope_bin', np.stack([np.round(-np.log(middle) / 13.86 * 1e6), np.round(middle * 1e6)], 1), 'millionths',
         ['bin', 'gradient at the middle, factor exp(-13.86 gradient) at the middle'])
    used = weight[:, 0] > 0
    print('largest gap between a bin\'s middle and its mean factor', np.abs(weight[used, 1] / weight[used, 0] - middle[used]).max())
    print('share of the area by soil', {k: round(float(u[u[:, 1] == k, 3].sum() / u[:, 3].sum()), 4) for k in codes})
    # Season of the crop decides the runoff cover, so the cover of a class is a table with a season.
    X, W, T, C, S, B, D = -1, 0, 1, 4, 5, 6, 7
    table = {1: (B, B, B), 2: (W, W, W), 3: (W, W, W), 4: (W, W, W), 5: (S, S, S), 6: (T, T, T), 7: (D, D, D), 8: (C, S, S),
             9: (S, C, S), 10: (C, C, S), 11: (C, C, C), 12: (S, S, S), 13: (T, T, T), 0: (X, X, X)}
    save('cover', [table[k] for k in range(14)], 'code', ['class 0 to 13', 'July to October, November to February, March to June'],
         'covers: 0 water, 1 trees, 4 crops, 5 shrub, 6 built, 7 bare; -1 no data')
    # The areas have to be those of the proved class areas stage.
    import csv
    table = NATIVE / 'build/ellipsoid.csv'
    if table.exists():
        bad = n = 0; worst = 0
        for q in csv.DictReader(open(table)):
            i = UIDS.index(q['uid']); part = u[starts[i]:starts[i + 1]]; j = int(q['year']) - 2017
            for k in range(1, 14):
                gap = abs(int(part[part[:, 0] == k, 3 + j].sum()) - int(q[f'class_{k}'])); n += 1; bad += gap > 0; worst = max(worst, gap)
        print(f'against class areas: {bad} of {n} differ, by at most {worst} cm2')
