"""Real pixels of public collections: the threshold of heavy rain, days without an image, how many images stand behind a composite, and ties of the land cover."""
import ee
from earth import begin, found, total
from facts_rank import rank
from facts_6_places import PLACES, once
import rule as r
begin(); R = ee.Reducer
RAIN = ('dry west', 'Chintamani', 'Western Ghats'); f = found()
rain = {k: [v for a in (2000, 2009, 2017) for v in f[f'rain {k} {a}']['answer']] for k in RAIN}; wet = {k: [v for v in x if v > 1] for k, x in rain.items()}
got = once('p95 of the wet days', lambda: ee.Dictionary({k: ee.List(v).reduce(R.percentile([95])) for k, v in wet.items()}))
first = r.first_of(2000, 7)
for k in RAIN:
    e = rank(wet[k], 95); g = got[k]; years = [rain[k][r.year(y)[0] - first:r.year(y)[1] - first] for y in range(2004, 2025)]; n = lambda t: [sum(v > t for v in x) for x in years]; h = lambda t: [sum(v for v in x if v > t) for x in years]
    print(f'{k}: {len(rain[k])} days, {len(wet[k])} above 1 mm, p95 {e:.3f}, Earth Engine {g:.3f}, difference {g - e:+.3f} mm; heavy days in 21 years {sum(n(e))} and {sum(n(g))}, years with another number {sum(a != b for a, b in zip(n(e), n(g)))}, largest change of a yearly sum {max(abs(a - b) for a, b in zip(h(e), h(g))):.1f} mm')
year = lambda c, y: ee.ImageCollection(c).filterDate(f'{y}-07-01', f'{y + 1}-07-01').size()
got = once('images in each year from July', lambda: ee.Dictionary({'fire': ee.List([year('MODIS/061/MOD14A1', y) for y in range(2004, 2025)]), 'rain': ee.List([year('UCSB-CHG/CHIRPS/DAILY', y) for y in range(2004, 2025)]), 'wind': ee.List([year('ECMWF/ERA5_LAND/HOURLY', y) for y in range(2004, 2025)])}))
days = [r.year(y)[1] - r.year(y)[0] for y in range(2004, 2025)]
for k, per in (('fire', 1), ('rain', 1), ('wind', 24)): print(k, 'years from July with fewer images than days or hours', {2004 + i: d * per - n for i, (d, n) in enumerate(zip(days, got[k])) if d * per != n})
def rows(name, c, bands, scale, a='2022-07-01', b='2023-07-01'):
    """for each place its images: time and the bands"""
    out = {}
    for k, p in PLACES.items():
        g = once(f'{name}, {k}', lambda: ee.ImageCollection(c).filterDate(a, b).filterBounds(ee.Geometry.Point(p)).select(bands).getRegion(ee.Geometry.Point(p), scale).slice(1).map(lambda x: ee.List(x).slice(3))); out[k] = g
    return out
A = r.first_of(2022, 7)
dw = rows('land cover', 'GOOGLE/DYNAMICWORLD/V1', ['label'], 10)
step = 14
for k, g in dw.items():
        im = [(int(t), None if v is None else int(v)) for t, v in g]; w = [(A + step * i, A + step * i + step) for i in range(26)]; low = [r.frequent(im, x) for x in w]; late = [r.frequent(im, x, 'late') for x in w]
        print(f'land cover, {k}: 26 fortnights, without a class {sum(x[0] is None for x in low)}, one image with a class {sum(x[3] == 1 for x in low)}, tied {sum(x[4] > 1 for x in low)}, other class with late {sum(x[0] != y[0] for x, y in zip(low, late))}, water {sum(x[0] == 0 for x in low)}')
print('requests', total())
