"""Facts: up to how many values the median and the percentile are exact, and what that means for the heavy rain threshold on real pixels of CHIRPS."""
import ee, numpy as np
from earth import ask, begin, found, image, look, total
from facts_rank import rank
begin(); R = ee.Reducer
NS = list(range(60, 135))
def far(n, m): return ee.List.sequence(1, n).map(lambda k: ee.Number(k).multiply(m).mod(100003).divide(97).pow(3))
MS = (7919, 31337, 65537)
got = ask('exact up to', lambda: ee.List([far(n, m).reduce(R.median().combine(R.percentile([95]), None, True)) for n in NS for m in MS]))
if isinstance(got, list):
    bad = {}
    for (n, m), g in zip([(n, m) for n in NS for m in MS], got):
        v = [((k * m) % 100003 / 97) ** 3 for k in range(1, n + 1)]
        for name, p in (('median', 50), ('p95', 95)):
            if abs(g[name] - rank(v, p)) > 1e-6 * abs(rank(v, p)): bad.setdefault(n, []).append((m, name, round(g[name] / rank(v, p) - 1, 4)))
    print('smallest numbers of values with a difference', sorted(bad)[:12]); print({n: bad[n] for n in sorted(bad)[:4]})
# the days of one pixel, a request for each quarter of the years, and then the threshold of the same numbers by Earth Engine
places = {'dry west': (72.5, 27.0), 'Chintamani': (78.05, 13.4), 'Western Ghats': (75.7, 13.3)}
rain = ee.ImageCollection('UCSB-CHG/CHIRPS/DAILY').select('precipitation')
YEARS = ((2000, 2009), (2009, 2017), (2017, 2025))
for k, p in places.items():
    for a, b in YEARS:
        if f'rain {k} {a}' not in found(): ask(f'rain {k} {a}', lambda: rain.filterDate(f'{a}-07-01', f'{b}-07-01').getRegion(ee.Geometry.Point(p), 5566).slice(1).map(lambda r: ee.List(r).get(4)))
print('requests', total())
