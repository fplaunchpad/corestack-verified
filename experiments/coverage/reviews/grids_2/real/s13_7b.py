"""Item 7 year by year: does the sign of the change hold?"""
from common13 import *
K = layer('B/ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_crop.json'); g = lambda f: {d: float(v) for d, v in f['properties'].items() if d[:2] == '20' and v not in (None, '', 'None')}; R = [g(f) for f in K]
def m(y, skip): l = [sum(v) / len(v) for r in R for v in [[x for d, x in r.items() if f'{y}-07' <= d < f'{y+1}-07' and int(d[5:7]) not in skip]] if v]; return sum(l) / len(l)
for y in range(2017, 2025):
    mon = {k: [x for r in R for d, x in r.items() if d[:7] == f'{y + (k < 7)}-{k:02}'] for k in range(1, 13)}; a = {k: sum(v) / len(v) for k, v in mon.items() if v}
    print(y, round(m(y, ()), 3), 'no Jul-Aug', f'{m(y, (7, 8)) - m(y, ()):+.3f}', 'no Aug-Nov', f'{m(y, (8, 9, 10, 11)) - m(y, ()):+.3f}', 'least', min(a, key=a.get), 'most', max(a, key=a.get))
from shapely.geometry import shape
from collections import Counter
V = layer('C/panchayat_boundaries.chik_ballapur_chintamani.json'); c = Counter(shape(f['geometry']).wkb for f in V); w, n = c.most_common(1)[0]; s = [f for f in V if shape(f['geometry']).wkb == w]; print(n, 'times one shape of', round(ha(shape(s[0]['geometry']))), 'ha', [f['properties']['vill_name'] for f in s][:6], {f['properties']['vill_ID'] for f in s})
