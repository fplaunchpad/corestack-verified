"""Items 3 and 7, checked in a second way: which watersheds each layer has, and the yearly mean without the program."""
from common13 import *
from collections import Counter
from shapely.geometry import shape
L = {n: layer(f'B/{n}.json') for n in ('ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_crop', 'ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_tree', 'drought.chik_ballapur_chintamani_drought', 'crop_intensity.chik_ballapur_chintamani_intensity', 'mws_layers.deltaG_well_depth_chik_ballapur_chintamani')}
ids = {n.split('.')[1][:45]: Counter(f['properties'].get('uid') for f in fs) for n, fs in L.items()}; all_ = set().union(*ids.values())
W = layer('A/swb.surface_waterbodies_chik_ballapur_chintamani.json')
for n, c in ids.items():
    print(n, sum(c.values()), 'distinct', len(c), 'twice', [k for k, v in c.items() if v > 1][:5], 'missing', sorted(all_ - set(c), key=str)[:6]); lost = [w for w in W if w['properties'].get('mws_uid_list') not in c]; print('   lost water bodies', len(lost), 'area', sum(float(w['properties']['total_area']) for w in lost) / sum(float(w['properties']['total_area']) for w in W))
K = L['ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_crop']; print(sorted(K[0]['properties'])[-6:], [k for k in K[0]['properties'] if not k.startswith('20')])
g = lambda f: {d: float(v) for d, v in f['properties'].items() if d[:2] == '20' and v not in (None, '', 'None')}
def yearly(skip, weigh=None):
    s = n = 0
    for f in K:
        w = weigh(f) if weigh else 1; r = g(f)
        for y in range(2017, 2025):
            v = [x for d, x in r.items() if f'{y}-07' <= d < f'{y + 1}-07' and int(d[5:7]) not in skip]
            if v: s += w * sum(v) / len(v); n += w
    return s / n
for name, w in (('plain', None), ('by area', lambda f: ha(shape(f['geometry'])))): b = yearly((), w); print(name, round(b, 4), [round(yearly(s, w) - b, 4) for s in ((7, 8), (8, 9, 10, 11))])
crop = {f['properties']['uid']: f['properties'] for f in L['crop_intensity.chik_ballapur_chintamani_intensity']}
def cropped(f): p = crop.get(f['properties'].get('uid')); return sum(float(p[k + '_2021'] or 0) for k in ('single_cropped_area', 'doubly_cropped_area', 'triply_cropped_area')) if p else 0
b = yearly((), cropped); print('by cropped area', round(b, 4), [round(yearly(s, cropped) - b, 4) for s in ((7, 8), (8, 9, 10, 11))])
vals = [x for f in K for x in g(f).values()]; print('all values', len(vals), sum(vals) / len(vals)); zero = sum(x == 0 for x in vals); print('zeros', zero, 'below .05', sum(x < .05 for x in vals), 'without zeros', sum(vals) / (len(vals) - zero)); print('per year', {y: round(sum(sum(v) / len(v) for f in K for v in [[x for d, x in g(f).items() if f'{y}-07' <= d < f'{y+1}-07']] if v) / len(K), 3) for y in range(2017, 2025)})
V = layer('C/panchayat_boundaries.chik_ballapur_chintamani.json'); c = Counter(shape(f['geometry']).wkb for f in V); print('villages', len(V), 'distinct shapes', len(c), 'names', len({f['properties']['vill_name'] for f in V}), 'ids', len({f['properties']['vill_ID'] for f in V}), 'most often', c.most_common(1)[0][1])
