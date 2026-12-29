"""Entry 3 on made-up outlines in the real ET image of July 2017 to June 2018: the project's et_fldas for 60 shapes of 250 to 1,000 ha in Bundelkhand, beside the exact mean over the pixels of at least 0.
`ask` asks Earth Engine (.tools/venv). Without it nothing is asked, and shapely is needed ($PY after places_env.sh). It counts made-up shapes."""
import json, math, pathlib, random, sys
HERE = pathlib.Path(__file__).resolve().parent; random.seed(7)
def blob(ha):
    x, y = 79.35 + .5 * random.random(), 25.15 + .5 * random.random(); r = math.sqrt(ha * 1e4 / math.pi) / 111320 * 1.15; a = sorted(random.random() * 2 * math.pi for _ in range(11))
    return [[round(x + r * (.75 + .5 * random.random()) * math.cos(t) / math.cos(math.radians(y)), 6), round(y + r * (.75 + .5 * random.random()) * math.sin(t), 6)] for t in a]
SHAPES = [blob(ha) for ha in (250, 500, 1000) for _ in range(20)]
if 'ask' in sys.argv:
    from region import *
    begin(); AL = 'projects/corestack-datasets-alpha/assets/datasets/ET_FLDAS/'; m = project_module('computing/mws/evapotranspiration.py'); kept = []
    m.ET_FLDAS_ANNUAL = AL + 'ET_annual/ET_'; m.export_vector_asset_to_gee = lambda fc, *a: kept.append(fc) or 'made-up'
    def run():
        m.et_fldas(ee.FeatureCollection([ee.Feature(ee.Geometry.Polygon([s], 'EPSG:4326', False), {'uid': f'{k:02}'}) for k, s in enumerate(SHAPES)]), '2017-07-01', '2018-06-30', True, '', ''); return kept[-1].map(lambda f: ee.Feature(None, f.toDictionary()))
    table('3 the project, 60 shapes', run); im = ee.Image(AL + 'ET_annual/ET_2017_2018_Hydroyear')
    once('3 the pixels of Bundelkhand', lambda: ee.Image.cat([ee.Image.pixelLonLat(), im.multiply(86400).unmask(-9)]).reduceRegion(ee.Reducer.toList(3), ee.Geometry.Rectangle([79.3, 25.1, 79.9, 25.7], 'EPSG:4326', False), crs='EPSG:4326', crsTransform=[.01, 0, 65.57, 0, -.01, 37.93])); print(total()); sys.exit()
from shapely.geometry import Polygon, box, Point
F = json.loads((HERE / 'found.json').read_text()); got = {f['properties']['uid']: f['properties'].get('2017-07-01') for f in F['3 the project, 60 shapes']['answer']['features']}; px = F['3 the pixels of Bundelkhand']['answer']['list']; rows = []
for k, s in enumerate(SHAPES):
    g = Polygon(s).buffer(0); v = got[f'{k:02}']; q = [(g.intersection(box(x - .005, y - .005, x + .005, y + .005)).area / 1e-4, g.contains(Point(x, y)), e) for x, y, e in px if abs(x - g.centroid.x) < .05 and abs(y - g.centroid.y) < .05]
    q = [t for t in q if t[0] > 0]; w = [t for t in q if t[2] >= 0]; A = sum(t[0] for t in w); exact = sum(a * e for a, _, e in w) / A; c = [e for _, i, e in w if i]
    rows.append((None if v is None else v / exact - 1, k, round(exact, 1), None if v is None else round(v, 1), round(sum(t[0] for t in q), 2), len(c), None if not c else round(sum(c) / len(c) / exact - 1, 4), g.is_valid))
print('pixels', len(px), 'negative', sum(e < 0 for *_, e in px), 'from', min(round(e, 1) for *_, e in px), 'to', max(round(e, 1) for *_, e in px)); print('project / exact - 1, shape, exact mm, project mm, area in pixels, centres inside, mean of centres / exact - 1')
have = sorted(r for r in rows if r[5]); none = [r for r in rows if not r[5]]
for r in have[:3] + have[-3:] + none: print(r)
for n, r in ((ha, rows[20 * j:20 * j + 20]) for j, ha in enumerate((250, 500, 1000))): print(n, 'ha: off by more than 10%', sum(t[5] == 0 or abs(t[0]) > .1 for t in r), 'of', len(r), 'without a centre', sum(t[5] == 0 for t in r), '| mean of the centres off by at most', max(abs(t[6]) for t in r if t[5]))
