"""Entries 149 and 148 on one real water body of Chintamani of 2.27 ha: the project's own compute_metrics for the year from July 2022, and the pixels around it. `ask` asks Earth Engine; without it $PY after places_env.sh.
It counts pixels of 30 m in degrees around one water body."""
import json, math, pathlib, sys
HERE = pathlib.Path(__file__).resolve().parent; ROOT = HERE.parents[4]; UID = '5829795'
body = [f for f in json.loads((ROOT / 'native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json').read_text())['features'] if f['properties']['UID'] == UID][0]['geometry']
if 'ask' in sys.argv:
    from region import *
    import project
    for n in ('sklearn', 'sklearn.linear_model', 'sklearn.preprocessing', 'geemap', 'geemap.colormaps', 'rasterio', 'rasterio.plot'): project.stub(n)
    begin(); w = project_module('computing/water_rejuvenation/water_rejuventation.py'); w.SRTM_DIGITAL_ELEVATION = 'USGS/SRTMGL1_003'
    class C: SINGLE_KHARIF, SINGLE_NON_KHARIF, DOUBLE_CROPPING, TRIPLE_ANNUAL_PERENNIAL = 8, 9, 10, 11
    w.LulcClass = C; cloud = lambda i: i.updateMask(i.select('QA_PIXEL').bitwiseAnd(31).eq(0)).updateMask(i.select('QA_RADSAT').eq(0))
    B = ee.Feature(ee.Geometry(body)); L = 'projects/corestack-datasets/assets/datasets/LULC_v3_river_basin/pan_india_lulc_v3_2022_2023'
    ls = ee.ImageCollection('LANDSAT/LC08/C02/T1_TOA').filterDate('2022-07-01', '2023-06-30').filterBounds(B.geometry()).map(cloud); e, crop, nd = w.calculate_elevation(ls, L); c = w.get_centroid_point(B)
    once('149 the project', lambda: ee.Feature(w.compute_metrics(ee.Feature(c), e, nd, crop)).toDictionary()); once('149 centre', lambda: ee.Dictionary({'at': ee.Feature(c).geometry().coordinates(), 'height': e.reduceRegion(ee.Reducer.mean(), ee.Feature(c).geometry(), 30).get('elevation')}))
    h = ee.ImageCollection('NASA/HLS/HLSS30/v002').filterDate('2023-01-01', '2023-02-01').filterBounds(B.geometry()).map(lambda i: i.normalizedDifference(['B8', 'B4'])).median()
    once('149 the pixels', lambda: ee.Image.cat([ee.Image.pixelLonLat(), nd.unmask(-9), ee.Image(L).unmask(0), e, h.unmask(-9)]).reduceRegion(ee.Reducer.toList(6), ee.Feature(c).geometry().buffer(1530), 30)); print(total()); sys.exit()
from shapely.geometry import shape, box, Point
F = json.loads((HERE / 'found.json').read_text()); got = F['149 the project']['answer']; at = F['149 centre']['answer']; px = F['149 the pixels']['answer']['list']; (lon, lat), top = at['at'], at['height']; print('height of the centre', top, 'pixels', len(px))
P30 = 30 / 111319.49079327358; t = math.radians(lat); a, e2 = 6378137, 0.00669437999014; n = a / math.sqrt(1 - e2 * math.sin(t) ** 2); kx = math.radians(1) * n * math.cos(t); ky = math.radians(1) * n * (1 - e2) / (1 - e2 * math.sin(t) ** 2)
P = [(math.hypot((x - lon) * kx, (y - lat) * ky), nd, int(c), el, v, (x, y)) for x, y, nd, c, el, v in px]
def weight(x, y, r):
    """share of the pixel in the circle, from 20 by 20 points"""
    return sum(math.hypot((x + P30 * (i + .5) / 20 - P30 / 2 - lon) * kx, (y + P30 * (j + .5) / 20 - P30 / 2 - lat) * ky) <= r for i in range(20) for j in range(20)) / 400
print('ring  mean of the project, count of the project | exact: mean, area in pixels | centres: mean, count | crops in the ring, all pixels')
worst = [0, 0]; apart = []
for r in range(100, 1501, 50):
    near = [p for p in P if r - 80 < p[0] < r + 30]; ok = [p for p in near if p[2] in (8, 9, 10, 11) and p[3] < top and p[1] > -8]; w = [(weight(*p[5], r) - weight(*p[5], r - 50), p[1]) for p in ok]; W = sum(q for q, _ in w); c = [p[1] for p in ok if r - 50 < p[0] <= r]; ring = [p for p in near if r - 50 < p[0] <= r]
    m, k = got[f'{r}m_NDMI'], got[f'{r}m_pixel_count']; x = sum(q * v for q, v in w) / W if W else None; z = sum(c) / len(c) if c else None
    if x is not None: worst = [max(worst[0], abs(x - m)), max(worst[1], abs(z - m) if z is not None else 0)]
    if x is not None and z is not None: apart.append((round(abs(x - z), 4), r, len(c)))
    if r <= 350 or r in (600, 1000, 1500): print(r, round(m, 4), k, '|', x and round(x, 4), round(W, 1), '|', z and round(z, 4), len(c), '|', sum(p[2] in (8, 9, 10, 11) for p in ring), len(ring))
print('largest difference of the project from exact parts and from centres', [round(x, 5) for x in worst]); print('exact parts and centres apart: difference, ring, pixels', sorted(apart)[-3:]); print('rings with -1', [r for r in range(100, 1501, 50) if got[f'{r}m_NDMI'] == -1], 'with a true mean below 0', sum(-1 < got[f'{r}m_NDMI'] < 0 for r in range(100, 1501, 50)))
R = 140 * math.log(2.290090875470593 + .05) + 500; z = [p for p in P if p[0] <= R and p[4] > -8]; water = [p for p in z if p[2] in (2, 3, 4)]; f = lambda q: round(sum(p[4] for p in q) / len(q), 4) if q else None
print('zone of', round(R), 'm: pixels', len(z), 'water', len(water), '| NDVI of January 2023: all', f(z), 'without water', f([p for p in z if p[2] not in (2, 3, 4)]), 'crops', f([p for p in z if p[2] in (8, 9, 10, 11)]), sum(p[2] in (8, 9, 10, 11) for p in z), 'water', f(water))
