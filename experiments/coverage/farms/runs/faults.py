"""The runs behind faults.md. P is a Python with rasterio, geopandas and shapely."""
import datetime, json, pathlib, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).parent))
import numpy as np, pandas as pd, geopandas as gpd, rasterio
from rasterio.transform import from_origin
from shapely.geometry import box
from project import et, convert, windows

print('1. the maps of two zones are read on a grid that begins at the corner of the farms')
s = 0.00027; rng = np.random.default_rng(5)
with tempfile.TemporaryDirectory() as d:
    def write(name, a, nodata=np.nan):
        p = f'{d}/{name}.tif'
        with rasterio.open(p, 'w', driver='GTiff', height=a.shape[1], width=a.shape[2], count=a.shape[0], dtype='float32',
                           crs='EPSG:4326', transform=from_origin(78, 13.1, s, s), nodata=nodata) as o: o.write(a.astype('float32'))
        return p
    def farm_mean(p, g, bounds):
        data, t = et._read_raster_clipped(p, bounds); return et._extract_farm_zonal_means(data, g, t)
    def true_mean(p, g):
        with rasterio.open(p) as r: return et._extract_farm_zonal_means(r.read(), g, r.transform)
    step = np.zeros((1, 40, 40)); step[:, :, 20:] = 4          # 0 mm in the west, 4 mm in the east
    p = write('step', step)
    g = box(78 + 20 * s, 13.1 - 12 * s, 78 + 22 * s, 13.1 - 10 * s)     # two by two pixels, all in the east
    for f in (0, .25, .4, .5, .6, .75):
        b = (78 + (5 + f) * s, 13.1 - 30 * s, 78 + 35 * s, 13.1 - 5 * s)
        print(f'   farms begin {f} of a pixel in: mean {farm_mean(p, g, b)[0]:.3f}, on the grid of the map {true_mean(p, g)[0]:.3f}')
    noisy = 3 + rng.normal(0, .5, (1, 200, 200)); q = write('noisy', noisy)
    b = (78 + 3.5 * s, 13.1 - 190.2 * s, 78 + 190.1 * s, 13.1 - 4.5 * s); data, t = et._read_raster_clipped(q, b); dif = []
    with rasterio.open(q) as r: full, T = r.read(), r.transform
    for _ in range(500):
        x, y = rng.uniform(10, 180, 2); w, h = rng.uniform(1.5, 5, 2)
        g = box(78 + x * s, 13.1 - (y + h) * s, 78 + (x + w) * s, 13.1 - y * s)
        if g.within(box(*b)): dif.append(abs(et._extract_farm_zonal_means(data, g, t)[0] - et._extract_farm_zonal_means(full, g, T)[0]))
    print(f'   {len(dif)} farms, neighbouring pixels independent, mean 3, spread 0.5: median difference {np.median(dif):.3f}, largest {max(dif):.3f}')

    print('2. -9999 in the first zone')
    a, c = np.full((1, 4, 4), -9999.), np.full((1, 4, 4), 3.)
    for label, nod in (('declared', -9999), ('not declared', None), ('declared as NaN', np.nan)):
        m, _ = et._read_raster_clipped([write('a', a, nod), write('c', c, nod)], (78, 13.1 - 4 * s, 78 + 4 * s, 13.1)); print('  ', label, m[0, 0])
    a[:] = -5
    m, _ = et._read_raster_clipped([write('a', a, -9999), write('c', c, -9999)], (78, 13.1 - 4 * s, 78 + 4 * s, 13.1)); print('   -5 in the first zone', m[0, 0])

print('3. fields without an id')
def feature(i, x, **p): return {'type': 'Feature', 'id': i, 'geometry': box(78 + x, 13, 78 + x + .001, 13.001).__geo_interface__, 'properties': p} if i is not None else \
    {'type': 'Feature', 'geometry': box(78 + x, 13, 78 + x + .001, 13.001).__geo_interface__, 'properties': p}
rec = [dict(farm_uid=i, plus_code=i, cell_token='c', alu_type='field', geometry_geojson=json.dumps(box(78 + k / 100, 13, 78 + k / 100 + .001, 13.001).__geo_interface__),
            properties_json=json.dumps(dict(area_sq_m=100. + k, class_confidence=.9, capture_timestamp_sec=1000 + k))) for k, i in enumerate(['A', '', '', '', 'B'])]
k = convert._drop_duplicate_farm_ids(convert._build_geodataframe(rec)); print('   5 fields, 3 of them without an id: kept', list(k.farm_id), list(k.area_m2))

print('4. another kind of feature with the id of a field takes its crops')
def meta(i, kind, when, crop=None):
    p = dict(alu_type=kind, capture_timestamp_sec=when, class_confidence=.9, area_sq_m=100)
    if crop: p['monitoring_prediction'] = [dict(crop_1=crop, conf_1=.8, start_timestamp_sec=1561939200, end_timestamp_sec=1572566400)]
    return dict(farm_uid=i, plus_code=i, cell_token='c', alu_type=kind, geometry_geojson='{}', properties_json=json.dumps(p))
def crops(records):
    m = et._drop_duplicate_farm_ids(et._build_metadata_geodataframe(records), label='metadata')
    return et._build_crop_year_table(m)[['farm_id', 'year', 'crop1']].values.tolist()
print('   the field alone            ', crops([meta('A', 'field', 1000, 'RICE')]))
print('   and a newer dug well       ', crops([meta('A', 'field', 1000, 'RICE'), meta('A', 'dug_well', 2000)]))

print('5. two crops in one year')
t = lambda y, m, d: datetime.datetime(y, m, d, tzinfo=datetime.timezone.utc).timestamp()
pr = lambda c, q, a, b: dict(crop_1=c, conf_1=q, start_timestamp_sec=a, end_timestamp_sec=b)
farm = pd.DataFrame([dict(farm_id='A', monitoring_prediction=[pr('RICE', .95, t(2019, 7, 5), t(2019, 11, 1)), pr('GROUNDNUT', .4, t(2019, 12, 1), t(2020, 4, 5))])])
print('  ', et._build_crop_year_table(farm)[['year', 'crop1', 'conf1']].values.tolist())

print('6. windows of the NDVI series')
seen, last = windows(datetime.datetime(2017, 7, 1), datetime.datetime(2026, 6, 30)); print('  ', [f'{a}..{b}' for a, b in seen][:3], '...', last, len(seen))
