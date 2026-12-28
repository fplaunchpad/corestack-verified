"""The project's own functions from the checkout, on made-up shapes. Prints what faults.md and boundary.md quote."""
from project import *
def run_aq(w, *rows):
    ws = gpd.GeoDataFrame({'uid': ['a']}, geometry=[w], crs=4326); a = aquifers(*rows)
    r = aq['_compute_aquifer_properties_for_watersheds'](ws, a).iloc[0]; y = aq['compute_watershed_specific_yield'](ws, aq['_prepare_aquifers_for_intersection'](a)).iloc[0]
    print('   class', r.aquifer_class, '| total_weighted_yield %.4f' % r.total_weighted_yield, '| known share %.4f yield %.4f' % (y.yield_known_share, y.weighted_avg_yeild), '|', {c[13:-8]: round(r[c], 2) for c in r.index if c.startswith('principle') and r[c] > 0})
s = lambda a, b: box(78 + a / 100, 13.001, 78 + b / 100, 13.009); W = s(0, 1)

print('1. buffer(0) on shapes that cross themselves')
def fix(p): return h['validate_geometry'](gpd.GeoDataFrame(geometry=[p], crs=4326)).geometry
def degree(p):
    c = [[(repr(x), repr(y)) for x, y in r.coords[:-1]] for r in [p.exterior, *p.interiors]]; return float(sum(atoms([[c]], 'degrees').values()))
E8 = lambda b: Polygon([(78, 13.001), (78.01, 13.001 + b), (78.01, 13.001), (78, 13.009)])
loop = Polygon([(78, 13), (78.01, 13), (78.01, 13.01), (78.004, 13.01), (78.004, 13.012), (78.006, 13.012), (78.006, 13.009), (78, 13.009)])
for name, p in (('figure of eight, equal halves', E8(.008)), ('the same, other direction', E8(.008).reverse()), ('a square with a loop', loop), ('the same, other direction', loop.reverse())):
    g = fix(p); print('   %-30s area kept %.3f  make_valid %.3f' % (name, (g.iloc[0].area if len(g) else 0) / degree(p), shapely.make_valid(p).area / degree(p)))
print('  the aquifer figures with such a polygon of basalt over a watershed of alluvium and basalt'); run_aq(W, ('Basalt', 'Upto 2%', E8(.008)), ('Alluvium', 'Upto 6%', s(0, .3)))
for f in json.load(open(R.parent.parent / 'native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json'))['features']:
    g = shape(f['geometry'])
    if not g.is_valid:
        print('   published water body', f['properties'].get('UID'), shapely.is_valid_reason(g), 'kept', sum(fix(g).area) / float(sum(atoms([of_json(f['geometry'])], 'degrees').values())))

print('2. extraction stage: share by the stored area')
ws = gpd.GeoDataFrame({'uid': ['a', 'b'], 'area_in_ha': [50., 200.]}, geometry=[W, W], crs=4326)
sg = gpd.GeoDataFrame({'class': ['Safe', 'Critical'], 'objectid': [1, 2]}, geometry=[s(0, .7), s(.7, 1)], crs=4326)
print(so['_compute_soge_for_watersheds'](ws, sg)[['uid', 'area_in_ha', 'max_intersection_area_ha', 'pct_area_soge', 'class']].to_string())
print('   a block over 1%:', so['_compute_soge_for_watersheds'](ws[:1].copy(), gpd.GeoDataFrame({'class': ['Critical']}, geometry=[s(.99, 1)], crs=4326))['class'].tolist())

print('3. zones with several polygons')
z = gpd.GeoDataFrame({'ae_regcode': [4, 13, 4]}, geometry=[s(0, .3), s(.3, .7), s(.7, 1)], crs=4326)
h['gpd'].read_file, keep = (lambda *a, **k: z.copy()), gpd.read_file
ws1 = gpd.GeoDataFrame(geometry=[W], crs=4326); print('   shares 4: 60%, 13: 40%. resolve_aez_code gives', h['resolve_aez_code'](ws1))
et['_get_tehsil_polygon'] = lambda *a: W; print('   _get_aez_zones gives', et['_get_aez_zones']('', '', ''))
z = gpd.GeoDataFrame({'ae_regcode': [4] * 20 + [13]}, geometry=[s(i * .00009, (i + 1) * .00009) for i in range(20)] + [s(.0018, 1)], crs=4326); print('   zone 4 with 0.18% in 20 pieces of 0.009%:', et['_get_aez_zones']('', '', ''))
gpd.read_file = keep

print('4. a rock name that is not in the list'); run_aq(W, ('Unclassified', 'Upto 2%', s(0, .7)), ('Basalt', 'Upto 2%', s(.7, 1))); run_aq(W, ('basalt', 'Upto 2%', s(0, 1))); print('   a blank name on 70%, alluvium on 30%'); run_aq(W, ('', 'Upto 2%', s(0, .7)), ('Alluvium', 'Upto 2%', s(.7, 1)))
print('5. polygons that overlap: the same 40% twice, and 60% twice'); run_aq(W, ('Basalt', 'Upto 3%', s(0, .4)), ('Basalt', 'Upto 1%', s(0, .4))); run_aq(W, ('Basalt', 'Upto 3%', s(0, .6)), ('Basalt', 'Upto 3%', s(0, .6)))
print('6. blank Lithology_')
a = aquifers(('Basalt', 'Upto 2%', W)); a['Lithology_'] = ''
try: print('  ', aq['_compute_aquifer_properties_for_watersheds'](gpd.GeoDataFrame({'uid': ['a']}, geometry=[W], crs=4326), a).iloc[0].Lithology_)
except Exception as e: print('  ', type(e).__name__, e)

print('7. ties: which of n equal polygons is taken (position)')
for n in (2, 5, 16, 17, 40):
    d = pd.DataFrame({'intersection_area_m2': [1.] * n}); print('  ', n, d.sort_values('intersection_area_m2', ascending=False).index[0], end=';')
print(); same = [('Alluvium', 'Upto 2%', s(0, .5)), ('Basalt', 'Upto 2%', s(.5, 1))]; run_aq(W, *same); run_aq(W, *same[::-1])

print('8. farm on the edges of a pixel without data')
T = Affine(8.983152841195215e-05, 0, 77.8686, 0, -8.983152841195215e-05, 13.7177); band = np.full((1, 40, 40), 5., 'float32'); bad = 0; far = 0
import itertools
for r, c in itertools.product(range(1, 39), range(1, 39)):
    x0, y0 = T * (c, r); x1, y1 = T * (c + 1, r + 1); b = band.copy(); b[0, r, c] = np.nan
    v = et['_extract_farm_zonal_means'](b, box(round(x0, 15), round(y1, 15), round(x1, 15), round(y0, 15)), T)[0]; bad += np.isfinite(v)
    v = et['_extract_farm_zonal_means'](b, box(round(x0, 8), round(y1, 8), round(x1, 8), round(y0, 8)), T)[0]; far += np.isfinite(v)
print('   corners as computed:', bad, 'of 1444 get the value next door; corners with 8 decimals:', far)
w = et['_farm_pixel_weights'](box(*(T * (3, 6)), *(T * (5, 4))), T, 0, 40, 0, 40); print('   weights', [(r, c, round(v / 8.983152841195215e-05**2, 6)) for r, c, v in w])

print('9. farm cropping intensity')
with tempfile.TemporaryDirectory() as t:
    T2 = Affine(.0001, 0, 78, 0, -.0001, 13.001); codes = {2017: [8, 6, 6], 2018: [8, 8, 6], 2019: [8, 8, 8], 2020: [0, 0, 8]}
    def put(y, row):
        with rasterio.open(f'{t}/{y}.tif', 'w', driver='GTiff', height=1, width=3, count=1, dtype='uint8', crs='EPSG:4326', transform=T2) as d: d.write(np.array([[row]], 'uint8'))
    for y, r in codes.items(): put(y, r)
    def paths(a, b, d=None):
        if not os.path.exists(f'{t}/{a}.tif'): raise FileNotFoundError
        return [f'{t}/{a}.tif']
    m = types.ModuleType('computing.local_compute_helper'); m.__dict__.update({k: h[k] for k in ('ALL_CROP_CLASSES', 'SINGLE_CROP_CLASSES', 'compute_cropping_intensity')}, LULC_BASE_DIR=t, resolve_lulc_raster_paths=paths)
    sys.modules['computing'] = types.ModuleType('computing'); sys.modules['computing.local_compute_helper'] = m
    lu = pull('computing/farm_boundaries/lulc_intersection.py', {'_farm_pixel_window', '_farm_pixel_weights', 'compute_farm_cropping_intensity', 'INITIAL_YEAR'}, np=np, pd=pd, box=box, rasterio=rasterio, Window=Window, LulcClass=C, LULC_BASE_DIR=t, **{k: m.__dict__[k] for k in ('ALL_CROP_CLASSES', 'SINGLE_CROP_CLASSES', 'compute_cropping_intensity', 'resolve_lulc_raster_paths')})
    fa = gpd.GeoDataFrame({'farm_id': ['f']}, geometry=[box(78, 13.0009, 78.0003, 13.001)], crs=4326); out = sys.stdout; sys.stdout = open(os.devnull, 'w')
    one = [lu['compute_farm_cropping_intensity'](fa, y).crop_intensity.round(4).tolist()[0] for y in range(2017, 2021)]; al = et['compute_farm_cropping_intensity'](fa, range(2017, 2021)).crop_intensity.round(4).tolist()
    sys.stdout = out; print('   year by year (lulc_intersection)', one, ' all at once (et_intersection)', al)
    maps = [lambda p, r=r: r[p[1]] for r in codes.values()]; g = (78, '13.001', '0.0001', '0.0001', 1, 3); fr = rect(78, '13.0009', '78.0003', '13.001')
    for gap in ('zero', 'known'): print('   rule,', gap, [rule.intensity(fr, g, maps, y, gap)['intensity'] for y in range(4)])

print('10. the extraction stage of the real watersheds, one block over all of them')
import math
f = gpd.read_file(R.parent.parent / 'native/build/india/watersheds.json')[['uid', 'area_in_ha', 'geometry']]; f['area_in_ha'] = f.area_in_ha.astype(float)
q = so['_compute_soge_for_watersheds'](f.copy(), gpd.GeoDataFrame({'class': ['Safe'], 'objectid': [1]}, geometry=[box(77, 13, 79, 14)], crs=4326))
print('   pct_area_soge from %.3f to %.3f' % (q.pct_area_soge.min(), q.pct_area_soge.max()))
r = []
for x in f.itertuples():
    b = x.geometry.bounds; c = math.radians((b[1] + b[3]) / 2); true = f.loc[[x.Index]].to_crs(6933).area.iloc[0]
    # the same outline on a sphere: density R2 cos(lat), taken at the middle of the outline
    e2 = 2 / 298.257223563 - 1 / 298.257223563 ** 2; k = (1 - e2 * math.sin(c) ** 2) ** 2 / (6378137. ** 2 * (1 - e2))
    r.append((x.area_in_ha * 1e4 / true / k) ** .5)
print('   radius of the sphere that gives the stored areas: %.0f to %.0f m' % (min(r), max(r)))
