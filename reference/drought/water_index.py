"""VCI from `get_monthly_vci` with the NDWI of the code and with near and shortwave infrared.
Usage: water_index.py REPO KEY [REVISION]. With a revision that has a fix, only runs its `get_monthly_vci` against the original."""
import ast, subprocess, json, sys, random, ee
repo, key = sys.argv[1:3]
info = json.load(open(key)); ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
show = lambda rev: subprocess.run(['git', '-C', repo, 'show', rev + ':computing/drought/generate_layers.py'], capture_output=True, text=True, check=True).stdout
src = show('d5cdc25d')
want = ('get_monthly_vci', 'get_day_of_year', 'modis_ndvi_ndwi', 'concat', 'date2str', 'rename_column', 'rename_column_with_transformation', 'vci_table')
YEAR = 2022
def load(text):
    env = dict(ee=ee, current_year=YEAR, modis_available_from_year=2000, modis_scale=500, MODIS_TERRA_SURFACE_REFLECTANCE='MODIS/061/MOD09A1')
    for n in ast.walk(ast.parse(text)):
        if isinstance(n, ast.FunctionDef) and n.name in want: exec(compile(ast.Module([n], []), 'x', 'exec'), env)
    both = env['modis_ndvi_ndwi'](); env['modis_ndvi'], env['modis_ndwi'] = both.select('NDVI'), both.select('NDWI')
    return env
old = '["sur_refl_b04", "sur_refl_b02"]'; assert src.count(old) == 1
fixed = src.replace(old, '["sur_refl_b02", "sur_refl_b06"]').replace('"sur_refl_b04"]  # Red', '"sur_refl_b04", "sur_refl_b06"]  # Red')
assert fixed.count('sur_refl_b06') == 2
rng = random.Random(9)
crop = ee.ImageCollection('GOOGLE/DYNAMICWORLD/V1').filterDate(f'{YEAR}-07-01', f'{YEAR}-10-31').select('label').mode().eq(4)
pts = ee.FeatureCollection([ee.Feature(ee.Geometry.Point([rng.uniform(74.5, 83), rng.uniform(13, 26)]), {'i': i}) for i in range(200)])
pts = crop.unmask(0).reduceRegions(pts, ee.Reducer.first(), 30).filter(ee.Filter.eq('first', 1))
keep = pts.limit(60).getInfo()['features']
fc = ee.FeatureCollection([ee.Feature(ee.Geometry.Point(f['geometry']['coordinates']).buffer(250), {'i': f['properties']['i'], 'uid': str(f['properties']['i']), 'kharif_cropped_sqkm_%d' % YEAR: 1}) for f in keep])
print(len(keep), 'cropland places')
mask = ee.Image.constant(1)
cls = lambda v: 3 if v <= 40 else 2 if v <= 60 else 1
if len(sys.argv) > 3:
    a, b = [{f['properties']['i']: next(v for k, v in f['properties'].items() if k.startswith('vci_')) for f in load(x)['get_monthly_vci'](ee.Date(f'{YEAR}-08-07'), fc, mask).getInfo()['features']} for x in (src, show(sys.argv[3]))]
    print('get_monthly_vci,', len(a), 'places, median', [round(sorted(x.values())[len(x)//2], 1) for x in (a, b)], 'severe', [sum(cls(v) == 3 for v in x.values()) for x in (a, b)])
    sys.exit()
for start in (f'{YEAR}-07-10', f'{YEAR}-08-07', f'{YEAR}-09-04'):
    out = []
    for text in (src, fixed):
        env = load(text); s = env['get_day_of_year'](ee.Date(start)); year = lambda y, b: env['modis_ndvi' if b == 'NDVI' else 'modis_ndwi'].filter(ee.Filter.calendarRange(y, y, 'year')).filter(ee.Filter.calendarRange(s, s.add(28), 'day_of_year')).select(b).mean()
        part = {}
        for b in ('NDVI', 'NDWI'):
            c = ee.ImageCollection([year(y, b) for y in range(2000, YEAR + 1)]); lo, hi = c.min(), c.max()
            part[b] = year(YEAR, b).subtract(lo).divide(hi.subtract(lo)).multiply(100)
        img = part['NDVI'].rename('v').addBands(part['NDWI'].rename('w')).addBands(part['NDVI'].min(part['NDWI']).rename('m'))
        out.append({f['properties']['i']: f['properties'] for f in img.reduceRegions(fc, ee.Reducer.mean(), 500).getInfo()['features']})
    ids = [i for i in out[0] if out[0][i].get('m') is not None and out[1].get(i, {}).get('m') is not None]
    med = lambda xs: round(sorted(xs)[len(xs)//2], 1)
    def corr(o):
        x = [o[i]['v'] for i in ids]; y = [o[i]['w'] for i in ids]; a, b = sum(x)/len(x), sum(y)/len(y)
        return round(sum((p-a)*(q-b) for p, q in zip(x, y)) / (sum((p-a)**2 for p in x)*sum((q-b)**2 for q in y))**.5, 2)
    green = [i for i in ids if out[0][i]['v'] > 80]
    print(start, len(ids), 'median VCI', [med([o[i]['m'] for i in ids]) for o in out], 'corr of the NDVI and NDWI parts', [corr(o) for o in out],
          'severe', [sum(cls(o[i]['m']) == 3 for i in ids) for o in out], 'class differs', sum(cls(out[0][i]['m']) != cls(out[1][i]['m']) for i in ids),
          '| NDVI part above 80:', len(green), 'of these severe', [sum(cls(o[i]['m']) == 3 for i in green) for o in out])
print('class of VCI 0, 20, 50, 80:', ee.List([load(src)['vci_table'](x) for x in (0, 20, 50, 80)]).getInfo())
