"""Compare the Lean reference with CoRE Stack's cropping intensity on Earth Engine.

Usage: python check_cropping.py BACKEND_GIT WORKDIR KEY.json
Runs generate_gee_asset, as written before and after the fix 69a03e27 and at the current revision, on
made-up land cover maps of a few small zones. Nothing is exported. Needs `lake build`."""
import ast, json, pathlib, subprocess, sys
from fractions import Fraction
import ee
here = pathlib.Path(__file__).resolve().parent
repo, work, key = sys.argv[1:4]
info = json.load(open(key)); ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
FIX, NOW = '69a03e27', 'd5cdc25d74709680d4616a6344f4fd75a90a5520'
FIRST, LAST = 2017, 2021
STEP = 10/111319.49079327358
CLASSES = ee.List([8, 9, 10, 11, 6, 7, 12, 1])
GRID = ee.Projection('EPSG:4326', [STEP, 0, 0, 0, -STEP, 0])

def lulc(year):
    """Random classes. Zone 3 has no cropland, and cropland is rarer in the early years."""
    r = ee.Image.random(year).multiply(8 if year > 2018 else 16).floor().toInt()
    crop = r.where(r.gt(7), 4).remap(ee.List.sequence(0, 7), CLASSES)
    return crop.where(ee.Image.pixelLonLat().select('longitude').gt(850000*STEP+25*STEP), 6).rename('predicted_label').reproject(GRID)

def zone(i):
    x, y = 850000+10*i, 145000
    return ee.Feature(ee.Geometry.Rectangle([x*STEP, y*STEP, (x+8)*STEP, (y+8)*STEP], 'EPSG:4326', False), {'uid': str(i), 'id': str(i)})
ZONES = ee.FeatureCollection([zone(i) for i in range(4)])

class EE:
    """ee, with the yearly land cover assets replaced by the made-up maps."""
    def __getattr__(self, name): return getattr(ee, name)
    class Image:
        def __new__(cls, x=None): return lulc(int(x.split('_')[-4][:4])) if isinstance(x, str) else ee.Image(x)
        constant, pixelArea = staticmethod(ee.Image.constant), staticmethod(ee.Image.pixelArea)

def theirs(rev, start, end):
    code = subprocess.run(['git', '-C', repo, 'show', f'{rev}:computing/cropping_intensity/cropping_intensity.py'], capture_output=True, text=True, check=True).stdout
    fn, = [n for n in ast.parse(code).body if isinstance(n, ast.FunctionDef) and n.name == 'generate_gee_asset']
    got = {}
    env = dict(ee=EE(), GEE_PATHS={'MWS': {'GEE_ASSET_PATH': ''}}, get_gee_dir_path=lambda *a, **k: '', is_gee_asset_exists=lambda a: False,
               export_vector_asset_to_gee=lambda fc, *a: got.update(fc=fc))
    exec(compile(ast.Module([fn], []), rev, 'exec'), env)
    known = dict(roi=ZONES, asset_id='a', description='d', filename='d', asset_suffix='x', asset_folder_list=[], app_type='MWS', start_year=start, end_year=end, zoi=None)
    env['generate_gee_asset'](**{a.arg: known[a.arg] for a in fn.args.args})
    return {f['properties']['uid']: f['properties'] for f in got['fc'].getInfo()['features']}

years = range(FIRST, LAST+1)
stack = ee.Image.pixelArea().rename('a').addBands([lulc(y).rename(f'c{y}') for y in years])
rows = [ee.Dictionary(stack.reduceRegion(ee.Reducer.toList(len(years)+1), zone(i).geometry(), crs=GRID)).get('list') for i in range(4)]
pixels = ee.List(rows).getInfo()
def reference(last):
    f = pathlib.Path(work)/'zones.txt'
    f.write_text('\n'.join(';'.join('%d/%d ' % Fraction(p[0]).as_integer_ratio()+' '.join(str(int(c)) for c in p[1:last-FIRST+2]) for p in z) for z in pixels)+'\n')
    out = subprocess.run([here/'.lake/build/bin/cropping', str(f)], capture_output=True, text=True, check=True).stdout.splitlines()
    return [[None if v == '-' else float(Fraction(v)) for v in l.split(' ')] for l in out]
print('pixels per zone', [len(z) for z in pixels])

def compare(title, got, ys, last=LAST):
    want, bad, worst, blank = reference(last), 0, 0., 0
    for i in range(4):
        for y in ys:
            g, w = got[str(i)].get(f'cropping_intensity_{y}'), want[i][y-FIRST]
            if w is None:
                blank += 1
                if y == ys[0]: print(f'  zone {i} was never cropped: the reference says missing, theirs says {g}')
                continue
            d = abs(g-w); bad += d > 1e-6; worst = max(worst, d)
    print(f'{title}: {bad} of {4*len(ys)-blank} differ, largest {worst:.4f}')

for rev, name in ((FIX+'^', 'before the fix'), (FIX, 'after the fix'), (NOW, 'current')):
    compare(f'{name}, asked for {FIRST} to {LAST}', theirs(rev, FIRST, LAST), list(years))
    compare(f'{name}, asked for 2019 to {LAST}', theirs(rev, 2019, LAST), [2019, 2020, 2021])
old, new = theirs(NOW, FIRST, 2019), theirs(NOW, 2019, LAST)
merged = {u: {**old[u], **new[u]} for u in old}
compare(f'current, made to 2019 and then extended to {LAST}', merged, list(years))
for y in years: print(f'  zone 0, {y}: extended {merged["0"][f"cropping_intensity_{y}"]:.3f}, made at once {reference(LAST)[0][y-FIRST]:.3f}')
