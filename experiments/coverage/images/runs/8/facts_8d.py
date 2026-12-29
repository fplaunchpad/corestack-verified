"""Requests 4 to 6: the project's own predict_daily_et with its stored trees of zone 8, at 25 points of 6 km by 6 km, against section 3 of rule 8.
usage: facts_8d.py AET HELPER TREES. AET and HELPER are copies of computing/et_downscale/aet.py and helper.py at 800ff992, and TREES is a file outside the repository in which the stored trees are kept."""
import ast, json, pathlib, re, sys
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
from fractions import Fraction as F
from earth import *
import rule as r
aet, helper, kept = map(pathlib.Path, sys.argv[1:4]); ZONE = 'projects/corestack-datasets-beta/assets/models_downscaling_et/rf_aez8_final'; w = {'ee': ee}
for f, names in ((helper, ('cast_monthly_band', 'build_classifier')), (aet, ('calc_landsat_indices', 'predict_daily_et'))):
    t = ast.parse(f.read_text()); exec(compile(ast.Module([n for n in t.body if isinstance(n, ast.FunctionDef) and n.name in names or isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '').isupper()], []), f.name, 'exec', dont_inherit=True), w)
NAMES, WEATHER = w['FEATURE_BANDS'], w['GLDAS_FEATURE_BANDS']
def trees():
    P = ee.Geometry.Point([78.05, 13.4]); x = lambda v: ee.Image.cat([ee.Image(v).double().rename('x'), ee.Image(1).double().rename('y').updateMask(0)])
    deep = '1) root 10 9999 9999 (1.0)\n  2) x <= 0.500000 5 0.1 1.0 *\n  3) x > 0.500000 5 0.1 5.0\n    6) y <= 0.500000 5 0.1 2.0 *\n    7) y > 0.500000 5 0.1 3.0 *\n'
    c = ee.Classifier.decisionTreeEnsemble([deep]); at = lambda v: x(v).classify(c).reduceRegion(ee.Reducer.first(), P, 30)
    return ee.Dictionary({'text': ee.FeatureCollection(ZONE).aggregate_array('tree'), 'missing beside the path': at(.4), 'missing on the path': at(.6)})
if not kept.exists():
    begin(); kept.write_text(json.dumps(trees().getInfo()))
t = json.loads(kept.read_text()); print({k: v for k, v in t.items() if k != 'text'})
def parse(text):
    """The nodes as in the rule. The children of node k are 2k and 2k + 1, and the line of a child has the question of its parent."""
    rows = {}
    for line in re.sub('#.*', '', text).strip().split('\n')[1:]:
        k, name, side, limit, _, _, value, *star = line.split(); rows[int(k[:-1])] = (name, side, limit, value, bool(star))
    out = []
    def put(k):
        at = len(out); out.append(None)
        if k != 1 and rows[k][4]: assert 2 * k not in rows; out[at] = (int(F(rows[k][3]) * 10**6),); return at
        a, b = rows[2 * k], rows[2 * k + 1]; assert (a[0], a[1], a[2], b[1]) == (b[0], '<=', b[2], '>'); limit = F(a[2]) * 10**9; assert limit.denominator == 1
        left = put(2 * k); right = put(2 * k + 1); out[at] = (NAMES.index(a[0]), int(limit), left, right); return at
    put(1); assert len(out) == len(rows) + 1; return out
sys.setrecursionlimit(5000); model = [parse(x) for x in t['text']]
used = [{n[0] for n in m if len(n) > 1} for m in model]; print(len(model), 'trees, nodes', [len(m) for m in model], '| features that a tree does not ask for', [[NAMES[i] for i in range(26) if i not in u] for u in used]); lim = sorted(n[1] / 1e9 for m in model for n in m if len(n) > 1 and n[0] == 7); leaf = [n[0] / 1e6 for m in model for n in m if len(n) == 1]; print('limits of Albedo from', lim[0], 'to', lim[-1], '| leaves from', min(leaf), 'to', max(leaf))
PTS = [[round(78.02 + .014 * i, 4), round(13.37 + .014 * j, 4)] for i in range(5) for j in range(5)]; CORNERS = [[77.5, 12.5], [78.5, 12.5], [77.5, 13.5], [78.5, 13.5]]
def ask():
    P = ee.Geometry.Point([78.05, 13.4]); scene = ee.ImageCollection('LANDSAT/LC08/C02/T1_L2').filterBounds(P).filterDate('2022-12-01', '2023-02-01').first(); proj = scene.select('SR_B5').projection(); hours = ee.ImageCollection('NASA/GLDAS/V021/NOAH/G025/T3H').filterDate(scene.date().advance(-12, 'hour'), scene.date().advance(12, 'hour')).select(WEATHER)
    et = w['predict_daily_et'](scene, P.buffer(3000), w['build_classifier'](ZONE)); mean = hours.mean(); clim = mean.resample('bilinear').reproject(crs=proj, scale=30)
    pixel = ee.Image.cat([scene.select(['SR_B1', 'SR_B2', 'SR_B3', 'SR_B4', 'SR_B5', 'SR_B6', 'SR_B7', 'ST_B10']), ee.Image.pixelLonLat().reproject(proj), et, w['calc_landsat_indices'](scene).addBands(clim).select(NAMES)])
    fc = lambda pts: ee.FeatureCollection([ee.Feature(ee.Geometry.Point(p)) for p in pts])
    first = lambda i, pts, s=30: fc(pts).toList(99).map(lambda q: i.reduceRegion(ee.Reducer.first(), ee.Feature(q).geometry(), s))
    return ee.Dictionary({'time': scene.date().millis(), 'times': hours.aggregate_array('system:time_start'), 'pixels': first(pixel, PTS), 'mean on its own grid': first(mean.reproject(mean.projection()), CORNERS)})
a = once('the forest of zone 8 at 25 points', ask)
if 'error' in a: print(a); raise SystemExit
def sixteen():
    hours = ee.ImageCollection('NASA/GLDAS/V021/NOAH/G025/T3H').filterDate(ee.Date(a['time']).advance(-12, 'hour'), ee.Date(a['time']).advance(12, 'hour')).select(WEATHER); m = hours.mean().reproject(hours.first().projection())
    return ee.List([[m.reduceRegion(ee.Reducer.first(), ee.Geometry.Point([x - .375 + .25 * i, y - .375 + .25 * j]), 30) for i in range(4) for j in range(4)] for x, y in CORNERS])
s = once('the 16 cells of each whole degree', sixteen); own = a['mean on its own grid']; far = lambda u, v: abs(u - v) / max(1e-9, abs(v))
print('a whole-degree cell against the mean of its 16 cells of GLDAS, largest relative distance', f"{max(far(sum(q[b] for q in s[c]) / 16, own[c][b]) for c in range(4) for b in WEATHER):.1e}", '| RootMoist_inst, mean and the 16 of the first:', round(own[0]['RootMoist_inst'], 1), [round(q['RootMoist_inst']) for q in s[0]])
images = [(a['time'], [[round(F(own[c][b]) * 10**9) for c in range(4)] for b in WEATHER])]; same = none = 0; worst = 0; off = []; seen = set()
for p in a['pixels']:
    if p['ET_daily'] is None: none += 1; assert p['SR_B5'] is None; continue
    scene = tuple(p[b] for b in ('SR_B1', 'SR_B2', 'SR_B3', 'SR_B4', 'SR_B5', 'SR_B6', 'SR_B7', 'ST_B10')); place = [round(v * 10**9) for v in (77.5, 78.5, 12.5, 13.5, p['longitude'], p['latitude'])]
    k, why, z = r.forest(scene, a['time'], images, place, [8], [(8, model)], short='leave', a=1, b=1); same += abs(k / 1e6 - p['ET_daily']) < 1e-5; seen.add(p['ET_daily'])
    if abs(k / 1e6 - p['ET_daily']) >= 1e-5: off.append((k / 1e6, p['ET_daily']))
    test, known = r.features(scene, r.weather_at(images, a['time'], place, 'leave')[1], place); worst = max(worst, max(abs(float(known[i]) - p[NAMES[i]]) / max(1e-9, abs(p[NAMES[i]])) for i in range(1, 26)))
print(len(a['pixels']), 'points, without Landsat and without ET', none, '| equal', same, 'different values', len(seen), 'from', min(seen), 'to', max(seen), '| not equal', off, '| largest relative distance of a feature', f'{worst:.1e}')
# the same points with a line between the four nearest cells of 0.25 degrees, from the 64 cells that are kept
cell = {(round(x - .375 + .25 * i, 3), round(y - .375 + .25 * j, 3)): s[c][4 * i + j] for c, (x, y) in enumerate(CORNERS) for i in range(4) for j in range(4)}; pairs = []; moist = []
for p in a['pixels']:
    if p['ET_daily'] is None: continue
    x1 = max(x for x, _ in cell if x <= p['longitude']); y1 = max(y for _, y in cell if y <= p['latitude']); four = [cell[x, y] for y in (y1, y1 + .25) for x in (x1, x1 + .25)]
    im = [(a['time'], [[round(F(q[b]) * 10**9) for q in four] for b in WEATHER])]; place = [round(v * 10**9) for v in (x1, x1 + .25, y1, y1 + .25, p['longitude'], p['latitude'])]
    pairs.append((round(p['ET_daily'] / 10, 2), r.forest(tuple(p[b] for b in ('SR_B1', 'SR_B2', 'SR_B3', 'SR_B4', 'SR_B5', 'SR_B6', 'SR_B7', 'ST_B10')), a['time'], im, place, [8], [(8, model)], short='leave', a=1, b=10**5)[0] / 100)); moist.append((round(p['RootMoist_inst']), round(float(r.weather_at(im, a['time'], place, 'leave')[1][1]))))
print('ET in mm per day, of the code and with the nearest cells of 0.25 degrees:', pairs); print('root zone moisture, the same:', moist)
