"""Weights and counts of outlines with slanted edges beside the exact area and the centres. Needs shapely: run with $PY after places_env.sh, or it says so.
With the argument `ask` it asks Earth Engine (tools of .tools/venv); without it compares what found.json has."""
import json, math, pathlib, random, sys
random.seed(3); HERE = pathlib.Path(__file__).resolve().parent
def blob(size, k):
    cx, cy = 40 + random.random(), 40 + random.random(); a = sorted(random.random() * 2 * math.pi for _ in range(k))
    return [(round(cx + size * (.5 + .5 * random.random()) * math.cos(t), 4), round(cy + size * (.5 + .5 * random.random()) * math.sin(t), 4)) for t in a]
SHAPES = [(s, blob(s, 7)) for s in (1, 1.5, 2, 3, 5, 10, 20) for _ in range(30)]
if 'ask' in sys.argv:
    from region import *
    begin(); R = ee.Reducer; i, j = columns(); v = i.add(j).rename('v'); fc = [shape(p) for _, p in SHAPES]
    table('blobs sum', lambda: regions(ee.Image.cat([ee.Image.constant(1).rename('w'), v]), fc, R.sum()))
    table('blobs count', lambda: regions(v, fc, R.count())); table('blobs mean', lambda: regions(v, fc, R.mean())); print(total()); sys.exit()
from shapely.geometry import Polygon, box, Point
from shapely.prepared import prep
F = json.loads((HERE / 'found.json').read_text()); got = {k: [f['properties'] for f in F['blobs ' + k]['answer']['features']] for k in ('sum', 'count', 'mean')}
rows = {}
for n, (s, p) in enumerate(SHAPES):
    g = Polygon(p); g = g if g.is_valid else None
    if g is None: continue
    x0, y0, x1, y1 = (int(math.floor(t)) for t in g.bounds); W = VW = C = 0; CV = 0
    for a in range(x0, x1 + 1):
        for b in range(y0, y1 + 1):
            w = g.intersection(box(a, b, a + 1, b + 1)).area; W += w; VW += w * (a + b)
            if g.contains(Point(a + .5, b + .5)): C += 1; CV += a + b
    rows.setdefault(s, []).append((got['sum'][n]['w'] - W, W, got['count'][n]['count'] - C, C, got['mean'][n].get('mean'), VW / W, CV / C if C else None))
print('size  shapes  mean area | sum minus exact area: mean, largest | count minus centres: largest | count minus area, largest share | mean, pixel numbers: EE minus exact, largest; centres minus exact, largest | no centre')
for s, r in rows.items():
    print(s, len(r), round(sum(t[1] for t in r) / len(r), 2), '|', round(sum(t[0] for t in r) / len(r), 4), round(max(abs(t[0]) for t in r), 4), '|', max(abs(t[2]) for t in r), '|', round(max(abs(t[3] / t[1] - 1) for t in r), 3), '|', round(max(abs(t[4] - t[5]) for t in r if t[4] is not None), 4), round(max(abs(t[6] - t[5]) for t in r if t[6] is not None), 4), '|', sum(t[6] is None for t in r), sum(t[4] is None for t in r))
print('shapes', sum(map(len, rows.values())), 'with another count than the centres', sum(t[2] != 0 for r in rows.values() for t in r))
