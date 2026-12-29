"""Bodies of 900 m2 or more without a centre of a 30 m pixel, for 21 places of the grid; and the margin of the smaller ones."""
import os
import json, random, numpy as np, shapely, collections
from shapely.geometry import shape
D = os.environ['REPO']+'/native/build/pipelines/'; wb = json.load(open(D + 'A/swb.surface_waterbodies_chik_ballapur_chintamani.json'))['features']
S = [shape(f['geometry']) for f in wb]; A = [float(f['properties']['area_ored']) * 1e4 for f in wb]; big = [i for i in range(len(S)) if A[i] >= 900]
def none(l, x0, y0, d):
    n = []
    for i in l:
        w, s, e, t = S[i].bounds; x = np.arange(np.floor((w - x0) / d), np.ceil((e - x0) / d) + 1) * d + x0 + d / 2; y = np.arange(np.floor((s - y0) / d), np.ceil((t - y0) / d) + 1) * d + y0 + d / 2; X, Y = np.meshgrid(x, y)
        if not shapely.contains_xy(S[i], X.ravel(), Y.ravel()).any(): n.append(i)
    return n
r = random.Random(3)
for name, d in (('30 m at the equator', 30 / 111319.49079327357), ('1/3600 degree', 1 / 3600)):
    t10 = d / 3; l = [none(big, a * t10, b * t10, d) for a in range(3) for b in range(3)]; m = [none(big, r.random() * d, r.random() * d, d) for _ in range(12)]
    print(name, 'in line with 10 m', sorted(map(len, l)), 'at random', sorted(map(len, m)), 'largest m2', round(max(A[i] for k in l + m for i in k)), 'ever', len({i for k in l + m for i in k}), 'of', len(big))
print('orders of the bodies that ever miss: missing in the published layer', 'orders', collections.Counter(wb[i]['properties']['max_stream_order'] for i in {i for k in l + m for i in k}))
small = [i for i in range(len(S)) if A[i] < 900]; print('below 900', len(small), 'and without a centre, before the margin', [len(none(small, r.random() * d, r.random() * d, d)) for _ in range(4)])
