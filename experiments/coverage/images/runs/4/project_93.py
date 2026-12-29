"""Entry 93: the project's get_cropping_frequency on made-up series and made-up centres, against rule.py. The step before it, which makes the series, is replaced. Values are quarters, so that distances are exact and ties occur."""
from made import *
import random, rule as r
begin(); rng = random.Random(93); N = None; n = 150; D = 23; names = [f'{k}_gapfilled_NDVI_lsc' for k in range(D)]
def run(name, centres, rows):
    fc = ee.FeatureCollection([ee.Feature(None, {'class': c, **{b: v / 4 for b, v in zip(names, w) if v is not N}}) for c, w in centres]); m = code('computing/lulc/utils/cropping_frequency.py', {'made': fc}); m.PAN_INDIA_L3_LULC_CLUSTERS = 'made'
    img = ee.Image.cat([row([None if s[k] is N else s[k] / 4 for s in rows], b) for k, b in enumerate(names)]); m.Get_Padded_NDVI_TS_Image = lambda *a: (img, img.bandNames())
    got = ask_row(name, lambda: m.get_cropping_frequency(region(), '2022-07-01', '2023-06-30'), n, ['predicted_label'])
    if isinstance(got, str): return print(name, got)
    want = [r.nearest(s, [c for c in centres if c[0] != 12]) for s in rows]; g = got[0]; tied = sum(1 for w in want if w[3] is not N and w[3] == w[5]); bad = [(k, a, w) for k, (a, w) in enumerate(zip(g, want)) if a != w[0]]
    print(name, n, 'cells, different', len(bad), bad[:4], 'tied', tied, 'missing', sum(w[0] is N for w in want))
base = [rng.randint(0, 4) for _ in range(D)]
def near(k): w = list(base); [w.__setitem__(rng.randrange(D), rng.randint(0, 4)) for _ in range(k)]; return w
seven = [(c, near(3)) for c in (9, 8, 12, 10, 8, 11, 9, 10)]; rows = [near(3) for _ in range(n)]
for k in range(5): rows[k][k * 5] = N
rows[7] = list(seven[2][1]); rows[8] = list(seven[3][1])
if 'one' in sys.argv: run('93, seven centres and one of class 12', seven, rows)
gap = [(c, list(w)) for c, w in seven]; gap[0][1][4] = N
if 'two' in sys.argv: run('93, a centre without one of its numbers', gap, rows)
print(total())
