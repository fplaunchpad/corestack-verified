"""Which way the line of Chastain et al. brings Landsat 8 closer to Landsat 7, on surface reflectance: medians of one year at places with trees. Counts places."""
from made import *
import random, statistics as st
import rule as r
begin(); rng = random.Random(8); NAMES = ['BLUE', 'GREEN', 'RED', 'NIR', 'SWIR1', 'SWIR2']
spots = [(round(rng.uniform(73, 97), 3), round(rng.uniform(8.5, 32), 3)) for _ in range(900)]
fc = lambda s: ee.FeatureCollection([ee.Feature(ee.Geometry.Point(p), {'k': k}) for k, p in s])
H = 'UMD/hansen/global_forest_change_2024_v1_12'
got = ask('tree cover at 900 places', lambda: ee.Image(H).select(['treecover2000', 'lossyear', 'datamask']).unmask(0).reduceRegions(fc(enumerate(spots)), ee.Reducer.first(), 30).toList(900).map(lambda f: ee.Feature(f).toDictionary()))
wood = [g['k'] for g in got if g.get('datamask') == 1 and g['treecover2000'] >= 60 and g['lossyear'] == 0][:60]; print('places with trees', len(wood))
sl, off = [x / 1e5 for x in r.SLOPE['OLI']], [x / 1e5 for x in r.OFFSET['OLI']]
def prep(c, bands, how, a, b, p):
    def f(i):
        q = i.select('QA_PIXEL'); v = i.updateMask(q.bitwiseAnd(24).eq(0)).select(bands).rename(['RED', 'NIR']).multiply(.0000275).add(-.2); s, o = [sl[2], sl[3]], [off[2], off[3]]
        v = v if how is None else v.multiply(s).add(o) if how == 'forth' else v.subtract(o).divide(s)
        n = v.normalizedDifference(['NIR', 'RED']); return n.rename('n').addBands(n.pow(2).tanh().rename('k')).addBands(v)
    x = ee.ImageCollection(c).filterDate(a, b).filterBounds(p).map(f); return x.median().addBands(x.select('n').count().rename('c'))
def look(ks, a, b):
    p = fc([(k, spots[k]) for k in ks]); g = p.geometry()
    i = ee.Image.cat([prep('LANDSAT/LE07/C02/T1_L2', ['SR_B3', 'SR_B4'], None, a, b, g).regexpRename('^', 'l7_')] + [prep('LANDSAT/LC08/C02/T1_L2', ['SR_B4', 'SR_B5'], w, a, b, g).regexpRename('^', t) for w, t in ((None, 'raw_'), ('forth', 'forth_'), ('back', 'back_'))])
    return i.reduceRegions(p, ee.Reducer.first(), 30).toList(100).map(lambda f: ee.Feature(f).toDictionary())
out = []
for j in range(0, len(wood), 15): g = ask(f'medians 2014-15, part {j // 15}', lambda: look(wood[j:j + 15], '2014-07-01', '2015-07-01')); out += g if isinstance(g, list) else []
out = [g for g in out if g.get('l7_c', 0) >= 5 and g.get('raw_c', 0) >= 5]; print('with at least 5 clear images of each', len(out))
for b in ('RED', 'NIR', 'n', 'k'):
    print(f'{b:4} Landsat 7 {st.median(g["l7_" + b] for g in out):.4f}; Landsat 8 minus Landsat 7, median: ' + ', '.join(f'{w} {st.median(g[w + "_" + b] - g["l7_" + b] for g in out):+.4f}' for w in ('raw', 'forth', 'back')) + '; closest at ' + ', '.join(f'{w} {sum(min(("raw", "forth", "back"), key=lambda z: abs(g[z + "_" + b] - g["l7_" + b])) == w for g in out)}' for w in ('raw', 'forth', 'back')))
print('requests', total())
