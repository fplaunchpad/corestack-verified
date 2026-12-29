"""The figures behind the labels at single real pixels, on a grid of 1.6 degrees over India, for the year from July 2022; and the products behind the vote on trees. It counts pixels, one at each point of the grid, and is no estimate of an area.
`ask` (and `grid` for the points themselves) asks Earth Engine. Without it the counts are printed from found.json."""
from made import *
from earth import found
G = [(round(70.3 + 1.6 * i, 1), round(8.7 + 1.6 * j, 1)) for i in range(16) for j in range(16)]; R = ee.Reducer
if 'ask' in sys.argv: begin()
if 'grid' in sys.argv:
    V4 = 'projects/corestack-datasets/assets/datasets/lulc_v4/pan_india/lulc_v4_'
    ask('may the centres be read', lambda: ee.FeatureCollection('projects/ee-indiasat/assets/L3_LULC_Clusters/Final_Level3_PanIndia_Clusters').aggregate_array('class'))
    ask('IndiaSat of 2025-26 is there', lambda: ee.Image(V4 + '2025_2026').bandNames()); ask('IndiaSat of 2022-23 is there', lambda: ee.Image(V4 + '2022_2023').bandNames())
    ask('IndiaSat at the grid', lambda: ee.Image(V4 + '2022_2023').select(0).unmask(-1).rename('first').reduceRegions(ee.FeatureCollection([ee.Feature(ee.Geometry.Point(p), {'k': k}) for k, p in enumerate(G)]), R.first(), 10).reduceColumns(R.toList(2), ['k', 'first']).get('list'))
A = found()['IndiaSat at the grid']['answer']; LAND = [(k, v) for k, v in A if v > 0]
def figures(f):
    """for one point: the largest indices of the year, slope, classes of the year, water of each month, and the products of the vote"""
    p = f.geometry(); near = lambda name: ee.ImageCollection(name).filterBounds(p); at = lambda i, s: ee.Dictionary(i.reduceRegion(R.first(), p, s))
    qa = lambda i: i.updateMask(i.select('QA60').bitwiseAnd(3072).eq(0)); s2 = near(S2).filterDate('2022-07-01', '2023-06-30').filter(ee.Filter.lt('CLOUDY_PIXEL_PERCENTAGE', 10)).map(qa)
    nd = s2.map(lambda i: i.normalizedDifference(['B8', 'B4']).rename('ndvi').addBands(i.normalizedDifference(['B3', 'B8']).rename('ndwi'))); start = ee.Date('2022-07-01')
    label = near(DW).select('label'); year = lambda y: label.filterDate(f'{y}-07-01', f'{y + 1}-07-01'); now = label.filterDate('2022-07-01', '2023-06-30')
    votes = lambda c: at(ee.Image.cat([c.map(lambda i, k=k: i.eq(k)).sum().rename(f'c{k}') for k in range(9)]), 10)
    month = lambda c, k: c.filterDate(start.advance(k, 'month'), start.advance(k, 'month').advance(1, 'month').advance(-1, 'day'))
    vv = near(S1).filter(ee.Filter.listContains('transmitterReceiverPolarisation', 'VV')).select('VV');
    share = lambda c, f, k: ee.Algorithms.If(month(c, k).size().gt(0), at(month(c, k).map(f).mean().unmask(-1).rename('m'), 10).get('m'), -2)
    glc = ee.ImageCollection('projects/sat-io/open-datasets/GLC-FCS30D/annual').mosaic(); g = at(glc.select([f'b{y - 1999}' for y in range(2012, 2023)]), 30)
    return ee.Feature(None, {'k': f.get('k'), 'index': at(nd.max().addBands(nd.select('ndvi').count().rename('n')).addBands(nd.select(['ndvi', 'ndwi']).reduce(R.percentile([90]))), 10), 'slope': at(ee.Terrain.slope(ee.Image('CGIAR/SRTM90_V4')), 90).get('slope'), 'classes': votes(now),
        'radar': [share(vv, lambda i: i.lt(-16), k) for k in range(4)], 'wet': [share(label, lambda i: i.eq(0), k) for k in range(4, 12)], 'glc': g, **{f'dw{y}': votes(year(y)) for y in (2015, 2016)}, **{f'n{y}': year(y).size() for y in (2015, 2016)}})
if 'ask' in sys.argv:
    for c in range(0, len(LAND), 15):
        if f'figures from {c}' in found() and 'ERROR' not in str(found()[f'figures from {c}']['answer'])[:9]: continue
        ask(f'figures from {c}', lambda: ee.FeatureCollection([ee.Feature(ee.Geometry.Point(G[k]), {'k': k}) for k, _ in LAND[c:c + 15]]).map(figures).toList(15).map(lambda f: ee.Feature(f).toDictionary()))
        if '1' in sys.argv: break
print(len(LAND), total())
import rule as r
P = [f for c in range(0, len(LAND), 15) for f in found().get(f'figures from {c}', {'answer': []})['answer']]
def million(v): return None if v is None else round(v * 10 ** 6)
top = lambda c: None if not votes(c) else min(k for k in range(9) if c[f'c{k}'] == max(c.values()))
votes = lambda c: sum(v or 0 for v in c.values()) if c else 0
print('pixels', len(P)); I = [(f, f['index'], top(f['classes']), votes(f['classes'])) for f in P]
print('no largest index', sum(i.get('ndvi') is None for _, i, _, _ in I), 'no class of the year', sum(t is None for _, _, t, _ in I), 'no slope', sum('slope' not in f for f in P))
for name, key, lim in (('greenness', 'ndvi', .15), ('greenness', 'ndvi', .3), ('greenness', 'ndvi', .5), ('water index', 'ndwi', .15), ('water index', 'ndwi', .25)):
    v = [i[key] for _, i, _, _ in I if i.get(key) is not None]; q = [i[key + '_p90'] for _, i, _, _ in I if i.get(key) is not None]
    print(f'{name}, limit {lim}: above {sum(x > lim for x in v)}, within 0.05 {sum(abs(x - lim) <= .05 for x in v)}; another side with the 90th percentile in place of the largest {sum((x > lim) != (y > lim) for x, y in zip(v, q))}')
sl = [f['slope'] for f in P if 'slope' in f]; print('slope: at least 30', sum(s >= 30 for s in sl), 'from 20 to 30', sum(20 <= s < 30 for s in sl), 'within 2 of 30', sum(abs(s - 30) <= 2 for s in sl))
part = sorted(max(f['classes'].values()) / n for f, _, t, n in I if t is not None); print('share of the most frequent class: below a half', sum(x < .5 for x in part), 'median', round(part[len(part) // 2], 2)); 
second = [sorted(f['classes'].values())[-2:] for f, _, t, _ in I if t is not None]; print('lead of at most 10% of the votes', sum(b - a <= .1 * votes(f['classes']) for (a, b), f in zip(second, P)), 'ties', sum(a == b for a, b in second))
built = [(f['k'], r.label(0, *r.built(t, million(i.get('ndwi')), million(i.get('ndvi'))))) for f, i, t, _ in I if t == 6]; print('built-up in Dynamic World', len(built), 'after the limits', sum(b[1][0] == 1 for b in built), [(k, G[k], b[1:]) for k, b in built if b[0] == 0])
month = lambda x: None if x == -1 else 0 if x == -2 else int(x > .5)
W = []
for f, i, t, n in I:
    k, w = [month(x) for x in f['radar']], [month(x) for x in f['wet']]; raw, d = million(i.get('ndwi')), None; W.append((f['k'], r.water(k, w, raw), r.water(k, w, None)[0], r.water(k, w, raw, 'sure')[0], k, w, raw))
print('water before the limit', sum(bool(w[2]) for w in W), 'after', sum(bool(w[1][0]) for w in W)); print('water in kharif by radar, no water by Dynamic World', [(w[0], w[1][0], w[6]) for w in W if w[2] == 2])
print('later water without water in kharif', [(w[0], w[1][0], w[4], w[5]) for w in W if w[2] in (3, 4) and not (sum(x or 0 for x in w[4]) >= 3)])
print('months without a class in Dynamic World, of', 8 * len(W), ':', sum(x is None for w in W for x in w[5]), '; without an image there', sum(x == -2 for f in P for x in f['wet'])); print('months of radar without an image', sum(x == -2 for f in P for x in f['radar']), 'without a value', sum(x == -1 for f in P for x in f['radar']))
print('  the points and months', [(G[f['k']], k + 7, f['radar']) for f in P for k, x in enumerate(f['radar']) if x == -2])
print('season open if months are missing', sum(w[3] is None and w[1][0] is not None for w in W))
tree = lambda g, y: g.get(f'b{y - 1999}'); wood = [f for f in P if tree(f['glc'], 2014) is not None and 51 <= tree(f['glc'], 2014) <= 92 and all(51 <= (tree(f['glc'], y) or 0) <= 92 for y in range(2014, 2018))]
print('trees in GLC in each year from 2014 to 2017:', len(wood))
for y in (2014, 2015, 2016): print(' vote of', y, 'trees', sum(r.trees(y, tree(f['glc'], y), tree(f['glc'], y + 1), top(f[f'dw{y}']) if y > 2014 else None, None)[0] for f in wood), '' if y == 2014 else f"no class in Dynamic World {sum(top(f[f'dw{y}']) is None for f in wood)}, another class {sum(top(f[f'dw{y}']) not in (None, 1) for f in wood)}")
if 'radar' in sys.argv: ask('months with radar, July to October', lambda: ee.FeatureCollection([ee.Feature(ee.Geometry.Point(G[k]), {'k': k}) for k, _ in LAND]).map(lambda f: f.setGeometry(None).set('m', ee.ImageCollection(S1).filterBounds(f.geometry()).filterDate('2017-07-01', '2025-11-01').filter(ee.Filter.calendarRange(7, 10, 'month')).filter(ee.Filter.listContains('transmitterReceiverPolarisation', 'VV')).aggregate_array('system:time_start').map(lambda t: ee.Date(t).format('YYYYMM')).distinct())).toList(200).map(lambda f: ee.Feature(f).toDictionary()))
Q = found().get('months with radar, July to October', {'answer': []})['answer']
if Q and not isinstance(Q, str): print('points without radar in a month of kharif:', {y: [sum(f'{y}{m:02}' not in f['m'] for f in Q) for m in (7, 8, 9, 10)] for y in range(2017, 2026)}); print('  in two or more months of one year', {y: sum(sum(f'{y}{m:02}' not in f['m'] for m in (7, 8, 9, 10)) > 1 for f in Q) for y in range(2017, 2026)})
if 'stop' in sys.argv:
    w = code('computing/lulc/utils/water_body.py', {}); p = ee.Geometry.Point([75.1, 19.9])
    for y in (2021, 2022): ask(f'the water of the project around 75.1 E, 19.9 N, {y}', lambda: w.get_water_prediction(ee.FeatureCollection([ee.Feature(p.buffer(10000))]), f'{y}-07-01', f'{y + 1}-06-30').reduceRegion(R.first(), p, 10))
if 'series' in sys.argv:
    m = code('computing/lulc/utils/cropping_frequency.py', {}); X = [k for k, v in LAND if v in (8, 9, 10, 11)][::4][:12]; print(X)
    for k in X:
        if f'distances at {k}' in found() and 'ERROR' not in str(found()[f'distances at {k}']['answer'])[:9]: continue
        F = ee.FeatureCollection([ee.Feature(ee.Geometry.Point(G[k]).buffer(100))]); c = ee.FeatureCollection('projects/ee-indiasat/assets/L3_LULC_Clusters/Final_Level3_PanIndia_Clusters').filter(ee.Filter.neq('class', 12)); s, b = m.Get_Padded_NDVI_TS_Image('2022-07-01', '2023-06-30', F)
        ask(f'distances at {k}', lambda: ee.ImageCollection(m.Get_Euclidean_Distance(c, s, b, F)).select(['distance', 'class']).toArray().reduceRegion(R.first(), ee.Geometry.Point(G[k]), 10))
        if '1' in sys.argv: break
D = [(k[13:], v['answer']['array']) for k, v in found().items() if k.startswith('distances at') and isinstance(v['answer'], dict) and v['answer'].get('array')]
for k, a in D:
    d, c = min(a); e, b = min(x for x in a if x[1] != c); print(f'  point {k}: class {c} at {d:.3f}, next class {b} at {e:.3f}, share {d / e:.2f}')
print('requests', total())
