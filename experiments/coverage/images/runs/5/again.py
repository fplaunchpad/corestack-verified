"""Sentinel-2 against Landsat in HLS at 12 other places, pairs of clear pixels at most 1 day apart. One request for each place."""
import ee, os, statistics as st
ee.Initialize(ee.ServiceAccountCredentials(None, os.path.expanduser(os.environ.get('CORESTACK_KEY', '~/.config/corestack/core-stack-key.json'))))
G = [(78.05, 13.42), (75.32, 19.75), (76.91, 23.12), (80.63, 16.51), (77.42, 29.02), (72.61, 23.05), (85.31, 23.41), (79.12, 10.83), (74.51, 15.42), (82.05, 21.33), (73.05, 26.35), (88.05, 23.25)]
def rows(name, bands, g):
    c = ee.ImageCollection(name).filterDate('2021-07-01', '2022-07-01').filterBounds(g)
    def one(i):
        v = i.select(bands + ['Fmask']).reduceRegion(ee.Reducer.first(), g, 30)
        return ee.Feature(None, {'t': i.date().millis(), 'v': ee.List(bands + ['Fmask']).map(lambda b: v.get(b, -9))})
    return ee.FeatureCollection(c.map(one)).toList(400).map(lambda f: [ee.Feature(f).get('t'), ee.Feature(f).get('v')])
nd = lambda a, b: (a - b) / (a + b); D8, DA, by = [], [], []
for p in G:
    g = ee.Geometry.Point(p); l, s = ee.List([rows('NASA/HLS/HLSL30/v002', ['B4', 'B5'], g), rows('NASA/HLS/HLSS30/v002', ['B4', 'B8', 'B8A'], g)]).getInfo()
    ok = lambda r: None not in r[1] and min(r[1][:-1]) > 0 and not r[1][-1] & 0b1110 and r[1][-1] >= 0
    l, s = [r for r in l if ok(r)], [r for r in s if ok(r)]; a, b = [], []
    for t, (red, nir, _) in l:
        near = [r for r in s if abs(r[0] - t) <= 86400000 * 1.1]
        if near:
            r = min(near, key=lambda r: abs(r[0] - t))[1]; a.append(nd(r[1], r[0]) - nd(nir, red)); b.append(nd(r[2], r[0]) - nd(nir, red))
    D8 += a; DA += b
    if a: by.append(abs(st.median(b)) < abs(st.median(a))); print(p, len(a), 'B8 %+.3f' % st.median(a), 'B8A %+.3f' % st.median(b))
print(len(D8), 'pairs; median B8 %+.4f, B8A %+.4f; mean distance B8 %.4f, B8A %.4f; B8A nearer at %d of %d places' % (st.median(D8), st.median(DA), st.mean(map(abs, D8)), st.mean(map(abs, DA)), sum(by), len(by)))
