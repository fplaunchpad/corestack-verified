"""How far a side of the zones bends between straight in degrees and on the sphere, and whether zones share land, for four small zones. Only figures are kept, not the outlines. To read only."""
import math, ee
from grids_11a import once, KEPT, found
import json, os
from shapely.geometry import shape
from zones_11d import AEZ
if 'sides of zones' not in found:
    ee.Initialize(ee.ServiceAccountCredentials(None, os.environ['CORESTACK_KEY'])); g = {}
    for c in (3, 7, 8, 9): g[c] = ee.FeatureCollection(AEZ).filter(ee.Filter.eq('ae_regcode', c)).first().geometry().getInfo()
    out = {}
    def vec(p): a, b = map(math.radians, p[:2]); return math.cos(b) * math.cos(a), math.cos(b) * math.sin(a), math.sin(b)
    for c, q in g.items():
        bend = long = 0
        for r in q['coordinates']:
            for a, b in zip(r, r[1:]):
                m = [x + y for x, y in zip(vec(a), vec(b))]; lat = math.degrees(math.atan2(m[2], math.hypot(m[0], m[1]))); bend = max(bend, abs(lat - (a[1] + b[1]) / 2) * 111195); long = max(long, math.hypot(a[0] - b[0], a[1] - b[1]))
        out[str(c)] = {'longest side, degrees': round(long, 4), 'largest distance of the middle of a side, m': round(bend, 2), 'digits after the point': max(len(repr(x).split('.')[-1]) for r in q['coordinates'] for p in r for x in p)}
    s = {c: shape(q).buffer(0) for c, q in g.items()}
    for a in s:
        for b in s:
            if a < b: t = s[a].intersection(s[b]); out[f'{a} and {b}'] = {'touch': bool(s[a].intersects(s[b])), 'shared square degrees': t.area, 'length in common, degrees': round(s[a].boundary.intersection(s[b].boundary).length, 3)}
    found['sides of zones'] = out; KEPT.write_text(json.dumps(found, sort_keys=True) + '\n')
for k, v in found['sides of zones'].items(): print(k, v)
