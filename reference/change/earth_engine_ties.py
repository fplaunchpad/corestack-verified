"""What Earth Engine's mode does with ties and with a missing year, on constant images.
Usage: CORESTACK_KEY=path earth_engine_ties.py. One small request."""
import ee, itertools, json, os
key = os.path.expanduser(os.environ['CORESTACK_KEY'])
ee.Initialize(ee.ServiceAccountCredentials(None, key), project=json.load(open(key))['project_id'])
cases = list(itertools.product([0, 1, 3, 4, 5], repeat=3)) + [(9, 6, 7), (7, 9, 6), (12, 3, 8)]
years = [ee.Image.constant([c[i] for c in cases]).rename([f'c{k}' for k in range(len(cases))]).toInt16() for i in range(3)]
at = lambda image: image.reduceRegion(ee.Reducer.first(), ee.Geometry.Point([78.1, 13.4]), 10).getInfo()
got = at(ee.ImageCollection(years).mode())
def smallest(c):
    most = max(map(c.count, c)); return min(x for x in c if c.count(x) == most)
def local(c):
    twice = [x for x in c if x > 0 and c.count(x) > 1]
    return twice[0] if twice else min([x for x in c if x > 0], default=0)
pairs = [(c, got[f'c{k}']) for k, c in enumerate(cases)]
full = [(c, g) for c, g in pairs if 0 not in c]
print(f'{len(full)} cases without 0: {sum(g != local(c) for c, g in full)} differ from the local rule')
print(f'{len(pairs) - len(full)} cases with 0: {sum(g != local(c) for c, g in pairs if 0 in c)} differ from the local rule')
print(f'all {len(pairs)}: {sum(g != smallest(c) for c, g in pairs)} differ from "most frequent, then smallest, with 0 as a class"')
one = lambda v: ee.Image.constant(v).toInt16()
print('5, 3 and a masked year give', at(ee.ImageCollection([one(5), one(3), one(3).updateMask(0)]).mode())['constant'])
