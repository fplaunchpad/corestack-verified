import os
import json, collections
R=os.environ['REPO']+'/native/build/'
w=json.load(open(R+'india/watersheds.json')); 
print(type(w), len(w.get('features', w)) if isinstance(w,dict) else len(w), str(w)[:300])
b=json.load(open(R+'pipelines/B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'))['features']; print(len(b), b[0]['geometry']['type'], {k:v for k,v in list(b[0]['properties'].items())[:8]})
v=json.load(open(R+'pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json')); print(len(v['features']), v.get('crs')); 
for f in v['features'][:2]: print(f['properties'], f['geometry']['type'])
c=collections.Counter(json.dumps(f['geometry']) for f in v['features']); print([n for _,n in c.most_common(8)], len(c))
n=json.load(open(R+'pipelines/C/nrega_assets.chik_ballapur_chintamani.json'))['features']; print(len(n)); 
for f in n[:3]: print(f)
print(collections.Counter(type(f['properties']['lat']).__name__ for f in n), collections.Counter((f['geometry'] or {}).get('type') for f in n))
d=json.load(open(R+'pipelines/D/district.geojson')); print(str(d)[:400])
