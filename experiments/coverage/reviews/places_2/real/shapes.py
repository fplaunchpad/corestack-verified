"""Points 1, 10, 13, 14 and the figures of section 3: the villages of Chintamani in the place of the tehsil."""
import os
import warnings; warnings.filterwarnings('ignore')
import json, sys, pathlib, time, collections, numpy as np
O=pathlib.Path(__file__).resolve().parents[1]; sys.path.insert(0,str(O/'base/native/places')); sys.path.insert(0,str(O/'real'))
from ask import packed, numbers, ask, DEG
from decimal import Decimal
import shapely, pyproj; from shapely.geometry import shape; from shapely.ops import transform
R=os.environ['REPO']+'/native/build/'
def u(v): return int(Decimal(repr(v))*DEG)
def outline(g):
    parts=[g['coordinates']] if g['type']=='Polygon' else g['coordinates']
    return [[[(u(c[0]),u(c[1])) for c in (r[:-1] if r[0]==r[-1] else r)] for r in p] for p in parts]
W=json.load(open(R+'pipelines/B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'))['features']
V=json.load(open(R+'pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']
ws=[shape(f['geometry']).buffer(0) for f in W]; vs=[shape(f['geometry']) for f in V]; vv=shapely.union_all([g.buffer(0) for g in vs])
s=np.array([g.intersection(vv).area/g.area for g in ws]); print('shares, shapely: >0', (s>0).sum(), '>=0.1%', (s>=.001).sum(), '>=1%', (s>=.01).sum(), '>=10%', (s>=.1).sum(), '>=50%', (s>=.5).sum(), '>50%', (s>.5).sum(), 'at most half', (s<=.5).sum(), 'touch', sum(g.intersects(vv) for g in ws)); print(np.sort(s)[:10])
print('area of the 114, km2', sum(float(f['properties']['area_in_ha']) for f in W)/100)
geo=pyproj.Geod(ellps='WGS84'); print('villages: union', abs(geo.geometry_area_perimeter(vv)[0])/1e6, 'sum of 443', sum(abs(geo.geometry_area_perimeter(shapely.geometry.polygon.orient(p))[0]) for g in vs for p in g.geoms)/1e6)
c=collections.Counter(f['geometry'] and json.dumps(f['geometry']) for f in V); top=c.most_common(3); print('equal outlines', [n for _,n in top], 'different', len(c))
for k,n in top[:2]: print(n, collections.Counter((f['properties']['vill_name'],f['properties']['vill_ID'],f['properties']['TOT_P']) for f in V if json.dumps(f['geometry'])==k).most_common(8))
ids=collections.Counter(f['properties']['vill_ID'] for f in V); print('vill_ID', ids.most_common(6)); print('names', collections.Counter(f['properties']['vill_name'] for f in V).most_common(6))
# section 7
t0=time.time(); P=[]
for f in V:
    r=ask(str(O/'places'),packed(numbers(7,one=[(None,[],outline(f['geometry']))])),O/'tmp').split('\n'); x,y=map(int,r[1].split()); P.append((x/1e15,y/1e15))
print('section 7 for 443', round(time.time()-t0,1),'s; different points', len(set(P)))
def metres(p,g):
    aeqd=pyproj.Transformer.from_crs(4326,f'+proj=aeqd +lat_0={p[1]} +lon_0={p[0]} +datum=WGS84 +units=m',always_xy=True).transform
    return shapely.Point(0,0).distance(transform(aeqd,g).boundary)
d=np.array([metres(p,g) for p,g in zip(P,vs)]); inside=[g.buffer(0).contains(shapely.Point(p)) for p,g in zip(P,vs)]; o=np.argsort(d)
print('inside', sum(inside)); print('nearest to the border, m', [(round(d[i],1), V[i]['properties']['vill_name'], V[i]['properties']['vill_ID']) for i in o[:8]]); print('median', np.median(d))
in_=[]; rp=[(g.representative_point().x,g.representative_point().y) for g in vs]; print('against representative_point, largest difference', sorted(max(abs(a[0]-b[0]),abs(a[1]-b[1])) for a,b in zip(P,rp))[-4:])
for i in o[:3]: g=vs[i]; m=transform(pyproj.Transformer.from_crs(4326,32643,always_xy=True).transform,g); print(V[i]['properties']['vill_name'],'area km2',m.area/1e6,'parts',len(g.geoms), 'inscribed radius', max(shapely.maximum_inscribed_circle(q).length for q in m.geoms))
# how far the point is from the pole of the village
json.dump(P,open(O/'real/points.json','w'))
# point 3: distance from the point to the farthest corner
far=np.array([max(geo.inv(p[0],p[1],x,y)[2] for q in g.geoms for x,y in q.exterior.coords) for p,g in zip(P,vs)]); print('farthest corner m: median', np.median(far), 'max', far.max())
# point 10
n=len(vs); tree=shapely.STRtree([g.buffer(0) for g in vs]); pairs=0; ov=0
for i in range(n):
    for j in tree.query(vs[i].buffer(0)):
        if j>i:
            a=vs[i].buffer(0).intersection(vs[j].buffer(0)).area
            if a>1e-12: pairs+=1; ov+= json.dumps(V[i]['geometry'])!=json.dumps(V[j]['geometry'])
print('pairs of villages that share land', pairs, 'of them with other outlines', ov)
