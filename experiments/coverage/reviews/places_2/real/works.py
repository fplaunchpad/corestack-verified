"""Point 12: the works of Chintamani against its 114 watersheds. With the proved program (sections 5 and 8 apart) and with shapely/pyproj."""
import os
import json, sys, pathlib, numpy as np
O=pathlib.Path(__file__).resolve().parents[1]; sys.path.insert(0,str(O/'base/native/places'))
from ask import packed, numbers, ask, DEG
from decimal import Decimal
R=os.environ['REPO']+'/native/build/'
import shapely, geopandas as gpd, pyproj
from shapely.geometry import shape
def u(v): return int(Decimal(repr(v))*DEG)
def outline(g):
    parts=[g['coordinates']] if g['type']=='Polygon' else g['coordinates']
    return [[[(u(c[0]),u(c[1])) for c in (r[:-1] if r[0]==r[-1] else r)] for r in p] for p in parts]
W=json.load(open(R+'pipelines/B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'))['features']
V=json.load(open(R+'pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']
N=json.load(open(R+'pipelines/C/nrega_assets.chik_ballapur_chintamani.json'))['features']
pts=[(f['properties']['lon'],f['properties']['lat']) for f in N]
def works(area):
    r=ask(str(O/'places'),packed(numbers(5,one=[(None,[],outline(f['geometry'])) for f in area],two=[(None,[],(u(x),u(y))) for x,y in pts])),O/'tmp').split('\n'); return r[1],np.array([l=='1' for l in r[2:-1]])
s,inw=works(W); print('works', len(pts), 'program, watersheds: in out missing', s)
s,inv=works(V); print('program, villages:', s, 'in either', (inw|inv).sum())
P=shapely.points(np.array(pts)); w=shapely.union_all([shape(f['geometry']).buffer(0) for f in W]); v=shapely.union_all([shape(f['geometry']).buffer(0) for f in V])
print('shapely: outside watersheds', (~shapely.contains_xy(w,*np.array(pts).T)).sum(), 'outside villages', (~shapely.contains_xy(v,*np.array(pts).T)).sum())
t=pyproj.Transformer.from_crs(4326,32643,always_xy=True).transform; from shapely.ops import transform
wm=transform(t,w); pm=shapely.points(*t(*np.array(pts).T)); d=shapely.distance(pm,wm); out=d[~inw]
print('km from the border of the watersheds, those outside: quartiles', np.percentile(out/1000,[1,25,50,75,99,100]).round(2), 'within 1 km', (out<1000).sum(), 'share above 16 km', (out>16000).mean())
print('distinct positions', len(set(pts)), 'most frequent', __import__('collections').Counter(pts).most_common(6)); print('range', np.array(pts).min(0), np.array(pts).max(0))
D=json.load(open(R+'pipelines/D/district.geojson'))['features']; dg=shapely.union_all([shape(f['geometry']).buffer(0) for f in D]); ind=shapely.contains_xy(dg,*np.array(pts).T); print('in the district outline', ind.sum(), 'outside', (~ind).sum()); dm=transform(t,dg); e=shapely.distance(pm,dm); print('outside the district by km', np.sort(e[~ind])[-10:]/1000, (e>5000).sum())
print('area km2 district', dm.area/1e6, 'watersheds', wm.area/1e6, 'villages', transform(t,v).area/1e6)
# spread of the works over the district: cells of 0.1 degree
c=__import__('collections').Counter((int(x*10),int(y*10)) for x,y in pts); print('0.1 degree cells with works', len(c), c.most_common(20))
