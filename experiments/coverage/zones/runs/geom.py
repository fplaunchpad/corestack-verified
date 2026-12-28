import sys,json,math; import pathlib; HERE=pathlib.Path(__file__).resolve().parent; ROOT=HERE.parents[3]; sys.path.insert(0,str(HERE))
from pull import pull
import numpy as np,pandas as pd,geopandas as gpd,shapely,warnings
from shapely.geometry import *
from pyproj import Geod,CRS
import collections,time
warnings.filterwarnings('ignore')
W=str(ROOT)+'/native/build/'
AREA='EPSG:6933'
z=pull('computing/zoi_layers/zoi_local.py',['compute_zoi_radius_m','_stored_area_ha','_waterbody_area_ha','_first_valid','build_zoi_rings'],np=np,pd=pd,gpd=gpd,AREA_CRS=AREA)
C=pull('computing/mws/mws_centroid_local_compute.py',['_compute_mws_centroids'])['_compute_mws_centroids']
G=Geod(ellps='WGS84')
a=6378137.;f=1/298.257223563;e2=f*(2-f)
def k(lat):
    p=math.radians(lat);w=1-e2*math.sin(p)**2
    return math.pi/180*a/math.sqrt(w)*math.cos(p), math.pi/180*a*(1-e2)/w**1.5
b=gpd.read_file(W+'pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json')
m=gpd.read_file(W+'india/watersheds.json')
print('valid bodies',b.is_valid.sum(),len(b),'mws',m.is_valid.sum(),len(m)); print(collections.Counter(shapely.is_valid_reason(b.geometry[~b.is_valid]).str.split('[').str[0]) if (~b.is_valid).any() else '')
print('mws types',collections.Counter(m.geom_type),'bodies',collections.Counter(b.geom_type), 'bodies with holes',sum(any(len(p.interiors) for p in (g.geoms if g.geom_type=='MultiPolygon' else [g])) for g in b.geometry))
# watershed centroid: planar degrees against UTM and equal area
c=C(m); u=m.to_crs(32643).geometry.centroid.to_crs(4326); q=m.to_crs(AREA).geometry.centroid.to_crs(4326)
for n,o in (('utm',u),('equal area',q)):
    d=G.inv(c.centroid_lon,c.centroid_lat,o.x,o.y)[2]; print('mws centroid degrees vs',n,'max m',d.max(),'median',np.median(d))
print('mws centre outside its watershed',(~m.geometry.contains(c.geometry)).sum())
print(m.geometry.iloc[0].geom_type, c.centroid_lon.iloc[0],c.centroid_lat.iloc[0], m.iloc[0].get('uid'))
# rings
r=z['build_zoi_rings'](b)
cb=b.geometry.centroid; cu=b.to_crs(32643).geometry.centroid.to_crs(4326)
d=G.inv(cb.x,cb.y,cu.x,cu.y)[2]; print('body centre degrees vs utm max m',d.max())
print('body centre outside the body',(~b.geometry.contains(cb)).sum())
rz=r['zoi'].to_numpy()
# ring vertices: geodesic distance from centre
dev=[]
for g,x,y,rr in zip(r.geometry,cu.x,cu.y,rz):
    v=np.array(g.exterior.coords); dd=G.inv(np.full(len(v),x),np.full(len(v),y),v[:,0],v[:,1])[2]; dev.append((dd.min()-rr,dd.max()-rr))
dev=np.array(dev); print('ring corners off the radius, m',dev[:,0].min(),dev[:,1].max(),'corners',len(v))
ra=[abs(G.geometry_area_perimeter(g)[0])/1e4 for g in r.geometry]; print('area of ring / zoi_area',min(np.array(ra)/r['zoi_area']),max(np.array(ra)/r['zoi_area']))
# area of a body: published, equal area, local plane
A=b.area_ored.to_numpy(); E=b.to_crs(AREA).geometry.area.to_numpy()/1e4
P=np.array([g.area*k(y)[0]*k(y)[1]/1e4 for g,y in zip(b.geometry,cb.y)])
print('local plane / equal area',(P/E).min(),(P/E).max(),'stored/shape',np.percentile(A/E,[0,1,5,50,95,99,100]))
print('stored > shape by 10%',(A>1.1*E).sum())
# part of the body in its zone
s=b.to_crs(32643).geometry; cc=s.centroid; ins=np.array([g.intersection(p.buffer(x)).area/g.area for g,p,x in zip(s,cc,rz)])
print('bodies not wholly in their zone',(ins<.999).sum(),ins.min()); 
wat=np.array([g.intersection(p.buffer(x)).area/(math.pi*x*x) for g,p,x in zip(s,cc,rz)]); print('share of zone under the body itself: max',wat.max())
# local plane against geodesic
rng=np.random.default_rng(1)
for lat in (8,13.5,22,37):
    kx,ky=k(lat)
    for R in (500,1500,2000):
        t=rng.uniform(0,2*math.pi,20000); lo2,la2,_=G.fwd(np.full(20000,77.),np.full(20000,lat),np.degrees(t),np.full(20000,R))
        dd=np.hypot((lo2-77)*kx,(la2-lat)*ky)-R; print(lat,R,'%.4f %.4f'%(dd.min(),dd.max()),end=' | ')
    print()
sys.exit()
