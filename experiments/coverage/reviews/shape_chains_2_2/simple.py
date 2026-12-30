"""What a line within 1 m does to the published water bodies of Chintamani, by shapely (Douglas-Peucker) and not by Earth Engine; pixels of 30 m at 21 places."""
import json,random,signal,math
from shapely.geometry import shape,Point
from shapely.affinity import affine_transform
from shapely.prepared import prep
from shapely import contains_xy
import numpy as np
from mine import scales
signal.alarm(500)
d=json.load(open('/Users/kc/corestack-verified/native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json'))
B=[]
for f in d['features']:
    g=shape(f['geometry']); kx,ky=scales(int(g.centroid.y*1e9)); B.append(affine_transform(g,[kx/1000,0,0,ky/1000,-78*kx/1000,-13.5*ky/1000]))
n=lambda g:sum(len(p.exterior.coords)-1+sum(len(r.coords)-1 for r in p.interiors) for p in (g.geoms if hasattr(g,'geoms') else [g]))
S=[g.simplify(1) for g in B]
print('bodies',len(B),'corners',sum(map(n,B)),'after',sum(map(n,S)),'fewer in',sum(n(a)!=n(b) for a,b in zip(B,S)))
print('below 900 m2',sum(g.area<900 for g in B),'on the other side after',sum((a.area<900)!=(b.area<900) for a,b in zip(B,S)),'largest change of area',max(abs(a.area-b.area) for a,b in zip(B,S)))
print('holes',sum(any(p.interiors for p in (g.geoms if hasattr(g,'geoms') else [g])) for g in B),'parts',sum(len(getattr(g,'geoms',[g]))>1 for g in B),'corners max',max(map(n,B)))
R=random.Random(1); tot=[]
for _ in range(21):
    ox,oy=R.uniform(0,30),R.uniform(0,30); c=0
    for a,b in zip(B,S):
        A=a.buffer(15,quad_segs=64) if a.area<900 else a; D=b.buffer(15,quad_segs=64) if b.area<900 else b
        x0,y0,x1,y1=A.bounds; xs=np.arange(math.floor((x0-ox)/30)-1,math.ceil((x1-ox)/30)+2)*30+ox; ys=np.arange(math.floor((y0-oy)/30)-1,math.ceil((y1-oy)/30)+2)*30+oy
        X,Y=np.meshgrid(xs,ys); c+=bool((contains_xy(A,X,Y)!=contains_xy(D,X,Y)).any())
    tot.append(c)
print('bodies that take other pixels, for 21 places of the grid',min(tot),max(tot),sum(tot)/21)
