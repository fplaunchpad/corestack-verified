import pathlib; ROOT=pathlib.Path(__file__).resolve().parents[4]
import numpy as np
from scipy import ndimage as N
z=np.load(ROOT/'native/build/zones/maps.npz');L=z['L'];ins=z['ins'];lab=z['lab']
print('codes',np.unique(L),'gap differs between years',((L==0).any(0)!=(L==0).all(0)).sum(), (L[:,ins]==0).any())
w=((L>=2)&(L<=4)); u=w.any(0)&ins; u8=w[:8].any(0)&ins
for n,s in (('8',np.ones((3,3))),('4',None)):
    for m,name in ((u,'all'),(u8,'without the last')):
        l,k=N.label(m,s); c=np.bincount(l.ravel())[1:]; print(n,name,'bodies',k,'of one pixel',(c==1).sum(),'pixels',m.sum())
l,k=N.label(u,np.ones((3,3))); c=np.bincount(l.ravel())
lu,ku=N.label(w.any(0),np.ones((3,3))); cu=np.bincount(lu.ravel()); 
print('bodies whose region goes on outside',sum(cu[lu[l==i][0]]>c[i] for i in np.where((c>1))[0][1:2000:1])) if 0 else None
# shares: centre from pixels against centre of the published shape
import json
fs=json.load(open(str(ROOT)+'/native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json'))['features']
pairs=0;same=0;t=z['t']
idx=np.nonzero(lab); 
import collections
m=collections.defaultdict(set)
for a,b in zip(lab[idx],l[idx]): m[a].add(b)
print('published bodies in one region',sum(len(v)==1 and 0 not in v for v in m.values()),len(m))
