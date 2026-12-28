import pathlib; ROOT=pathlib.Path(__file__).resolve().parents[4]
import rasterio,numpy as np,geopandas as gpd,shapely
from rasterio.features import geometry_mask,rasterize
W=str(ROOT)+'/native/build/'
L=[]
for y in range(2017,2026):
    with rasterio.open(W+f'india/{y}.tif') as r: L.append(r.read(1)); t=r.transform; print(y,r.shape,r.nodata,r.dtypes) if y==2017 else None
L=np.stack(L); m=gpd.read_file(W+'india/watersheds.json')
ins=~geometry_mask(m.geometry,L.shape[1:],t)
b=gpd.read_file(W+'pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json')
lab=rasterize(((g,i+1) for i,g in enumerate(b.geometry)),L.shape[1:],transform=t,dtype='int32')
with rasterio.open(W+'pipelines/E/distToDrainage.tif') as r: so=r.read(1); print(r.shape,r.transform,np.unique(so))
np.savez(ROOT/'native/build/zones/maps.npz',L=L,ins=ins,lab=lab,so=so,t=np.array(t)[:6],t30=np.array(r.transform)[:6]); print(t)
# stream pixel in a body: centre in outline, touched, by the 10 m pixels
def big(touch): return [ (lambda v: v)(None) ]
c=b.geometry
def stat(touch):
    out=[]
    T=np.array(r.transform)[:6]; tr=r.transform
    for g in c:
        x0,y0,x1,y1=g.bounds; c0=int((x0-tr.c)/tr.a)-1; c1=int((x1-tr.c)/tr.a)+2; r0=int((y0-tr.f)/tr.e)-0; r0=int((tr.f-y1)/-tr.e)-1; r1=int((tr.f-y0)/-tr.e)+2
        r0=max(r0,0);c0=max(c0,0)
        w=so[r0:r1,c0:c1]; k=~geometry_mask([g],w.shape,tr*rasterio.Affine.translation(c0,r0),all_touched=touch)
        v=w[k]; out.append((len(v), int(v[(v>0)&(v<255)].max()) if ((v>0)&(v<255)).any() else 0))
    return np.array(out)
A=stat(False);B=stat(True)
print('bodies without a centre of a 30 m pixel',(A[:,0]==0).sum(),'without a touched one',(B[:,0]==0).sum(),len(b))
f=b.on_drainage_line.astype(bool).to_numpy(); o=b.max_stream_order.to_numpy()
print('flag against a stream pixel touched',np.array([[((f==i)&((B[:,1]>0)==j)).sum() for j in (0,1)] for i in (0,1)]))
print('flag against centre',np.array([[((f==i)&((A[:,1]>0)==j)).sum() for j in (0,1)] for i in (0,1)]))
print('order equal where a touched stream pixel',(B[B[:,1]>0,1]==o[B[:,1]>0]).sum(),(B[:,1]>0).sum(), 'centre',(A[A[:,1]>0,1]==o[A[:,1]>0]).sum(),(A[:,1]>0).sum())
import pandas as pd
print(b.groupby('max_stream_order').max_catchment_area.describe(percentiles=[.5]).round(3)); print(pd.crosstab(b.max_stream_order,b.on_drainage_line))
b['na']=A[:,0]; print('published order of bodies without a centre',np.unique(o[A[:,0]==0],return_counts=True))
