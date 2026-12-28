import pathlib; HERE=pathlib.Path(__file__).resolve().parent; ROOT=HERE.parents[3]
exec(open(HERE/'geom.py').read().split("print('valid")[0])
import rasterio
from collections import defaultdict
z=np.load(ROOT/'native/build/zones/maps.npz'); L,ins,lab=z['L'],z['ins'],z['lab']; w=((L>=2)&(L<=4)).any(0); u=w&ins
from rasterio.features import shapes
# regions by rasterio, 8-connected
t=rasterio.Affine(*z['t']); out=[]
for g,v in shapes(u.astype('uint8'),mask=u,connectivity=8,transform=t): out.append(shape(g) if 'shape' in dir() else shapely.geometry.shape(g))
r=gpd.GeoDataFrame(geometry=out,crs=4326); print('regions',len(r),'invalid outlines',(~r.is_valid).sum())
q=b.geometry.representative_point(); 
hit=gpd.sjoin(gpd.GeoDataFrame({'i':range(len(b))},geometry=q.values,crs=4326),r,predicate='within'); 
A=[];D=[]
for i,j in zip(hit.i,hit.index_right):
    g,h=b.geometry.iloc[i],r.geometry.iloc[j]; A.append(h.area/g.area); c,e=g.centroid,h.centroid; D.append(G.inv(c.x,c.y,e.x,e.y)[2])
A=np.array(A);D=np.array(D); print('matched',len(A),'area within 0.1%',(abs(A-1)<.001).sum(),'centre within 0.1 m',(D<.1).sum(), 'both',((abs(A-1)<.001)&(D<.1)).sum())
k_=~((abs(A-1)<.001)&(D<.1)); st=(b.area_ored/E if 'E' in dir() else b.area_ored/(b.to_crs(AREA).geometry.area/1e4)).to_numpy()
H=hit.reset_index(drop=True); roi=m.union_all().boundary
for a,d,i in zip(A[k_],D[k_],H.i[k_]): print(b.UID.iloc[i],'region/shape %.3f'%a,'centre off %.1f m'%d,'stored/shape %.2f'%st[i],'touches border',b.geometry.iloc[i].distance(roi)<1e-6)
print('zone centres of cut bodies matched exactly',sum((st[i]>1.1) and not q for i,q in zip(H.i,k_)))
