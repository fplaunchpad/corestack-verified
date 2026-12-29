"""The program on Chintamani. Real: the lists of villages, the heights (FABDEM), the areas. Made up: distances (straight line to the town, in m)."""
import os
import geopandas as g, pandas as pd, numpy as np, rasterio, rasterio.mask, subprocess
P=os.environ['REPO']+'/native/build/pipelines/'; M=-10**12
w=g.read_file(P+'B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'); v=g.read_file(P+'C/panchayat_boundaries.chik_ballapur_chintamani.json').to_crs(32643)
r=rasterio.open(P+'E/fabdem.tif'); H=[];one=[]
for x in w.to_crs(r.crs).geometry:
    h=np.sort(rasterio.mask.mask(r,[x],crop=True,filled=False)[0][0].compressed().astype(float)); H.append((h[0],h[-1],h.mean())); one.append(max(h[1]-h[0],h[-1]-h[-2])/(h[-1]-h[0]))
print('largest share of the relief that one single pixel decides',max(one),'median',np.median(one))
mm=lambda x:int(round(x*1000)); A=[int(round(a*1e8)) for a in w.area_in_ha]; n=len(w)
def ask(q): open('r.in','w').write(' '.join(map(str,q))+'\n'); subprocess.run(['./prog','r.in','r.out'],check=True,capture_output=True); return list(map(int,open('r.out').read().split()))
h5=[1,n,*(z for i,(a,b,c) in enumerate(H,1) for z in (i,mm(a),mm(b),mm(c)))]; ar=[1,n,*(z for i,a in enumerate(A,1) for z in (i,a))]
e=ask([5,1,0,n,*h5,*ar]); a=ask([5,1,1,n,*h5,*ar]); print('mean of the tehsil, equal and by area, m:',e[1]/1000,a[1]/1000,'k n',e[3:5]); print('sign of the relative height changes in',sum((x>0)!=(y>0) for x,y in zip(e[7::4],a[7::4])))
t=pd.read_csv('pairs.csv'); ids={u:i for i,u in enumerate(w.uid,1)}; q=v[v.vill_ID==803231].geometry.iloc[0].centroid; u=v[v.vill_ID>0].dissolve('vill_ID').centroid.distance(q); ls=[]
for uid in w.uid:
    s=set()
    for x in t[t.uid==uid].vill_ID: s.add(int(x))
    if s: ls.append([ids[uid],len(s),*list(s)])
# one line for each outline, as in the layer: the town has 32. Its distances: the ward's own number of people stands for a figure that differs between outlines.
town=v[v.vill_ID==803231]; d=[(k,*[int(z)]*4) for k,z in u.items() if k!=803231]; same=d+[(803231,0,0,0,0)]*32; differ=d+[(803231,int(p),0,0,0) for p in town.TOT_P]
for name,di in (('32 lines of the town alike',same),('32 lines of the town differ (as their TOT_P does)',differ)):
    for over,gaps in ((1,1),(1,0),(0,1)):
        o=ask([3,0,over,gaps,n,n,*range(1,n+1),1,len(ls),*(z for l in ls for z in l),1,len(di),*(z for l in di for z in l),0,0]); why=o[2::16]; print(name,'over',over,'gaps',gaps,'reasons of the bank',pd.Series(why).value_counts().to_dict(),'k<n',sum(k<m for k,m in zip(o[3::16],o[4::16])))
