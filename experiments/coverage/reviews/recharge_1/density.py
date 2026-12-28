import os
# Stand-in for the drainage density: the share of pixels of distToDrainage.tif with its lowest value, per real watershed. Then section 5.
import sys, json, struct, subprocess, numpy as np, rasterio
from rasterio import features
R,T=sys.argv[1:3]; P=os.environ['REPO']+'/native/build/pipelines/'
D=json.load(open(P+'B/drought.chik_ballapur_chintamani_drought.json'))['features']
with rasterio.open(P+'E/distToDrainage.tif') as r: a=r.read(1); t=r.transform
print({int(v):int((a==v).sum()) for v in np.unique(a)})
ids=features.rasterize(((f['geometry'],k+1) for k,f in enumerate(D)),a.shape,transform=t)
n=len(D); d=[int(round(1e6*(a[ids==k+1]==1).mean())) for k in range(n)]; ha=[f['properties']['area_in_ha'] for f in D]
print('densities (millionths)',sorted(d)[:5],np.median(d),sorted(d)[-5:]); print('smallest watersheds ha',sorted(ha)[:5])
def pot(d,rock,reg=None):
    reg=reg or [1]*len(d); b=struct.pack('<4q',0,0,0,len(d))+b''.join(struct.pack('<qBBB',v,g,0,rock) for v,g in zip(d,reg))
    open(T+'/p.in','wb').write(b); assert subprocess.run([R,'potential',T+'/p.in',T+'/p.out'],capture_output=True,text=True).stdout=='done\n'; return list(open(T+'/p.out','rb').read())
for rock in (1,2,3):
    full=pot(d,rock); print('rock',rock,{k:full.count(k) for k in (1,2,3)})
    best=max(range(n),key=lambda k:sum(x!=y for j,(x,y) in enumerate(zip(full,pot(d,rock,[int(i!=k) for i in range(n)]))) if j!=k))
    w=pot(d,rock,[int(i!=best) for i in range(n)]); ch=[j for j in range(n) if j!=best and w[j]!=full[j]]
    print('  leaving out watershed',D[best]['properties']['uid'],'%.0f ha density %d'%(ha[best],d[best]),'changes',len(ch),'of',n-1,'= %.0f ha'%sum(ha[j] for j in ch),{(full[j],w[j]) for j in ch})
print('--- all orders 1..8 with their weights, 30 m for each pixel')
W=[65-5*k for k in range(12)]; cnt=[[int(((ids==k+1)&(a==o)).sum()) for o in range(1,9)] for k in range(n)]
wd=[round(1e6*sum(W[o+1]*c for o,c in enumerate(x))*.03/385/(h/100)) for x,h in zip(cnt,ha)]; pd=[round(1e6*sum(x)*.03/(h/100)) for x,h in zip(cnt,ha)]
print('orders, pixels',[sum(x[o] for x in cnt) for o in range(8)]); print('weighted min median max',min(wd),np.median(wd),max(wd),'plain',min(pd),np.median(pd),max(pd))
r=lambda v:np.argsort(np.argsort(v)); print('rank correlation',np.corrcoef(r(wd),r(pd))[0,1])
for rock in (1,2,3):
    x,y=pot(wd,rock),pot(pd,rock); print('rock',rock,'weighted',{k:x.count(k) for k in (1,2,3)},'plain',{k:y.count(k) for k in (1,2,3)},'differ',sum(p!=q for p,q in zip(x,y)))
    best=max(range(n),key=lambda k:sum(x!=y for j,(x,y) in enumerate(zip(pot(wd,rock),pot(wd,rock,[int(i!=k) for i in range(n)]))) if j!=k))
    w=pot(wd,rock,[int(i!=best) for i in range(n)]); ch=[j for j in range(n) if j!=best and w[j]!=x[j]]; print('  without',D[best]['properties']['uid'],wd[best],'change',len(ch),'%.0f ha'%sum(ha[j] for j in ch))
pairs=[(pd[i]-pd[j],i,j) for i in range(n) for j in range(n) if pd[i]>pd[j] and wd[i]<wd[j]]; g,i,j=max(pairs); print('more stream but lower weighted:',D[i]['properties']['uid'],pd[i],wd[i],cnt[i],'and',D[j]['properties']['uid'],pd[j],wd[j],cnt[j])
