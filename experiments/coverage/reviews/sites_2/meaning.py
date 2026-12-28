import os
"""Real layers of Chintamani: how much a direction depends on the height map, what the soil maps can tell apart. Seeds fixed."""
import rasterio, numpy as np, json, sys
from rasterio.features import rasterize
E=os.environ['REPO']+'/native/build/pipelines/E/'
def rd(n):
    with rasterio.open(E+n) as d: return d.read(1).astype(float), d.transform
def faces(h,t):
    H,W=h.shape; lat=np.radians(t.f+t.e*(np.arange(H)+.5)); ea=t.a*111320*np.cos(lat); so=-t.e*110574
    X=np.full(h.shape,np.nan);Y=X.copy()
    X[1:-1,1:-1]=(h[1:-1,:-2]-h[1:-1,2:])/(2*ea[1:-1,None]); Y[1:-1,1:-1]=(h[2:,1:-1]-h[:-2,1:-1])/(2*so)
    a=np.degrees(np.arctan2(X,Y))%360; s=(np.floor((a+22.5)/45)%8); flat=(X==0)&(Y==0); s[flat]=8; s[np.isnan(X)]=9
    return s.astype(int), np.hypot(X,Y)*100
srtm,t=rd('elevation.tif'); s,sl=faces(srtm,t); ok=s<9
print('SRTM: flat %.1f%%'%(100*(s==8).sum()/ok.sum()))
rng=np.random.default_rng(1)
s2,_=faces(srtm+rng.uniform(-.5,.5,srtm.shape),t); s3,_=faces(srtm+rng.normal(0,1,srtm.shape),t)
f,tf=rd('fabdem.tif'); sf,slf=faces(f,tf)
H,W=srtm.shape; lat=t.f+t.e*(np.arange(H)+.5); lon=t.c+t.a*(np.arange(W)+.5)
r=np.floor((lat-tf.f)/tf.e).astype(int); c=np.floor((lon-tf.c)/tf.a).astype(int); R,C=np.meshgrid(r,c,indexing='ij')
ins=(R>=0)&(R<f.shape[0])&(C>=0)&(C<f.shape[1]); sF=np.full(s.shape,9); sF[ins]=sf[R[ins],C[ins]]
for lo,hi in ((0,2),(2,5),(5,10),(10,1000),(0,1000)):
    m=(s<8)&(sl>=lo)&(sl<hi); g=m&(sF<8); d=np.abs(s-sF); d=np.minimum(d,8-d)
    print(f'slope {lo}-{hi}%: {100*m.sum()/((s<8).sum()):.0f}% of pixels with a direction; changed by the rounding to whole m {100*(s2[m]!=s[m]).mean():.0f}%; by an error of 1 m {100*(s3[m]!=s[m]).mean():.0f}%; other sector by FABDEM {100*(s[g]!=sF[g]).mean():.0f}%, by 90 degrees or more {100*(d[g]>=2).mean():.0f}%')
def win(sec,n,i,j):
    q=sec[i:i+n,j:j+n].ravel(); q=q[q<8]
    return -1 if q.size==0 else int(np.bincount(q,minlength=8).argmax())
for n in (5,12,33):
    P=[(rng.integers(1,H-n-1),rng.integers(1,W-n-1)) for _ in range(20000)]; P=[p for p in P if (sF[p[0]:p[0]+n,p[1]:p[1]+n]<9).all()]
    a=np.array([win(s,n,*p) for p in P]); b=np.array([win(sF,n,*p) for p in P]); g=(a>=0)&(b>=0); d=np.abs(a-b); d=np.minimum(d,8-d)
    # mean slope of the plane over the square, by the edges
    print(f'{n} by {n} pixels, {g.sum()} squares: other winner by FABDEM {100*(a[g]!=b[g]).mean():.0f}%, by 90 degrees or more {100*(d[g]>=2).mean():.0f}%, opposite (180) {100*(d[g]==4).mean():.1f}%')
# soil
names=['topsoilBD','subsoilBD','topsoilCEC','subsoilCEC','topsoilOC','subsoilOC','topsoilPH','subsoilPH','topsoilTexture','subsoilTexture','AWC','drainage']
L=[rd(n+'.tif') for n in names]; ts=L[0][1]; st=np.stack([a for a,_ in L]); u=np.unique(st.reshape(12,-1).round(4),axis=1); print('different soils on all twelve maps:',u.shape[1]); print(u)
top=L[6][0]; runs=[]
for row in top:
    e=np.flatnonzero(np.diff(row)); runs+=list(np.diff(e))
print('runs in a row (pixels), shortest:',np.unique(runs,return_counts=True)[0][:8],np.unique(runs,return_counts=True)[1][:8])
g=json.load(open(os.environ['REPO']+'/native/build/india/watersheds.json')); fs=g['features'] if isinstance(g,dict) and 'features' in g else g
print(type(g), len(fs)); 
geo=[x['geometry'] for x in fs]; one=0; combos=set()
for q in geo:
    m=rasterize([(q,1)],top.shape,transform=ts); v=st[:,m==1]; k=np.unique(v.round(4),axis=1).shape[1]; one+=k==1; combos.add(k)
print('watersheds with one soil in all pixels:',one,'of',len(geo))
# Squares that clearly fall to one side: the plane through the SRTM heights falls by more than 5% (metres), and the two height maps again.
lat0=np.radians(13.5); dx=t.a*111320*np.cos(lat0); dy=-t.e*110574
for n in (5,12):
    jj,ii=np.meshgrid(np.arange(n)-(n-1)/2,np.arange(n)-(n-1)/2); k=(jj**2).sum(); tot=diff=far=0
    for _ in range(40000):
        i,j=rng.integers(1,H-n-1),rng.integers(1,W-n-1); w=srtm[i:i+n,j:j+n]
        if (sF[i:i+n,j:j+n]>8).any() or np.hypot((w*jj).sum()/k/dx,(w*ii).sum()/k/dy)<.05: continue
        a,b=win(s,n,i,j),win(sF,n,i,j)
        if a<0 or b<0: continue
        q=min(abs(a-b),8-abs(a-b)); tot+=1; diff+=q>0; far+=q>1
    print(f'{n} by {n}, plane steeper than 5%: {tot} squares, other winner by FABDEM {100*diff/tot:.0f}%, by 90 degrees or more {100*far/tot:.1f}%')
print('a pixel of rain, temperature, aridity, evapotranspiration: %.0f ha'%(0.008333333*111320*np.cos(lat0)*0.008333333*110574/1e4))
