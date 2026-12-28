import os
# Direction of a site from two height maps of Chintamani, SRTM and FABDEM taken at the nearest pixel.
import sys,numpy as np; sys.path.insert(0,sys.argv[1]+'/st_rev1')
from tif import read
E=os.environ['REPO']+'/native/build/pipelines/E/'
def grid(n): z,T=read(E+n+'.tif'); return z.astype(float),T[33550],T[33922]
z,p,o=grid('elevation'); f,q,k=grid('fabdem'); print(z.shape,p[:2],f.shape,q[:2],np.nanmin(f),f.max())
lat=o[4]-p[1]*(np.arange(z.shape[0])+.5); lon=o[3]+p[0]*(np.arange(z.shape[1])+.5)
r=np.floor((k[4]-lat)/q[1]).astype(int); c=np.floor((lon-k[3])/q[0]).astype(int); ok=(r>=0).all() and (c>=0).all() and r.max()<f.shape[0] and c.max()<f.shape[1]; print('covers',ok)
f=f[np.clip(r,0,f.shape[0]-1)][:,np.clip(c,0,f.shape[1]-1)]; k1=np.radians(lat)[1:-1,None]
def way(z):
    X=(z[1:-1,:-2]-z[1:-1,2:])/(2*p[0]*111320*np.cos(k1)); Y=(z[2:,1:-1]-z[:-2,1:-1])/(2*p[1]*110600); s=(np.floor((np.degrees(np.arctan2(X,Y))+22.5)/45).astype(int))%8; s[(X==0)&(Y==0)]=8; return X,Y,s
A,B=way(z),way(f); rng=np.random.default_rng(7)
for n in (5,12):
    t=d=h=g=gd=gh=0
    for _ in range(20000):
        i,j=rng.integers(0,A[2].shape[0]-n),rng.integers(0,A[2].shape[1]-n); w=[]
        for X,Y,s in (A,B): u=np.bincount(s[i:i+n,j:j+n].ravel(),minlength=9)[:8]; w.append(u.argmax() if u.sum() else None)
        if None in w: continue
        a=min((w[0]-w[1])%8,(w[1]-w[0])%8); st=np.hypot(A[0][i:i+n,j:j+n].mean(),A[1][i:i+n,j:j+n].mean())>.05; t+=1; d+=a>0; h+=a>=2; g+=st; gd+=st and a>0; gh+=st and a>=2
    print(f'{n}x{n}: another direction {d/t:.3f}, 90 degrees or more {h/t:.3f}; falls over 5% ({g}): {gd/g:.3f}, {gh/g:.3f}')
for n in ('topsoilPH','topsoilTexture','subsoilTexture','drainage','AWC'): v,_=read(E+n+'.tif'); print(n,v.shape,len(np.unique(v)))
