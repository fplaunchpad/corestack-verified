import os
# own check: sector shares of square sites, from the published elevation of Chintamani, Horn-free central differences
import numpy as np,sys; sys.path.insert(0,sys.argv[1]+'/st_rev1')
from tif import read
z,T=read(os.environ['REPO']+'/native/build/pipelines/E/elevation.tif'); z=z.astype(float)
px,py=T[33550][0],T[33550][1]; lat=np.radians(T[33922][4]-py*(np.arange(z.shape[0])+.5))[1:-1,None]
X=(z[1:-1,:-2]-z[1:-1,2:])/(2*px*111320*np.cos(lat)); Y=(z[2:,1:-1]-z[:-2,1:-1])/(2*py*110600)
flat=(X==0)&(Y==0); sec=(np.floor((np.degrees(np.arctan2(X,Y))+22.5)/45).astype(int))%8; sec[flat]=8
rng=np.random.default_rng(29)
for n in (5,12,20):
    low=ties=far=t=f=0
    for _ in range(20000):
        r,c=rng.integers(0,X.shape[0]-n),rng.integers(0,X.shape[1]-n); k=np.bincount(sec[r:r+n,c:c+n].ravel(),minlength=9)[:8]
        if not k.sum(): continue
        t+=1; w=k.argmax(); low+=3*k[w]<k.sum(); ties+=(k==k[w]).sum()>1
        x,y=X[r:r+n,c:c+n].sum(),Y[r:r+n,c:c+n].sum()
        if np.hypot(x,y)/n/n>.05: f+=1; far+=abs((np.degrees(np.arctan2(x,y))-45*w+180)%360-180)>67.5
    print(f'{n}x{n}: winner under a third {low/t:.3f}, tie {ties/t:.3f}; falls over 5%: {f}, more than one and a half sectors off {far/max(f,1):.3f}')
