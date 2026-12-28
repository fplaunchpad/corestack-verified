import os
import numpy as np
from tif import read
E=os.environ['REPO']+'/native/build/pipelines/E/'
for n in 'annualPrecipitation meanAnnualTemperature aridityIndex referenceEvapoTranspiration topsoilPH subsoilPH topsoilBD subsoilBD topsoilOC subsoilOC topsoilCEC subsoilCEC topsoilTexture subsoilTexture AWC drainage elevation slope aspect'.split():
    v,T=read(E+n+'.tif'); print(n,v.shape,v.dtype,T.get(42113),round(T[33550][0]*111320),'m',np.unique(v)[:8] if len(np.unique(v))<15 else (v.min(),v.max()))
class t: pass
z,T=read(E+'elevation.tif'); z=z.astype(float); t.a,t.e,t.f=T[33550][0],-T[33550][1],T[33922][4]
lat=np.radians(t.f+t.e*(np.arange(z.shape[0])+.5))[1:-1,None]
kx=t.a*111320*np.cos(lat); ky=-t.e*110600
X=(z[1:-1,:-2]-z[1:-1,2:])/(2*kx); Y=(z[2:,1:-1]-z[:-2,1:-1])/(2*ky)
flat=(X==0)&(Y==0); an=np.degrees(np.arctan2(X,Y))%360; sec=(((an+22.5)%360)//45).astype(int); sec[flat]=8
sl=np.hypot(X,Y)*100
print('flat',flat.mean())
rng=np.random.default_rng(1)
for side in (3,5,8,12):
    n=opp=op4=fl=tie=fl75=lowwin=steep=0; ex=None; exf=None; ties0=0
    for _ in range(20000):
        r,q=rng.integers(0,z.shape[0]-2-side),rng.integers(0,z.shape[1]-2-side)
        s=sec[r:r+side,q:q+side].ravel(); k=np.bincount(s,minlength=9); 
        if k[:8].sum()==0: continue
        n+=1; w=int(k[:8].argmax()); d=np.radians(45*np.arange(8)); vx,vy=(k[:8]*np.sin(d)).sum(),(k[:8]*np.cos(d)).sum()
        # share of sloping pixels facing within 90 degrees (strictly) away: opposite half
        opposite=sum(k[(w+j)%8] for j in (3,4,5)); near=sum(k[(w+j)%8] for j in (-1,0,1))
        o=opposite>near; opp+=o; tie+=(k[:8]==k[w]).sum()>1; fl+=k[8]*2>side*side; lowwin+=k[w]*3<k[:8].sum()
        sx=X[r:r+side,q:q+side].sum(); sy=Y[r:r+side,q:q+side].sum(); mg=np.hypot(sx,sy)/side**2*100
        if mg>5:   # the site as a whole falls more than 5%
            steep+=1; dd=abs((np.degrees(np.arctan2(sx,sy))-45*w+180)%360-180); op4+=dd>90
            if dd>90 and ex is None: ex=(r,q,k.tolist(),w,round(np.degrees(np.arctan2(sx,sy))%360),round(mg,1))
        if o and exf is None: exf=(r,q,k.tolist(),w)
    print(side,'x',side,n,'more pixels in the three opposite sectors than in the three around the answer',opp,round(opp/n,3),'tie',round(tie/n,3),'flat majority, sector given',round(fl/n,4),'winner under a third',round(lowwin/n,3),'sites falling >5%',steep,'answer >90 deg from it',op4,'\n  ',ex,exf)
