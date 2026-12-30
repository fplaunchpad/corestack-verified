import random,datetime as D
from fractions import Fraction as F
from own import place
def q(seed):
    r=random.Random(seed); y=r.randrange(1971,2030); mo=r.randrange(1,13); base=(D.date(y,mo,1)-D.date(1970,1,1)).days
    kind=r.randrange(4); w=[[0,base,base+r.choice([0,1,3,31]),0,0,0],[1,y,mo,r.choice([1,2,14]),0,0],[2,y-(mo<7),0,0,0,0],[3,base,base+r.randrange(0,50),r.randrange(1,20),r.randrange(1,20),r.randrange(3)]][kind]
    for _ in range(100):
        m=r.randrange(8)
        if m==0: x,yy,u=r.randrange(68*10**9,98*10**9),r.randrange(6*10**9,38*10**9),10**9
        elif m==1: u=480; x,yy=r.randrange(-180*u,180*u),r.choice([0,60*u,-60*u,r.randrange(-60*u,60*u+1)])
        elif m==2: u=480; x,yy=0,r.randrange(-60*u,60*u+1)
        elif m==3: u=r.choice([1,2,7,10**18]); x,yy=r.randrange(-180*u,180*u+1),r.randrange(-60*u,60*u+1)
        elif m==4: u=240; x,yy=r.randrange(-180*u,180*u),r.randrange(-60*u,60*u)
        elif m==5: x,yy,u=78050000000000+r.randrange(-3,4),13400000000000+r.randrange(-3,4),10**12
        else: x=yy=None
        if x is None:
            sz=r.choice([1,3,270]); u=r.choice([240,480,10**6,1000]); we,no=r.randrange(-170,170)*u,r.randrange(-50,60)*u; co,ro=r.randrange(0,9*u//sz+1),r.randrange(0,9*u//sz+1); pos=[1,we,no,sz,u,co,ro]; lam,phi=F(2*we+(2*co+1)*sz,2*u),F(2*no-(2*ro+1)*sz,2*u)
        else: pos=[0,x,yy,u]; lam,phi=F(x,u),F(yy,u)
        if abs(lam)<=180 and abs(phi)<=60: break
    C,_,L=place(lam,phi); k,l=C.__floor__(),L.__floor__()
    W,H=r.choice([(2,2),(2,2),(2,2),(3,2),(4,5),(3,3),(3,2),(2,3),(1,2),(2,1),(1,1)]); k0=max(0,k-r.choice([0]*7+[max(0,W-2)]*3+[1])); r0=max(0,l-r.choice([0]*7+[max(0,H-2)]*3+[1]))
    lo,hi=r.choice([(0,32700),(0,32700),(-100,100),(5,5),(-10**6,10**6)]); im=[]; d=max(0,base+r.randrange(-20,3)); miss=r.choice([0,0,.1,.4]); span=r.choice([1,8,40]); eq=r.random()<.2
    for _ in range(r.choice([0,1,2,4,5,8,46])):
        s=r.choice([8,8,8,8,1,5,6]); row=[None if r.random()<miss else r.choice([0,r.randrange(0,span*10),r.randrange(-5,200),32700,32701,32767,-1]) if r.random()<.5 else r.randrange(0,99) for _ in range(W*H)]
        if eq and im: row=list(im[-1][2])
        im.append((d,s,row)); d+=s+r.choice([0,0,0,1,8,20])
    a,b=r.choice([(1,1),(1,1),(100,1),(10**8,1),(1,7),(3,2),(10**9,10**9)]); l=w+pos+[k0,r0,W,H,lo,hi,int(r.random()<.7),r.randrange(2),r.randrange(2),r.choice([1,1,8,16,28,31]),a,b,len(im)]
    for d,s,z in im: l+=[d,s]+z
    if r.random()<.12:
        for _ in range(r.choice([1,1,2])): i=r.randrange(len(l)); l[i]=r.choice([-1,0,2,5,9,None,10**6+1,10**9+1,10**18+1,366,367,86400,43200])
    return l
def real(seed):
    """Shapes of the real layer: a crop year of composites that begin on 1 January and every 8 days, the last of 5 or 6 days, India, 0.1 mm for 8 days with the marks 32761 to 32767, by start, mean, leave."""
    r=random.Random(seed); y=r.randrange(2017,2025); e=lambda *d:(D.date(*d)-D.date(1970,1,1)).days; im=[]
    lam,phi=r.randrange(68*10**12,98*10**12),r.randrange(6*10**12,38*10**12); C,_,L=place(F(lam,10**12),F(phi,10**12)); W,H=r.choice([(2,2),(3,3),(6,4)]); k,l=C.__floor__()-r.randrange(W-1),L.__floor__()-r.randrange(H-1); base=r.randrange(150,600)
    for yy in (y,y+1):
        for d in range(e(yy,1,1),e(yy+1,1,1),8):
            if e(y,5,20)<=d<e(y+1,7,20): im.append((d,min(8,e(yy+1,1,1)-d),[r.randrange(32761,32768) if r.random()<.05 else max(0,base+r.randrange(-60,60)) for _ in range(W*H)]))
    q=[1,y,7,12,0,0,0,lam,phi,10**12,k,l,W,H,0,32700,1,r.randrange(2) if seed%3==0 else 0,1,1,r.choice([100,1,10**6]),1,len(im)]
    for d,s,z in im: q+=[d,s]+z
    return q
