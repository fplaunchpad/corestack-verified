import os
import struct,subprocess,random
from fractions import Fraction as F
from decimal import Decimal as Dc, getcontext
getcontext().prec=60
D=os.environ['OUT']+'/'
PI=Dc('3.14159265358979323846264338327950288419716939937510582097494459')
def atan(q):
    if q>1: return PI/2-atan(1/q)
    n=0
    while q>Dc('0.01'): q=q/(1+(1+q*q).sqrt()); n+=1
    s=t=q; k=1
    while abs(t)>Dc(10)**-58: t=-t*q*q; k+=2; s+=t/k
    return s*2**n
def ang(x,y):
    a=atan(Dc(abs(x))/Dc(abs(y)))*180/PI if y else Dc(90)
    return a if y>0 and x>=0 else 180-a if x>=0 else 180+a if y<=0 and x<0 else 360-a
rng=random.Random(5); P=[]
pell=[(2,5),(5,12),(12,29),(29,70),(70,169),(169,408),(408,985),(985,2378),(2378,5741),(5741,13860),(13860,33461),(33461,80782),(80782,195025),(195025,470832)]
for a,b in pell:
    for x,y in ((a,b),(b,a)):
        for i in (1,-1):
            for j in (1,-1): P.append((i*x,j*y))
while len(P)<9000:
    k=rng.choice((10,1000,1000000)); x,y=rng.randint(-k,k),rng.randint(-k,k)
    if x or y: P.append((x,y))
M=-10**18; W=4*len(P); rows=[[M]*W for _ in range(3)]
for i,(x,y) in enumerate(P):  # west - east = x, south - north = y
    c=4*i+1; ux=min(max(x,-90000),1000000); rows[1][c]=0
    a=max(-100000,min(1000000,x)); 
    w,e=(x,0) if 0<=x else (0,-x); s,n=(y,0) if 0<=y else (0,-y)
    rows[1][c-1],rows[1][c+1],rows[2][c],rows[0][c]=w,e,s,n
nums=[7,3,W,3,3,3,W]+[30000]*3+[30000]*3+[v for r in rows for v in r]
open(D+'tmp/in','wb').write(struct.pack('<%dq'%len(nums),*nums)); print(subprocess.run([D+'base/native/build/sites/sites',D+'tmp/in',D+'tmp/out'],capture_output=True,text=True))
o=open(D+'tmp/out','rb').read()[2:]; bad=0; lim={}
for i,(x,y) in enumerate(P):
    q=6*(W+4*i+1); s,e=o[q],o[q+1]; a=struct.unpack('<I',o[q+2:q+6])[0]; v=ang(x,y)
    ts=int((v+Dc('22.5'))//45)%8; ta=int((v*1000+Dc('0.5'))//1)%360000
    if (s,a)!=(ts,ta) or e!=1: bad+=1; print('WRONG',x,y,s,a,e,ts,ta)
    bya=((a+22500)//45000)%8
    if bya!=s: lim.setdefault(a,[]).append((x,y,s))
print(len(P),'directions, wrong',bad,'; sector other than that of the printed aspect:',sum(map(len,lim.values())))
for a in sorted(lim): print(a,lim[a][:3])
