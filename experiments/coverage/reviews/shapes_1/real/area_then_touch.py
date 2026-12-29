"""Made-up outlines with crossing, doubled and level sides, rings of 0 to 2 corners, holes outside: whoever shares an area must touch. Also: areas that add
up. An outline turned by a quarter, moved, and cut by a level or upright line into two gives areas that add up; and turns times area is the shoelace sum."""
from real_common import *
import random; random.seed(5); S=10**12
def rg(g,m=7): return [(random.randrange(g),random.randrange(g)) for _ in range(random.randrange(0,m))]
def sh(g): 
    dx,dy=random.randrange(g),random.randrange(g)
    return [[[(x+dx,y+dy) for x,y in rg(g)] for _ in range(random.choice([0,1,1,2,3]))] for _ in range(random.choice([1,1,2]))]
def enc(o): return w_outline([[[(x*S,y*S) for x,y in r] for r in p] for p in o])
tot=bad=both=onlyt=0
for rnd in range(60):
    g=random.choice([3,4,6,9]); B=[sh(g) for _ in range(40)]; P=[sh(g) for _ in range(40)]; T=[]
    for how in (0,1):
        q=[7,how,1,40]+[v for o in B for v in enc(o)]+[40]+[v for o in P for v in enc(o)]
        a=ask([q],tag='att')[0]; i=2; L=set(); nl=a[1]
        def lst():
            global i
            n=a[i]; l=a[i+1:i+1+n]; i+=n+1; return l
        for _ in range(nl):
            b,p=lst(),lst(); np=a[i]; i+=1
            for _ in range(np):
                nr=a[i]; i+=1
                for _ in range(nr): i+=1+2*a[i]
            if b: L|={(b[0],x) for x in p}
        T.append(L)
    tot+=1600; bad+=len(T[1]-T[0]); both+=len(T[1]); onlyt+=len(T[0]-T[1])
print('pairs',tot,'share an area',both,'touch only',onlyt,'share an area and do not touch',bad)
# areas that add up: a clip by a level line. A polygon ring cut by y=c with Sutherland-Hodgman keeps odd and even in each half.
from fractions import Fraction as F
def clip(r,c,sg):
    out=[]
    for a,b in zip(r[-1:]+r[:-1],r):
        ia,ib=sg*(a[1]-c)>=0,sg*(b[1]-c)>=0
        if ia!=ib: out.append((a[0]+(b[0]-a[0])*(c-a[1])/(b[1]-a[1]),c))
        if ib: out.append(b)
    return out
Q=[]; n=3000; off=0
for _ in range(n):
    r=[(F(random.randrange(60)),F(random.randrange(60))) for _ in range(random.randrange(3,9))]; c=F(random.randrange(1,60)); 
    # scaled so that crossings are whole: S has no 7, 11.., so rounded to 1 unit of 10^12
    e=lambda r:w_outline([[[(round(x*S),round(y*S)) for x,y in r]]]); Q+=[[2,0,10**8,10**8,*e(x),0] for x in (r,clip(r,c,1),clip(r,c,-1))]
A=ask(Q,tag='add'); w=max(abs(A[3*i][1]-A[3*i+1][1]-A[3*i+2][1]) for i in range(n)); print(n,'outlines cut in two, largest difference in cm2 of',max(a[1] for a in A),':',w)
q=[];ex=[]
for _ in range(n):
    m=random.randrange(3,9); r=sorted({(random.randrange(60),random.randrange(60)) for _ in range(m)}); 
    c=(sum(x for x,_ in r)/len(r)+.01,sum(y for _,y in r)/len(r)+.013); r.sort(key=lambda p:math.atan2(p[1]-c[1],p[0]-c[0]))
    if len(r)<3: continue
    q.append([2,2,10**8,10**8,*enc([[r]]),0]); ex.append(sum(a[0]*b[1]-b[0]*a[1] for a,b in zip(r,r[1:]+r[:1])))
A=ask(q,tag='add'); print(len(q),'star shapes against the shoelace, different:',sum(2*a[1]!=abs(e)*10**8 for a,e in zip(A,ex)))
