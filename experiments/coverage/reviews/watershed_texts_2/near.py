"""Exact questions of my own near limits: near.py PROGRAM"""
import sys,random; from fractions import Fraction as F; from decimal import Decimal as D; import mine; from ask import ask
R=random.Random(77); L=[]
def add(*w): L.append(' '.join(map(str,w)))
# 4: P at the two sides of (2k-1) sqrt(pi A)/10, for A and k over all sizes, and A at both sides for P
for i in range(12000):
    a=R.randint(1,10**R.randint(1,14)); r=(mine.PI*a).sqrt()/10; k=R.choice([1,2,R.randint(1,400),R.randint(1,max(1,int(D(10**10)/r/2)))]); p=int((2*k-1)*r)
    for q in (p,p+1):
        if 0<=q<=10**10: add(4,q,0,a,0)
    p=R.randint(1,10**R.randint(1,10)); k=R.randint(1,300); a=int(D(100*p*p)/((2*k-1)**2*mine.PI))
    for q in (a,a+1):
        if 1<=q<=10**14: add(4,p,0,q,0)
n4=len(L)
# 7: move one share by halving until D crosses the limit, both sides
near=[]
for i in range(700):
    on=R.randint(0,1); lim=R.choice([1,2,5,10,50,100,150,200,400,600,690] if on else [1,3,10,50,100,200,300,500,700,830]); T=D(lim)/1000; T=T if on else T*T
    N=R.choice([10**6,10**6,999983,1000,37]); a=[R.randint(0,N) for _ in range(5)]; b=[R.randint(0,N)*R.randint(0,1) for _ in range(5)]
    if R.random()<.5: b=[max(0,min(N,x+R.randint(-N//9,N//9))) for x in a]
    if R.random()<.3: a[2:]=b[2:]=[0,0,0]
    j=R.randrange(5)
    def d(v): c=list(b); c[j]=v; return mine.div(a,c) if sum(a) and sum(c) else None
    lo,hi=0,N; x,y=d(lo),d(hi)
    if x is None or y is None or (x>T)==(y>T): continue
    while hi-lo>1:
        m=(lo+hi)//2
        if (d(m)>T)==(x>T): lo=m
        else: hi=m
    for v in (lo,hi):
        c=list(b); c[j]=v; near.append(abs(d(v)-T)); add(7,on,lim,5,5,*[w for z in a+c for w in (z,0)])
n7=len(L)
# shares that turn a half: 8, 3 and 9; T with 2 T | 10^6 x (2k+1)
for i in range(6000):
    T=2*R.randint(1,10**R.randint(1,13)); x=T*R.randint(0,2*10**6)//(2*10**6)
    T2=R.choice([2**R.randint(7,40),64*5**R.randint(0,8),128*3,2*10**6,4*10**6])
    x2=R.randint(0,min(10**14,3*T2)); add(8,R.randint(1,6),0,2,min(T,10**14),0,min(x,10**14),0,min(x+1,10**14),0); add(8,5,20,2,T2,0,x2,0,R.randint(0,T2),0)
    s=R.choice([1,2,4,128,2*10**6]); u=[R.randint(-s,s) for _ in range(4)]; g=[0,0,R.choice([64,128,1,s]),u[0],0,0,R.choice([64,-63,s]),u[1],9,9,R.choice([128,s]),u[2],9,0,R.choice([64,3]),u[3]]
    add(9,5,0,0,R.choice([0,1,2]),R.randint(0,1),R.randint(0,1),4,*[w for z in g for w in (z,0)])
n8=len(L)
# 12: fractions that touch with long parts
for i in range(6000):
    q=R.randint(1,10**R.randint(1,299)); p=R.randint(-q*3,q*3); k=R.randint(1,9)
    p2,q2=p*k,q*k
    if R.random()<.6: p2+=R.choice([1,-1])
    lim=(p,q); v=(p2,q2)
    add(12,R.randint(0,1),1,2,2,0,1,1,2,1,R.randint(1,6),*lim,2,R.randint(1,6),*lim,0,1,2,R.randint(1,6),*v,*v,0,1,R.choice([1,2]) if 0 else 2,*R.choice([(*v,0),('M','M',R.randint(1,5))]),*R.choice([(*lim,0),('M','M',R.randint(1,5))]))
got=ask(sys.argv[1],L,900); bad=[(l,g) for l,g in zip(L,got) if mine.text(mine.ans(l))!=g]
print('compactness',n4,'divergence',n7-n4,'halves',n8-n7,'fractions',len(L)-n8,'; differ',len(bad),bad[:2]); near.sort(); print('nearest D to a limit',near[0],near[len(near)//2])
