"""Second reviewer's own program, from rule_2.md sections 1-3, 7 alone. Exact fractions."""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from functools import lru_cache
import math
getcontext().prec=60
U=10**15
PI=D('3.14159265358979323846264338327950288419716939937510582097494459230781640629')
def dsin(x):
    s=t=x;n=1
    while abs(t)>D(10)**-55:
        t=-t*x*x/((n+1)*(n+2));n+=2;s+=t
    return s
f=1/D('298.257223563');e2=f*(2-f);e=e2.sqrt();a=D(6378137)
def z(t): return (t/(1-e2*t*t)+((1+e*t)/(1-e*t)).ln()/2/e)/2
@lru_cache(None)
def K(j):
    s=dsin(D(j)/100*PI/180);n=dsin(D(j+1)/100*PI/180)
    v=D(10)**4*(PI/180000)*a*a*(1-e2)*(z(n)-z(s))
    return int((v+D('0.5')).to_integral_value(rounding='ROUND_FLOOR'))
def nearest(v): return math.floor(v+F(1,2))
def edges(r): return [(r[i],r[(i+1)%len(r)]) for i in range(len(r))]
STRIP=U//100
def area(o):
    es=[]
    for pi,p in enumerate(o):
        for r in p:
            for (P,Q) in edges(r):
                if P[1]!=Q[1]: es.append((P,Q,pi) if P[1]<Q[1] else (Q,P,pi))
    if not es: return F(0)
    ys={F(p[1]) for x in es for p in x[:2]}
    lo,hi=min(ys),max(ys)
    for j in range(math.floor(lo/STRIP),math.ceil(hi/STRIP)+1):
        if lo<j*STRIP<hi: ys.add(F(j*STRIP))
    def sl(E): return F(E[1][0]-E[0][0],E[1][1]-E[0][1])
    S=[(sl(E),E[0][0]-sl(E)*E[0][1]) for E in es]
    for i in range(len(es)):
        for k in range(i):
            if S[i][0]!=S[k][0]:
                y=(S[k][1]-S[i][1])/(S[i][0]-S[k][0])
                if max(es[i][0][1],es[k][0][1])<y<min(es[i][1][1],es[k][1][1]): ys.add(y)
    ys=sorted(ys);tot=F(0)
    for lo,hi in zip(ys,ys[1:]):
        m=(lo+hi)/2
        c=sorted((S[i][0]*m+S[i][1],es[i][2]) for i in range(len(es)) if es[i][0][1]<m<es[i][1][1])
        odd=set();w=F(0);px=None
        for x,p in c:
            if odd: w+=x-px
            px=x;odd^={p}
        assert not odd
        tot+=w*(hi-lo)*K(math.floor(m/STRIP))
    return tot*100000/U/U
def in_ring(r,x,y):
    c=0
    for P,Q in edges(r):
        if (P[1]>y)!=(Q[1]>y) and F((Q[0]-P[0])*(y-P[1]),(Q[1]-P[1]))+P[0]>x: c^=1
    return c
def inside(o,p): return any(sum(in_ring(r,*p) for r in part)%2 for part in o)
def onedge(P,Q,p):
    return (Q[0]-P[0])*(p[1]-P[1])==(Q[1]-P[1])*(p[0]-P[0]) and min(P[0],Q[0])<=p[0]<=max(P[0],Q[0]) and min(P[1],Q[1])<=p[1]<=max(P[1],Q[1])
def touch(o,p): return inside(o,p) or any(onedge(P,Q,p) for q in o for r in q for P,Q in edges(r))
def centre(o):
    A=X=Y=0
    for part in o:
        for i,r in enumerate(part):
            ra=rx=ry=0
            for P,Q in edges(r):
                t=P[0]*Q[1]-Q[0]*P[1];ra+=t;rx+=(P[0]+Q[0])*t;ry+=(P[1]+Q[1])*t
            if ra==0: continue
            s=(1 if ra>0 else -1)*(1 if i==0 else -1)
            A+=s*ra;X+=s*rx;Y+=s*ry
    if A<=0: return None
    return nearest(F(X,3*A*10**6)),nearest(F(Y,3*A*10**6))
def bad(p): return not(-180*U<=p[0]<=180*U and -60*U<=p[1]<=60*U)
def corners(os): return [c for o in os if o for p in o for r in p for c in r]
def things(os): return sum(1+sum(1+len(r) for r in p) for o in os if o for p in o)
def large(source,least,ws,stored):
    if source not in('column','each','drawn') or not 0<=least<=10**17: return 'Argument'
    if len(ws)>10**6 or len(stored)!=len(ws) or things(ws)>10**8: return 'Size'
    if any(map(bad,corners(ws))) or any(s is not None and not 0<=s<=10**17 for s in stored): return 'Range'
    d=[None if o is None else area(o) for o in ws]
    known=any(x and s is not None for x,s in zip(d,stored))
    res=[]
    for x,s in zip(d,stored):
        if x is None: res.append((1,None));continue
        if x==0: res.append((2,None));continue
        v=x if source=='drawn' else s if source=='column' and known else x if source=='column' or s is None else s
        res.append((3,None) if v is None else (4 if v<=least else 0,nearest(v)))
    return [i+1 for i,r in enumerate(res) if r[0]==0],res
def village(pick,among,ws,ss,wells):
    if pick not in('largest','first') or among not in('chosen','all'): return 'Argument'
    if max(map(len,(ws,ss,wells)))>10**7 or things([o for _,o in ws])>10**8: return 'Size'
    if any(not 1<=n<=10**9 for n,_ in ws) or any(map(bad,corners([o for _,o in ws])+[p for p in ss+wells if p])): return 'Range'
    reg={}
    for n,o in ws: reg.setdefault(n,[]).extend(o)
    def place(p,regs):
        if p is None: return 3,0
        h=[n for n in regs if (inside if pick=='largest' else touch)(regs[n],p)]
        if not h: return 2,0
        return 1,(min(h) if pick=='largest' else h[0])
    s=[place(p,reg) for p in ss]
    ch={n for st,n in s if st==1}
    w=[place(p,{n:o for n,o in reg.items() if n in ch} if among=='chosen' else reg) for p in wells]
    return s,[(n,centre(reg[n])) for n in sorted(ch)],centre([p for n in ch for p in reg[n]]) if ch else None,w
if __name__=='__main__':
    for j,k in((0,1230907202),(-1,1230907202),(1300,1200148557),(1349,1197795383),(2860,1083988314),(5999,621773913),(3699,987894388)): assert K(j)==k,(j,K(j))
    def R(w,s,e_,n): return [[[(int(F(str(a_))*U),int(F(str(b))*U)) for a_,b in((w,s),(e_,s),(e_,n),(w,n))]]]
    u=33396049277093;b=78*U;y=135*U//10;t=y+U//100
    def r(u): return [[[(b,y),(b+u,y),(b+u,t),(b,t)]]]
    L,G,T=r(u),r(u+1),r(2*u)
    lim=4*10**10
    print(large('drawn',lim,[L,G,T],[None]*3));print([large(k,lim,[L,T,T],[401*10**8,lim,None]) for k in('column','each','drawn')])
    print(large('column',lim,[None,[],T],[900*10**8]*2+[None]));print(large('drawn',lim,[[[[(b,y),(b+U//50,t),(b+U//50,y),(b,t)]]]],[None]),large('drawn',0,[T+T],[None]))
    q=lambda *l:[p and (int(F(str(p[0]))*U),int(F(str(p[1]))*U)) for p in l]
    W=[(1,R(0,0,10,10)),(2,R(10,0,20,10)),(3,R(20,0,30,10))]
    print(village('largest','chosen',W,q((5,5),(25,5),None,(50,50)),q((15,5),(5,5),(25,1),None)))
    print([village(k,'chosen',W,q((10,5))+[(10*U-1000,5*U)]+q((30,5)),[]) for k in('largest','first')])
    print(village('largest','all',[W[0],(4,R(5,0,11,10))],q((1,5),(10.5,5)),[]))
    print(village('first','chosen',[(7,[[q((40,0),(42,0))]]),W[0]],q((41,0),(5,5)),q((41,0))))
    print(village('largest','chosen',[W[0],(1,R(20,0,30,20))],q((5,5)),[]))
