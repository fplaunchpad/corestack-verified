"""Section 5 of rule_2.md, written from the words of the rule before any program was opened."""
from fractions import Fraction as F
import math, functools
U=10**15
def edges(ring):
    n=len(ring); return [(ring[i],ring[(i+1)%n]) for i in range(n)]
def inring(p,ring):
    c=0
    for a,b in edges(ring):
        if (a[1]>p[1])!=(b[1]>p[1]):
            x=a[0]+F(p[1]-a[1])*(b[0]-a[0])/(b[1]-a[1])
            if x>p[0]: c^=1
    return c
def isin(p,o): return any(sum(inring(p,r) for r in part)%2 for part in o)
def area(o):
    """points in, square units, by horizontal slabs between all corners and crossings"""
    es=[(a,b,i) for i,part in enumerate(o) for r in part for a,b in edges(r) if a[1]!=b[1]]
    es=[(a,b,i) if a[1]<b[1] else (b,a,i) for a,b,i in es]
    ys={F(p[1]) for a,b,_ in es for p in(a,b)}
    for i in range(len(es)):
        a,b,_=es[i]; d=(b[0]-a[0],b[1]-a[1])
        for j in range(i):
            c,e,_=es[j]; f=(e[0]-c[0],e[1]-c[1])
            den=d[0]*f[1]-d[1]*f[0]
            if den==0: continue
            t=F((c[0]-a[0])*f[1]-(c[1]-a[1])*f[0],den)
            if 0<=t<=1: ys.add(a[1]+t*d[1])
    ys=sorted(ys); tot=F(0)
    X=lambda a,b,y:a[0]+(y-a[1])*F(b[0]-a[0],b[1]-a[1])
    for lo,hi in zip(ys,ys[1:]):
        m=(lo+hi)/2
        l=sorted((X(a,b,m),i,X(a,b,lo)+X(a,b,hi)) for a,b,i in es if a[1]<m<b[1])
        par=[0]*len(o); on=0; prev=None
        for x,i,s in l:
            if on: tot+=(s-prev)*(hi-lo)/2
            par[i]^=1; on=any(par); prev=s
    return tot
def nearest(v): return math.floor(v+F(1,2))
def centre(o):
    A=X=Y=0
    for part in o:
        for k,r in enumerate(part):
            a=x=y=0
            for p,q in edges(r):
                t=p[0]*q[1]-q[0]*p[1]; a+=t; x+=(p[0]+q[0])*t; y+=(p[1]+q[1])*t
            s=(a>0)-(a<0)
            if k: s=-s
            A+=s*a; X+=s*x; Y+=s*y
    if A<=0: return None
    return nearest(F(X,3*A*10**6)),nearest(F(Y,3*A*10**6))
def scales(lat9):
    f=lat9/1e9*math.pi/180; fl=1/298.257223563; e2=fl*(2-fl); w=1-e2*math.sin(f)**2; k=math.pi/180*6378137000
    return math.floor(k*math.cos(f)/math.sqrt(w)+.5),math.floor(k*(1-e2)/(w*math.sqrt(w))+.5)
def near(p,a,b,kx,ky,g):
    P=((p[0]-a[0])*kx,(p[1]-a[1])*ky); D=((b[0]-a[0])*kx,(b[1]-a[1])*ky)
    L=D[0]**2+D[1]**2; t=F(0) if L==0 else max(F(0),min(F(1),F(P[0]*D[0]+P[1]*D[1])/L))
    return (P[0]-t*D[0])**2+(P[1]-t*D[1])**2<=F(g*U)**2
def cuts(a,b,w,s,e,n):
    lo,hi=F(0),F(1); strict=False
    # open box: need an open interval of t, intersected with closed 0..1
    los=[F(-1)];his=[F(2)]
    for p,d,l,h in((a[0],b[0]-a[0],w,e),(a[1],b[1]-a[1],s,n)):
        if d==0:
            if not l<p<h: return False
        else:
            u,v=F(l-p,d),F(h-p,d); los.append(min(u,v)); his.append(max(u,v))
    l,h=max(los),min(his)
    return l<h and l<1 and h>0
def answer(grow,small,take,o,maps):
    ok=lambda v,a,b:a<=v<=b
    if not(ok(grow,0,10**6) and ok(small,0,10**17) and take in(0,1)): return '11'
    if any(len({len(r) for r in m[4]})>1 for m in maps): return '12'
    cs=[c for p in o for r in p for c in r]
    if any(not(ok(x,-180*U,180*U) and ok(y,-60*U,60*U)) for x,y in cs+[m[:2] for m in maps]): return '13'
    if any(not ok(v,1,U) for m in maps for v in m[2:4]): return '13'
    if any(v is not None and abs(v)>U for m in maps for r in m[4] for v in r): return '13'
    c=centre(o)
    if c is None or abs(c[0])>180*10**9 or abs(c[1])>60*10**9: return '14'
    if max(x for x,_ in cs)-min(x for x,_ in cs)>2*U or max(y for _,y in cs)-min(y for _,y in cs)>2*U: return '14'
    kx,ky=scales(c[1]); ar=area(o)*kx*ky/100/U**2
    g=grow if ar<small else 0
    es=[e for p in o for r in p for e in edges(r)]
    out=[0]
    for x0,y0,dx,dy,rows in maps:
        n=0; vs=[]
        for r,row in enumerate(rows):
            for k,v in enumerate(row):
                q=(x0+k*dx+F(dx,2),y0-r*dy-F(dy,2))
                t=isin(q,o)
                if not t:
                    if take: t=any(cuts(a,b,x0+k*dx,y0-(r+1)*dy,x0+(k+1)*dx,y0-r*dy) for a,b in es)
                    elif g>0: t=any(near(q,a,b,kx,ky,g) for a,b in es)
                if t:
                    n+=1
                    if v is not None: vs.append(v)
        out+=[max(vs) if vs else 'M',n,len(vs)]
    return ' '.join(map(str,out+[nearest(ar),g,*c,kx,ky]))
def line(grow,small,take,o,maps):
    l=[5,grow,small,take,len(o)]
    for p in o:
        l.append(len(p))
        for r in p:
            l.append(len(r)); l+=[z for c in r for z in c]
    for x0,y0,dx,dy,rows in maps:
        l+=[x0,y0,dx,dy,len(rows)]
        for r in rows: l.append(len(r)); l+=['M' if v is None else v for v in r]
    return ' '.join(map(str,l))
