"""A third reading of rule_5.md, by the reviewer, from its words alone. ans(words) -> words. Tanh with intervals of Decimal."""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext
from math import isqrt
def nearest(v): v=v+F(1,2); return v.numerator//v.denominator
class No(Exception): pass
def parse(w):
    w=list(w); i=0
    def val():
        nonlocal i
        if i>=len(w): raise No
        i+=1; return w[i-1]
    def num():
        v=val()
        if v is None: raise No
        return v
    def pick(n):
        v=num()
        if v not in n: raise No
        return v
    def cnt():
        v=num()
        if v<0 or v>len(w): raise No
        return v
    def tests():
        o=[]
        for _ in range(cnt()): v=val(); m=num(); o.append((v,m,[num() for _ in range(cnt())]))
        return o
    def band():
        x=val(); l=[]
        for _ in range(cnt()): l.append((pick((0,1)),num(),num(),num()))
        return x,l,([num(),num(),num()] if pick((0,1)) else None)
    k=pick((1,2,3,4)); q={'k':k,'t':[],'b':[],'w':[],'ab':None}
    if k==1: q['t']=tests()
    if k==2: q['ab']=(num(),num()); q['b']=[band()]
    if k==3: q['kind']=pick((1,2,3,4)); q['below']=pick((0,1)); q['zero']=pick((0,1)); q['ab']=(num(),num()); q['t']=tests(); q['b']=[band(),band()]
    if k==4:
        q['below']=pick((0,1)); q['ab']=(num(),num()); q['po']=(num(),num()); q['t']=tests()
        for _ in range(cnt()): q['w'].append(num()); q['b'].append(band())
    if i!=len(w): raise No
    return q
E9,E12=10**9,10**12
def refuse(q):
    bad=set(); r=lambda v,a,b: v<a or v>b
    if len(q['t'])>4 or (q['k']==4 and not 1<=len(q['b'])<=8): bad.add(11)
    for v,m,a in q['t']:
        if not 1<=len(a)<=16: bad.add(11)
        for z in ([] if v is None else [v])+[m]+a:
            if r(z,0,65535): bad.add(12)
    for x,l,n in q['b']:
        if len(l)>3: bad.add(11)
        if x is not None and r(x,-E9,E9): bad.add(13)
        for _,m,c,d in l:
            if r(m,1,E9) or r(c,-E12,E12) or r(d,1,E9): bad.add(14)
        if n and (r(n[0],-E12,E12) or r(n[1],-E12,E12) or r(n[2],1,E9) or n[0]>n[1]): bad.add(15)
    for w in q['w']:
        if r(w,-E9,E9): bad.add(16)
    if 'po' in q and (r(q['po'][0],-E12,E12) or r(q['po'][1],1,E9)): bad.add(16)
    if q['ab'] and any(r(z,1,E9) for z in q['ab']): bad.add(17)
    return min(bad) if bad else 0
def tanhk(x,a,b,prec=60):
    """(k, distance of tanh(x) a/b from the closest k+1/2)"""
    while True:
        with localcontext() as c:
            c.prec=prec
            if x>10*prec: lo,hi=1-D(10)**(-prec),D(1)
            else:
                t=1-2/((2*D(x.numerator)/D(x.denominator)).exp()+1); e=D(10)**(8-prec); lo,hi=t-e,min(D(1),t+e)
        lo,hi=F(lo)*F(a,b),F(hi)*F(a,b); k0=nearest(lo); k1=-((-(hi+F(1,2))).numerator//(hi+F(1,2)).denominator)-1
        if x==0: return 0,F(1,2)
        if k0>=k1: h=min(abs(lo-k0-F(1,2)),abs(lo-k0+F(1,2))); return k0,h
        prec*=2
        if prec>4000: raise SystemExit('undecided')
def ans(w):
    try: q=parse(w)
    except No: return [2]
    n=refuse(q)
    if n: return [n]
    P=[None if v is None else v&m for v,m,_ in q['t']]; why=1 if None in P else 2 if any(p not in a for p,(_,_,a) in zip(P,q['t'])) else 0
    if q['k']==1: return [0,why]+P
    if why: return [0,None,why]
    Y=[]; bad=set()
    for x,l,n in q['b']:
        if x is None: bad.add(3); continue
        y=F(x)
        for back,m,c,d in l: y=F(d*y-c)/m if back else F(m*y+c)/d
        if n and (y*n[2]<n[0] or y*n[2]>n[1]): bad.add(4)
        if q['k']>2 and not q['below'] and y<0: bad.add(5)
        Y.append(y)
    if bad: return [0,None,min(bad)]
    a,b=q['ab']; s=F(a,b)
    if q['k']==2: return [0,nearest(Y[0]*s),0]
    if q['k']==4: return [0,nearest((sum(w*y for w,y in zip(q['w'],Y))+q['po'][0])/q['po'][1]*s),0]
    p,r=Y; K=q['kind']
    if K==3:
        S=(2*p+1)**2-8*(p-r)
        if S<0: return [0,None,7]
        # largest k with v s >= k - 1/2; the root bracketed by whole roots until it decides
        z=1
        while True:
            u=isqrt((S*z*z).numerator//(S*z*z).denominator); lo,hi=F(u,z),F(u+1,z)
            if F(u,z)**2==S: hi=lo
            k0,k1=nearest((2*p+1-hi)/2*s),nearest((2*p+1-lo)/2*s)
            if k0==k1: return [0,k0,0]
            T=2*p+1-(2*k1-1)/s
            if k1==k0+1: return [0,k1 if T>=0 and T*T>=S else k0,0]
            z*=1000
    u=p+r+(F(1,2) if K==2 else 0)
    if u==0: return [0,0 if q['zero'] else None,6]
    v=(p-r)/u
    if K==1: return [0,nearest(v*s),0]
    if K==2: return [0,nearest(v*F(3,2)*s),0]
    k,h=tanhk(v*v,a,b); return [0,k,0,h] if h<F(1,10**30) else [0,k,0]
