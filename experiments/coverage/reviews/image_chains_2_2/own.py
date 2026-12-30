"""Section 2 of rule_10.md from its words, with fractions. Written before model.py and made_up.py were read. ask(words) -> answer words. words: int or None."""
import datetime as D
from fractions import Fraction as F
from math import isqrt
DAY=86400000; H12=12*3600*1000
NAMES='MSAVI NDMI NDVI NDWI SAVI NDBI NDIIB7 Albedo LST Rainf_tavg RootMoist_inst SoilMoi0_10cm_inst CanopInt_inst AvgSurfT_inst Qair_f_inst Wind_f_inst Psurf_f_inst SoilTMP0_10cm_inst Qsb_acc Swnet_tavg Lwnet_tavg Qg_tavg Qh_tavg Qle_tavg SWdown_f_tavg Tair_f_inst'.split()
def near(v): v=F(v)+F(1,2); return v.numerator//v.denominator
LAST=84005
def dn(y,m): y+= (m-1)//12; m=(m-1)%12+1; return (D.date(y,m,1)-D.date(1970,1,1)).days if y<=9999 else 10**9
def windows(way,a,b,c,d,e):
    rng=lambda x:x is not None and 0<=x<=LAST
    if way==0:
        return [(a,b)] if rng(a) and rng(b) and a<=b else 11
    if way==1:
        if not(1970<=a<=2199 and 1<=b<=12): return 11
        if c>=1 and dn(a,b+min(c,4000))>LAST: return 11
        if not 1<=c<=1000: return 13
        return [(dn(a,b+k),dn(a,b+k+1)) for k in range(c)]
    if way==2:
        if not 1970<=a<=2199 or dn(a+1,7)>LAST: return 11
        return [(dn(a,7),dn(a+1,7))]
    if way==3:
        if not(rng(a) and rng(b) and a<=b and 1<=c<=366 and 1<=d<=366): return 11
        n=(b-a)//c+1; w=[]; 
        for k in range(n):
            f=a+k*c; t=f+d
            if e==0: t=min(t,b)
            if e==2 and t>b: continue
            if t>LAST: return 11
            w.append((f,t))
        return w if n<=1000 else 13
def tree_text(s):
    """nodes or None. A strict reading."""
    if not s.endswith('\n'): return None
    ls=s[:-1].split('\n'); pos=0; nodes=[]
    dig=lambda x:x!='' and all(c in '0123456789' for c in x)
    def unused(x,neg=False):
        if neg and x[:1]=='-': x=x[1:]
        return x.count('.')<=1 and dig(x.replace('.','',1))
    def num(x,k):
        n=x[:1]=='-'; x=x[1:] if n else x
        p=x.split('.')
        if len(p)>2 or not all(dig(q) for q in p) or (len(p)==2 and len(p[1])>k): return None
        v=int(p[0])*10**k+(int(p[1].ljust(k,'0')) if len(p)==2 else 0); return -v if n else v
    def line(i,depth,k,op,q):
        w=ls[i][2*depth:]; 
        if ls[i][:2*depth]!=' '*(2*depth): return None
        w=w.split(' ')
        if w[0]!=f'{k})': return None
        if op is None:
            if len(w)<2 or w[1]!='root': return None
            r=w[2:]
        else:
            if len(w)<4 or w[2]!=op or w[1] not in NAMES or num(w[3],9) is None: return None
            if q is not None and (w[1],w[3])!=q: return None
            q=(w[1],w[3]); r=w[4:]
        star=r[-1:]==['*']; r=r[:-1] if star else r
        if op is None and (len(r)!=4 or r[3][:1]!='(' or r[3][-1:]!=')' or not unused(r[3][1:-1])): return None
        if len(r)!=(4 if op is None else 3) or not(unused(r[0]) and unused(r[1])): return None
        if star:
            v=num(r[2],6)
            if v is None: return None
            return ('leaf',v,q)
        return ('split',None,q) if unused(r[2],True) else None
    import sys; sys.setrecursionlimit(10**6)
    def go(k,depth,op,q):
        nonlocal pos
        if pos>=len(ls): raise ValueError
        g=line(pos,depth,k,op,q)
        if g is None: raise ValueError
        pos+=1; me=len(nodes); nodes.append(None)
        if g[0]=='leaf': nodes[me]=(0,g[1])
        else:
            y=len(nodes); qq=go(2*k,depth+1,'<=',None); n=len(nodes); go(2*k+1,depth+1,'>',qq)
            nodes[me]=(1,NAMES.index(qq[0]),num(qq[1],9),y,n)
        return g[2]
    try: go(1,0,None,None)
    except ValueError: return None
    return nodes if pos==len(ls) else None
def tree_ok(n):
    if n is None or not 1<=len(n)<=100000: return False
    named=[0]*len(n)
    for i,x in enumerate(n):
        if x[0]==0:
            if not -10**9<=x[1]<=10**9: return False
        else:
            if not(0<=x[1]<=25 and abs(x[2])<=10**18): return False
            for c in x[3:]:
                if not i<c<len(n): return False
                named[c]+=1
    return named[0]==0 and all(c==1 for c in named[1:])
class No(Exception): pass
def parse(l):
    p=0
    def one(miss=False):
        nonlocal p
        if p>=len(l): raise No
        v=l[p]; p+=1
        if v is None and not miss: raise No
        return v
    def lots(n,miss=False):
        if n<0 or n>len(l)-p: raise No
        return [one(miss) for _ in range(n)]
    way=one(); w5=lots(5)
    if way not in(0,1,2,3) or (way==3 and w5[4] not in(0,1,2)): raise No
    if any(w5[{0:2,1:3,2:1,3:5}[way]:]): raise No
    right,up,short,a,b,side=lots(6)
    if short not in(0,1): raise No
    ns=one(); 
    if ns<0: raise No
    sc=[]
    for _ in range(ns): sc.append((one(),lots(8,True)))
    nw=one()
    if nw<0: raise No
    we=[]
    for _ in range(nw):
        t=one(); we.append((t,lots(68*side*side,True)))
    nt=one()
    if nt<0: raise No
    tr=[]
    for _ in range(nt):
        n=one()
        if n==-1:
            c=lots(one()); 
            if not all(0<=x<=255 for x in c): raise No
            tr.append(tree_text(''.join(map(chr,c))))
        else:
            if n<0: raise No
            t=[]
            for _ in range(n):
                k=one()
                if k==0: t.append((0,one()))
                elif k==1: t.append((1,*lots(4)))
                else: raise No
            tr.append(t)
    if p!=len(l): raise No
    return way,w5,right,up,short,a,b,side,sc,we,tr
def quantity(ims,k,right,up,short,side):
    B=10**9; tot=F(0); wt=0
    for c,w in enumerate([(B-right)*(B-up),right*(B-up),(B-right)*up,right*up]):
        if w==0: continue
        ms=[]
        for j in range(side*side):
            v=[im[68*j+4*k+c] for im in ims]; v=[x for x in v if x is not None]
            if v: ms.append(F(sum(v),len(v)))
        if ms: tot+=w*sum(ms)/len(ms); wt+=w
        elif short==0: return None
    return tot/wt/B if wt else None
def value(q,s):
    way,w5,right,up,short,a,b,side,sc,we,tr=q; t0,v=s
    if None in v: return None
    ims=[w for t,w in we if t0-H12<=t<t0+H12]
    if not ims: return None
    qs=[quantity(ims,k,right,up,short,side) for k in range(17)]
    if None in qs: return None
    b1,b2,b3,b4,b5,b6,b7,T=v; r=lambda u,w:F(u-w,u+w) if u+w else F(0)
    f=[None,r(b5,b6),r(b5,b4),r(b3,b5),F(3,2)*(b5-b4)/(b5+b4+F(1,2)),r(b6,b5),r(b5,b7),(F(356,1000)*b1+F(130,1000)*b2+F(373,1000)*b3+F(85,1000)*b4+F(72,1000)*b5-F(18,1000))/F(1016,1000),F(341802,10**8)*T+149]+qs
    def most(k,L):
        L=F(L,10**9)
        if k: return f[k]<=L
        z=2*b5+1-2*L; return z<=0 or z*z<=(2*b5+1)**2-8*(b5-b4)
    tot=0
    for n in tr:
        i=0
        while n[i][0]: i=n[i][3] if most(n[i][1],n[i][2]) else n[i][4]
        tot+=n[i][1]
    return F(tot,len(tr))
def ask(l):
    try: q=parse(l)
    except No: return [2]
    way,w5,right,up,short,a,b,side,sc,we,tr=q; W=windows(way,*w5)
    if W==11: return [11]
    if W==13 or len(sc)>400 or len(we)>5000 or not 1<=side<=4: return [13]
    if any(x is not None and not 0<=x<=65535 for _,v in sc for x in v): return [14]
    tm=lambda t:0<=t<=10**13
    if not all(tm(t) for t,_ in sc+we) or any(we[i+1][0]<=we[i][0] for i in range(len(we)-1)): return [15]
    if any(x is not None and abs(x)>10**18 for _,w in we for x in w): return [16]
    if not(0<=right<=10**9 and 0<=up<=10**9): return [17]
    if not 1<=len(tr)<=1000 or not all(map(tree_ok,tr)): return [18]
    if not(1<=a<=10**9 and 1<=b<=10**9): return [19]
    out=[0]; vals=[(t,value(q,(t,v))) for t,v in sc]
    for f,t in W:
        x=[v for u,v in vals if f*DAY<=u<t*DAY]; y=[v for v in x if v is not None]
        if y: out+=[near(sum(y)/len(y)*a/b),0]
        else: out+=[None,2 if x else 1]
        out+=[len(x),len(y)]
    return out
