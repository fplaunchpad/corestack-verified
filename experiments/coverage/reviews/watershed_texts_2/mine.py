"""A second reviewer's own answers, from the rule, by other formulas. ans(line) -> list of values (None for M)."""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from math import isqrt, floor
import random
getcontext().prec=230
def chud(d=220):
    # Chudnovsky
    k,a,s,b=0,10**(d+20),0,0
    C3=640320**3//24; a_=a; asum=a; bsum=0; k=1
    while True:
        a_=-a_*(6*k-5)*(2*k-1)*(6*k-1)//(k**3*C3)
        if a_==0: break
        asum+=a_; bsum+=k*a_; k+=1
    return D((426880*isqrt(10005*10**(2*(d+20)))*10**(d+20))//(13591409*asum+545140134*bsum))/D(10)**(d+20)
PI=chud()
def rnd(x): return floor(F(x)+F(1,2))
OPS=[None,lambda x,y:x==y,lambda x,y:x!=y,lambda x,y:x>y,lambda x,y:x<y,lambda x,y:x>=y,lambda x,y:x<=y]
A14=10**14
class Bad(Exception): pass
def tok(s):
    out=[]
    for w in s.split():
        if w=='M': out.append('M')
        else:
            try:
                if not w.lstrip('-').isdigit() or w.count('-')>1: raise ValueError
                out.append(int(w))
            except ValueError: out.append('?')
    return out
isn=lambda w:isinstance(w,int)
def arg(w,lo,hi):
    if not(isn(w) and lo<=w<=hi): raise Bad(11)
def fmt(c):
    if not c: raise Bad(2)
def size(c):
    if not c: raise Bad(12)
def cell(v,r,lo,hi):
    if not isn(r) or not 0<=r<=5: raise Bad(13)
    if v=='M':
        if r==0: raise Bad(13)
        return (None,r)
    if not isn(v) or r!=0 or not lo<=v<=hi: raise Bad(13)
    return (v,0)
def cells(l,lo,hi): return [cell(l[i],l[i+1],lo,hi) for i in range(0,len(l),2)]
def fig(names,f):
    for c in names:
        if c[1]: return (None,c[1])
    v=f()
    return (None,5) if v is None else (v,0)
def gapfig(gaps,l,f):
    if not l: return (None,5)
    kn=[c for c in l if not c[1]]
    if len(kn)<len(l) and (gaps==0 or not kn): return (None,next(c[1] for c in l if c[1]))
    v=f(kn); return (None,5) if v is None else (v,0)
def flat(*fs): return [x for f in fs for x in f]
def s3(t):
    fmt(len(t)>=9 and isn(t[7]) and isn(t[8]) and t[7] in(0,1) and t[8]>=0 and (t[7] or not t[8]) and len(t)==9+2*t[8])
    _,op,lim,c,d,edge,gaps,there,n=t[:9]
    arg(op,1,6);arg(lim,-A14,A14);arg(d,1,1000);arg(c,0,d);arg(edge,0,1);arg(gaps,0,1);size(n<=10**7)
    m=cells(t[9:],-A14,A14)
    if not there: return flat(*[(None,1)]*5)
    h=sum(OPS[op](v,lim) for v,r in m if not r); k=sum(not r for v,r in m)
    e=lambda kn:int(F(h,k)>=F(c,d) if edge==0 else F(h,k)>F(c,d))
    return flat((n,0),(k,0),(h,0),gapfig(gaps,m,lambda kn:rnd(F(10**6*h,k))),gapfig(gaps,m,e))
def compact(p,a):
    x=D(10*p)/(2*(PI*a).sqrt())+D('0.5'); return int(x)
def s4(t):
    fmt(len(t)==5); p,a=cell(t[1],t[2],0,10**10),cell(t[3],t[4],0,A14)
    return flat(fig([p,a],lambda:compact(p[0],a[0]) if a[0] else None))
def s5(t):
    fmt(len(t)==10); arg(t[1],0,1)
    c=[cell(t[2+2*i],t[3+2*i],-l*10**9,l*10**9) for i,l in enumerate((180,90,180,90))]
    def f():
        ew=(c[2][0]>c[0][0])-(c[2][0]<c[0][0]); ns=(c[3][0]>c[1][0])-(c[3][0]<c[1][0])
        if t[1]==0 and not(ew and ns): return 0
        return {(1,0):1,(1,1):2,(0,1):3,(-1,1):4,(-1,0):5,(-1,-1):6,(0,-1):7,(1,-1):8,(0,0):0}[ns,ew]
    return flat(fig(c,f))
def s6(t):
    fmt(len(t)>=5 and isn(t[3]) and isn(t[4]) and t[3] in(0,1) and t[4]>=0 and (t[3] or not t[4]) and len(t)==5+2*t[4])
    arg(t[1],0,A14);arg(t[2],0,10**6);size(t[4]<=10**6); m=cells(t[5:],0,A14)
    if not t[3]: return flat(*[(None,1)]*4)
    L=sorted((-v,i+1) for i,(v,r) in enumerate(m) if not r and v>=t[1]); top=t[2]
    cut=int(0<top<len(L) and L[top-1][0]==L[top][0])
    return flat((len(m),0),(len(L),0),(sum(r>0 for v,r in m),0),(cut,0))+[i for _,i in L[:top]]
def div(a,b):
    s,q=sum(a),sum(b); P=[D(x)/s for x in a]; Q=[D(x)/q for x in b]
    H=lambda l:-sum((x*x.ln() for x in l if x>0),D(0))
    return H([(x+y)/2 for x,y in zip(P,Q)])-(H(P)+H(Q))/2
def s7(t):
    fmt(len(t)>=5 and isn(t[3]) and isn(t[4]) and t[3]>=0 and t[4]>=0 and len(t)==5+2*(t[3]+t[4]))
    arg(t[1],0,1);arg(t[2],0,1000);size(t[3]==5 and t[4]==5); m=cells(t[5:],0,10**6); a,b=m[:5],m[5:]
    def f():
        x,y=[v for v,_ in a],[v for v,_ in b]
        if not sum(x) or not sum(y): return None
        if t[2]==0: return int([F(v,sum(x)) for v in x]!=[F(v,sum(y)) for v in y])
        T=D(t[2])/1000; T=T*T if t[1]==0 else T; d=div(x,y); assert abs(d-T)>D(10)**-150; return int(d>T)
    out=flat(fig(m,f))
    for l in(a,b):
        def g(j):
            x=[v for v,_ in l]
            if not sum(x): return None
            o=sorted(range(5),key=lambda i:-x[i]); return [o[0]+1,o[1]+1,x.count(max(x))][j]
        for j in range(3): out+=fig(l,lambda:g(j))
    return out
def s8(t):
    fmt(len(t)>=6 and isn(t[3]) and t[3]>=0 and len(t)==6+2*t[3]); arg(t[1],1,6);arg(t[2],0,10**16);size(1<=t[3]<=100)
    w,*p=cells(t[4:],0,A14); s=lambda:sum(v for v,_ in p); T=w[0]; rest=lambda:max(0,T-s()); sh=lambda x:rnd(F(10**6*x,T)) if T else None
    return flat(fig(p,s),fig(p,lambda:int(OPS[t[1]](s(),t[2]))),fig(p+[w],rest),fig(p+[w],lambda:int(s()>T)),*[fig([x,w],lambda x=x:sh(x[0])) for x in p],fig(p+[w],lambda:sh(s())),fig(p+[w],lambda:sh(rest())))
def s9(t):
    fmt(len(t)>=8 and isn(t[7]) and t[7]>=0 and len(t)==8+8*t[7])
    _,weeks,edge,gaps,lim,ratio,on,n=t[:8]
    arg(weeks,0,100);arg(edge,0,1);arg(gaps,0,1);arg(lim,0,A14);arg(ratio,0,1);arg(on,0,1);size(n<=200)
    Y=[]
    for i in range(n):
        z=t[8+8*i:16+8*i]; Y.append(cells(z[:4],0,100)+cells(z[4:],-A14,A14))
    wm=next((c[1] for y in Y for c in y[:2] if c[1]),0)
    G=[[],[],[]]
    for y in Y:
        if y[0][1] or y[1][1]: G[2].append(y)
        else:
            s=y[0][0]+y[1][0]; G[0 if s>weeks or (s==weeks and edge==0) else 1].append(y)
    def fg(g,cols,f):
        us=[y for y in g if all(not y[c][1] for c in cols)]
        if gaps==0 and wm: return (None,wm),len(us)
        if len(us)<len(g) and (gaps==0 or not us): return (None,next(y[c][1] for y in g for c in cols if y[c][1])),len(us)
        if not us: return (None,5),0
        v=f(us); return ((None,5) if v is None else (v,0)),len(us)
    S=lambda us,c:sum(y[c][0] for y in us)
    sg=lambda x:(x>0)-(x<0)
    def part(us):
        if ratio==0: return F(S(us,3),S(us,2)) if S(us,2)>0 else None
        r=[F(y[3][0],y[2][0]) for y in us if y[2][0]>0]; return sum(r)/len(r) if r else None
    res=[]; E=[]
    for g in G[:2]:
        fs=[fg(g,[2],lambda u:F(S(u,2),len(u))),fg(g,[2],lambda u:sg(S(u,2))),fg(g,[3],lambda u:F(S(u,3),len(u))),fg(g,[2,3],part),fg(g,[2,3],lambda u:F(S(u,2)-S(u,3),S(u,2)) if S(u,2)>0 else None),fg(g,[2,3],lambda u:F(S(u,2)-S(u,3),len(u)))]
        E.append(fs); res.append(len(g))
        for i,(c,k) in enumerate(fs[:5]):
            m=10**6 if i>2 else 1; res+=[None if c[0] is None else (c[0] if i==1 else rnd(c[0]*m)),c[1],k]
    a,b=E[0][0][0],E[1][0][0]; e=lambda:b[0]-a[0]; j=4 if on==0 else 5; h=[E[0][j][0],E[1][j][0]]
    return [len(G[2])]+res+flat(fig([a,b],lambda:rnd(e())),fig([a,b],lambda:int(e()>lim)),fig([a,b],lambda:rnd(10**6*e()/b[0]) if b[0]>0 else None),fig(h,lambda:sg(h[0][0]-h[1][0])))
def s10(t):
    fmt(len(t)==11);arg(t[1],0,1);arg(t[2],0,1)
    b,tr,aq,st=cell(t[3],t[4],-A14,A14),cell(t[5],t[6],-1,1),cell(t[7],t[8],0,1),cell(t[9],t[10],0,4)
    def f():
        x=b[0] or (1 if t[1]==0 else 0); y=tr[0] or (-1 if t[2]==0 else 0)
        return 5-3*((x>0)-(x<0))-y
    ex=fig([aq],lambda:0) if aq[1] or aq[0]==0 else fig([st],lambda:[1,2,3,4,None][st[0]])
    return flat(fig([b,tr],f),ex)
def s11(t):
    fmt(len(t)>=8 and all(isn(x) and x>=0 for x in t[4:8])); _,w,fi,yr,W,Fc,Y,S=t[:8]
    C=W*Fc*Y; fmt(8+2*C<=len(t)); i=8+2*C; sums=[]
    fmt(S<=len(t))
    for _ in range(S):
        fmt(i<len(t) and isn(t[i]) and t[i]>=0 and i+1+t[i]<=len(t)); sums.append(t[i+1:i+1+t[i]]); i+=1+t[i]
    fmt(i==len(t))
    arg(w,1,W);arg(fi,0,1);arg(yr,0,1)
    for s in sums:
        for x in s: arg(x,1,Fc)
        if len(set(s))<len(s): raise Bad(11)
    size(W<=10**5 and 1<=Fc<=20 and 1<=Y<=100 and S<=20 and all(sums))
    c=cells(t[8:8+2*C],-A14,A14); at=lambda f,y,v:c[((f-1)*Y+y-1)*W+v-1]
    fil=lambda f,y:any(at(f,y,v)[1]==0 and (fi or at(f,y,v)[0]) for v in range(1,W+1))
    com=max([y for y in range(1,Y+1) if all(fil(f,y) for f in range(1,Fc+1))],default=0)
    out=[];figs={}
    for f in range(1,Fc+1):
        y=com if yr else max([y for y in range(1,Y+1) if fil(f,y)],default=0)
        g=at(f,y,w) if y else (None,1 if all(at(f,q,v)[1]==1 for q in range(1,Y+1) for v in range(1,W+1)) else 5)
        figs[f]=g; out+=[y,*g]
    for s in sums: out+=fig([figs[x] for x in s],lambda:sum(figs[x][0] for x in s))
    return out
T300=10**300
def s12(t):
    if t[0]==120:
        fmt(len(t)>=3); ha=10**8
        pub=[(1,[(1,2,0,1),(2,1,-1,1)]),(1,[(3,5,2,1),(4,5,2,1)]),(1,[(5,4,30,100),(6,1,-1,1)]),(1,[(7,3,30*ha,1),(8,3,30*ha,1)]),(1,[(9,3,50*ha,1)]),(1,[(10,5,1,1)]),(0,[(11,3,17,1),(12,3,33,1)]),(0,[(13,4,100,1)])]
        t=[12,t[1],t[2],13,8]+[0]*10+[1,1,0]+[x for c,l in pub for x in [c,len(l)]+[z for q in l for z in q]]+t[3:]
    fmt(len(t)>=5 and all(isn(x) and x>=0 for x in t[2:5])); _,unk,W,Fn,P=t[:5]
    i=5
    def take(n):
        nonlocal i
        fmt(n<=len(t)-i); r=t[i:i+n]; i+=n; return r
    kinds=take(Fn); fmt(all(k in(0,1) and isn(k) for k in kinds)); tab=[]
    fmt(P<=len(t))
    for _ in range(P):
        c,n=take(2); fmt(isn(n) and n>=0); tab.append((c,[take(4) for _ in range(n)] if n<=len(t) else fmt(0)))
    ws=[]
    fmt(W<=len(t) or Fn==0)
    if Fn==0: fmt(i==len(t))
    for _ in range(W if Fn else 0):
        r=[]
        for k in kinds:
            if k==0: r.append(('o',take(3)))
            else:
                a,b=take(2); fmt(a in(0,1) and isn(a))
                if a==0: r.append(('x',b))
                else: fmt(isn(b) and 0<=b<=len(t)); r.append(('l',[take(3) for _ in range(b)]))
        ws.append(r)
    fmt(i==len(t)); arg(unk,0,1)
    for c,l in tab:
        arg(c,0,1)
        for f,o,a,b in l: arg(f,1,Fn);arg(o,1,6);arg(a,-T300,T300);arg(b,1,T300)
    size(W<=10**5 and 1<=Fn<=1000 and P<=100 and all(1<=len(l)<=20 for c,l in tab) and all(k!='l' or len(v)<=10**4 for r in ws for k,v in r))
    def val(v):
        a,b,r=v
        if not isn(r) or not 0<=r<=5: raise Bad(13)
        if a=='M' and b=='M' and r: return (None,r)
        if isn(a) and isn(b) and r==0 and -T300<=a<=T300 and 1<=b<=T300: return (F(a,b),0)
        raise Bad(13)
    R=[]
    for r in ws:
        q=[]
        for k,v in r:
            if k=='o': q.append([val(v)])
            elif k=='l': q.append([val(x) for x in v])
            else:
                if not isn(v) or not 1<=v<=5: raise Bad(13)
                q.append([(None,v)])
        R.append(q)
    out=[]
    for q in R:
        inten=op=0
        for c,l in tab:
            st=[]
            for f,o,a,b in l:
                L=F(a,b)
                if any(v is not None and OPS[o](v,L) for v,_ in q[f-1]): st.append((1,0))
                else:
                    u=next((r for v,r in q[f-1] if r),0); st.append((None,u) if u and unk==0 else (0,0))
            s=(0,0) if (0,0) in st else next((x for x in st if x[1]),(1,0))
            out+=[*s,st.count((1,0))]; inten+=c*(s==(1,0)); op+=c*(s[1]>0)
        out+=[inten,op]
    return out
SEC={3:s3,4:s4,5:s5,6:s6,7:s7,8:s8,9:s9,10:s10,11:s11,12:s12,120:s12}
def ans(line):
    t=tok(line)
    if not t or not isn(t[0]) or t[0] not in SEC: return [2]
    try: return [0]+SEC[t[0]](t)
    except Bad as e: return [e.args[0]]
def text(l): return ' '.join('M' if v is None else str(int(v)) for v in l)
