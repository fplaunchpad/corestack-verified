"""Reviewer's program for sections 2, 3, 4 and 9 from the words of the rule. Cells are (value, why)."""
from fractions import Fraction as F
from math import floor
A14=10**14
R=lambda x: floor(F(x)+F(1,2))
M=lambda w:(None,w)
def total(xs,gaps):
    if not xs: return M(5)
    k=[x for x in xs if x[1]==0]
    if gaps==0:
        for x in xs:
            if x[1]: return M(x[1])
    elif not k: return M(xs[0][1])
    return (sum(F(x[0]) for x in k),0)
def why(p): return p[0][1] or p[1][1]
def used(ps): return [(p[0][0],p[1][0]) for p in ps if not why(p)]
def lack(ps,gaps):
    if not ps: return 5
    if gaps==0:
        for p in ps:
            if why(p): return why(p)
    elif not used(ps): return why(ps[0])
    return 0
def total2(ps,gaps):
    w=lack(ps,gaps); return M(w) if w else (sum(F(x)*y for x,y in used(ps)),0)
def mean(ps,gaps):
    w=lack(ps,gaps)
    if w: return M(w)
    u=used(ps); s=sum(y for _,y in u)
    return M(5) if s==0 else (sum(F(x)*y for x,y in u)/s,0)
def ratios(ps,gaps):
    w=lack(ps,gaps)
    if w: return M(w)
    u=[F(x,y) for x,y in used(ps) if y>0]
    return M(5) if not u else (sum(u)/len(u),0)
def trend(xs,gaps,crit):
    k=[x[0] for x in xs if not x[1]]
    if not xs: return M(5)
    if gaps==0:
        for x in xs:
            if x[1]: return M(x[1])
    elif not k: return M(xs[0][1])
    n=len(k)
    if n<5: return M(5)
    S=sum((k[j]>k[i])-(k[j]<k[i]) for i in range(n) for j in range(i+1,n))
    V=n*(n-1)*(2*n+5)-sum((k.count(v)-1)*(2*k.count(v)+5) for v in k)
    if S==0 or 18*(abs(S)-1)**2*10**8<=crit*V: return (0,0)
    return (1 if S>0 else -1,0)
def test(c,f): return M(c[1]) if c[1] else (int(f(c[0])),0)
def out(cells):
    r=[]
    for c in cells: r += ['M',str(c[1])] if c[1] else [str(R(c[0])),'0']
    return r
def okcell(c,hi): return 0<=c[1]<=5 and ((c[0] is None)==(c[1]!=0)) and (c[0] is None or 0<=c[0]<=hi)
def s2(a,sheds):
    g,ab,si=a
    if any(v not in(0,1) for v in a): return ['11']
    if not 1<=len(sheds)<=100000: return ['12']
    for w in sheds:
        if not okcell(w[0],A14) or not all(okcell(c,10**6) for c in w[1:]): return ['13']
    rd=lambda c:(0,0) if ab==1 and c[1]==2 else c
    T=[(w[0],[rd(c) for c in w[1:]]) for w in sheds]
    fs=[total(s[3:7],0) for _,s in T]
    fp=[total([s[10],s[12],s[13]] if si==1 else s[10:14],0) for _,s in T]
    cols=[[s[0] for _,s in T],[s[1] for _,s in T],[s[2] for _,s in T],fs,[s[7] for _,s in T],[s[8] for _,s in T],[s[9] for _,s in T],fp]
    ps=[list(zip(c,[ar for ar,_ in T])) for c in cols]
    r=['0']+out([mean(p,g) for p in ps])+[str(len(used(p))) for p in ps]
    for x,y in zip(fs,fp): r+=out([x,y])
    return r
def s3(a,sheds):
    g,un,weeks,edge,later,often,spell,among=a
    if any(v not in(0,1) for v in (g,un,edge,later,among)) or not 0<=weeks<=100 or not 0<=often<=100 or not 0<=spell<=A14: return ['11']
    Y=len(sheds[0][1]) if sheds else 0
    if not 1<=len(sheds)<=100000 or not 1<=Y<=100: return ['12']
    for ar,ys in sheds:
        if not okcell(ar,A14) or any(not okcell(m,100) or not okcell(s,100) or not okcell(d,A14) for m,s,d in ys): return ['13']
    B=[];N=[];tail=[];W=[]
    for ar,ys in sheds:
        wk=[total([m,s],0) for m,s,_ in ys]; W.append(wk)
        t=[test(c,(lambda v:v>weeks) if edge else (lambda v:v>=weeks)) for c in wk]
        cnt=total(t,g); d=[y[2] for y in ys]; ms=mean([(c,(1,0)) for c in d],g)
        fr=test(cnt,lambda v:v>=often); lo=test(ms,lambda v:v>=spell)
        L=(fr,lo)
        if (1,0)==fr==lo: b=(1,0)
        elif (0,0) in L: b=(0,0)
        else: b=(0,0) if un else M(fr[1] or lo[1])
        if (1,0) in L: o=(1,0)
        elif fr==lo==(0,0): o=(0,0)
        else: o=(0,0) if un else M(fr[1] or lo[1])
        B.append(b);N.append(o)
        kn=[c[0] for c in d if not c[1]]
        tail+=out([b,o,cnt])+[str(sum(1 for x in t if not x[1]))]+out([M(ms[1])]*2 if ms[1] else [(sum(kn),0),(len(kn),0)])
    ps=list(zip(B,[s[0] for s in sheds])); mm=mean(ps,g)
    r=['0']+out([total2(ps,g), mm if mm[1] else (mm[0]*10**6,0)]); ks=[]
    for y in range(Y):
        p=[]
        for i,(ar,_) in enumerate(sheds):
            if among==1:
                if N[i]==(0,0): continue
                if N[i][1]: p.append((M(N[i][1]),ar)); continue
            p.append((test(W[i][y],(lambda v:v>weeks) if later else (lambda v:v>=weeks)),ar))
        q=mean(p,g); r+=out([q if q[1] else (q[0]*10**6,0)]); ks.append(str(len(used(p))))
    return r+ks+tail
def s4(a,sheds):
    g,un,crit,c,d,dry=a
    if any(v not in(0,1) for v in(g,un,dry)) or not 0<=crit<=10**9 or not 1<=d<=1000 or not 0<=c<=d: return ['11']
    Y=len(sheds[0][1]) if sheds else 0
    if not 1<=len(sheds)<=100000 or not 1<=Y<=100: return ['12']
    for ar,ys in sheds:
        if any(not okcell(x,A14) for x in [ar]+[z for y in ys for z in y]): return ['13']
    fl=[];sc=[];tail=[]
    for ar,ys in sheds:
        def mk(j):
            p=[(y[j],y[2]) for y in ys]
            return ratios([((0,0),(1,0)) if dry and not why(q) and q[1][0]==0 else q for q in p],g)
        r,z,t=mk(0),mk(1),trend([y[2] for y in ys],g,crit)
        T=[test(r,lambda v:v>F(c,d)),test(z,lambda v:v>F(c,d)),test(t,lambda v:v!=-1)]
        ms=[x[1] for x in T if x[1]]
        if ms and not un: s=f=M(ms[0])
        else:
            v=sum(w for w,x in zip((34,33,33),T) if x==(1,0)); s=(v,0); f=(int(v==100),0)
        sc+=[s,f]; fl.append((f,ar)); tail+=[q if q[1] else (q[0]*10**6,0) for q in(r,z)]+[t]
    mm=mean(fl,g)
    return ['0']+out([mm if mm[1] else (mm[0]*10**6,0),total2(fl,g)]+sc)+[str(len(used(fl)))]+out(tail)
def words(s,a,sheds):
    c=lambda x:['M' if x[0] is None else str(x[0]),str(x[1])]
    Y=0 if s==2 else (len(sheds[0][1]) if sheds else 0)
    r=[str(s),{2:'299',3:'317',4:'320'}[s],str(len(sheds)),str(Y)]+[str(v) for v in a]
    for w in sheds:
        for x in (w if s==2 else [w[0]]+[z for y in w[1] for z in y]): r+=c(x)
    return ' '.join(r)
def answer(s,a,sheds): return ' '.join({2:s2,3:s3,4:s4}[s](a,sheds))
if __name__=='__main__':
    import random,sys,subprocess
    n,seed,prog,tmp=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],sys.argv[4]
    r=random.Random(seed); Q=[]
    def cell(hi,pm,small):
        u=r.random()
        if u<pm: return M(r.choice([1,2,2,3,4,4,5]))
        if u<pm+.6: return (r.choice(small),0)
        if u<pm+.65: return (r.choice([hi,hi-1]),0)
        return (r.randint(0,hi),0)
    for i in range(n):
        s=2+i%3; W=r.choice([1,1,2,3,4,7]); Y=r.choice([1,2,3,5,5,6,7,12]); pm=r.choice([0,.05,.2,.5]); ar=r.choice([[0,1,2,3],[1,1,1],[5,10,7,0]])
        if s==2: a=tuple(r.randint(0,1) for _ in range(3)); sh=[[cell(A14,pm,ar)]+[cell(10**6,pm,[0,1,2,3,50000]) for _ in range(14)] for _ in range(W)]
        elif s==3:
            wl=r.choice([5,0,1,100,3]); sp=r.choice([2,2,0,1,3])
            a=(r.randint(0,1),r.randint(0,1),wl,r.randint(0,1),r.randint(0,1),r.choice([2,2,0,1,3,Y,Y+1]),sp,r.randint(0,1))
            wk=[max(0,min(100,x)) for x in (0,wl-1,wl,wl+1,wl//2,wl-wl//2)]
            sh=[(cell(A14,pm,ar),[(cell(100,pm,wk),cell(100,pm,[0,0,1]),cell(A14 if r.random()<.1 else 4,pm,[sp,max(0,sp-1),sp+1])) for _ in range(Y)]) for _ in range(W)]
        else:
            d=r.choice([100,10,3,1,1000]); c=r.choice([d*3//10,0,d,r.randint(0,d)]); a=(r.randint(0,1),r.randint(0,1),r.choice([384145882,384145882,0,10**9,270555000]),c,d,r.randint(0,1))
            sh=[]
            for _ in range(W):
                ys=[];mode=r.choice(['up','down','any','dry'])
                for y in range(Y):
                    b={'up':100+10*y,'down':1000-50*y,'any':r.randint(0,100),'dry':r.choice([0,0,0,100])}[mode]
                    if r.random()<.15: b=r.choice([0,100])
                    f=lambda: M(r.choice([1,2,3,4,5])) if r.random()<pm else (r.choice([b*c//d,b*c//d+1,b,b//2,0]),0)
                    ys.append((f(),f(),M(r.choice([1,2,3,4,5])) if r.random()<pm/2 else (b,0)))
                sh.append((cell(A14,pm,ar),ys))
        # some wrong
        if r.random()<.05:
            a=list(a); j=r.randrange(len(a)); a[j]=r.choice([-1,2,101,10**9+1,A14+1]) ; a=tuple(a)
        if r.random()<.06:
            bad=r.choice([(-1,0),(A14+1,0),(None,0),(5,4),(None,6),(None,-1),(101,0),(10**6+1,0)])
            w=r.randrange(W)
            if s==2: sh[w][r.randrange(15)]=bad
            else:
                y=r.randrange(Y); t=list(sh[w][1][y]); t[r.randrange(3)]=bad; sh[w][1][y]=tuple(t)
        Q.append((words(s,a,sh),answer(s,a,sh)))
    import os
    open(tmp+'/q','w').write('\n'.join(q for q,_ in Q)+'\n')
    subprocess.run([prog,tmp+'/q',tmp+'/a'],check=True,stdout=subprocess.DEVNULL)
    got=open(tmp+'/a').read().splitlines(); assert len(got)==len(Q)
    bad=[(q,w,g) for (q,w),g in zip(Q,got) if w!=g]
    from collections import Counter
    print(seed,len(Q),'differ',len(bad),Counter(w if w in('11','12','13') else 'figures' for _,w in Q))
    for q,w,g in bad[:4]: print(q,'\n  mine',w,'\n  prog',g)
