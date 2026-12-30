"""Reviewer's own program for rule 9, sections 2-6. own.py BIN SEED COUNT"""
import sys,random,struct,subprocess,os,math,datetime
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
getcontext().prec=90
BIN,SEED,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); T=os.environ['TMPDIR']; R=random.Random(SEED)
fl=lambda x:x.numerator//x.denominator
near=lambda v:fl(v*2+1)//2 if (v*2).denominator==1 else fl(v+F(1,2))
LEAP=lambda y:y%4==0 and y%100!=0 or y%400==0
ML=[31,28,31,30,31,30,31,31,30,31,30,31]
YS={};d=0
for y in range(1970,2202): YS[y]=d; d+=365+LEAP(y)
def md(y,m):
    y+=(m-1)//12; m=(m-1)%12+1
    return YS[y]+sum(ML[:m-1])+(m>2 and LEAP(y))
def wins(w):
    k=w[0]
    if k==0:return [(w[1],w[2])]
    if k==1:return [(md(w[1],w[2]+i),md(w[1],w[2]+i+1)) for i in range(w[3])]
    if k==2:return [(md(w[1],7),md(w[1]+1,7))]
    A,B,S,L,e=w[1:]; o=[]
    while A<=B:
        t=A+L
        if e==0:t=min(t,B)
        if not(e==2 and t>B):o.append((A,t))
        A+=S
    return o
def val(st,lines,lim):
    if st[0] is None:return None
    y=F(st[0])/2**st[1]
    for b,m,c,d in lines: y=(y*d-c)/m if b else (y*m+c)/d
    if lim and not(F(lim[0],lim[2])<=y<=F(lim[1],lim[2])):return None
    return y
def th(q):
    if q==0:return D(0)
    e=(D(2)*D(q.numerator)/D(q.denominator)).exp(); return 1-2/(e+1)
def solve(what,w,zone,below,zero,a,b,sens,ims):
    out=[0]; rows=[]
    for t,s,q,p,r in ims:
        m,lp,lq,lim=sens[s-1]
        ok=all(v is not None and not v&k for v,k in zip(q,m))
        P=val(p,lp,lim) if ok else None; Q=val(r,lq,lim) if ok else None
        I=None
        if P is not None and Q is not None and (below or min(P,Q)>=0):
            I=(P-Q)/(P+Q) if P+Q else (F(0) if zero else None)
        rows.append(((t+zone*60000)//86400000,P,Q,I))
    for f,g in wins(w):
        l=[r for r in rows if f<=r[0]<g]; n=len(l)
        if what==1:
            ps=[r[1] for r in l if r[1] is not None]; qs=[r[2] for r in l if r[2] is not None]
            if n==0:x=[None,1]
            elif not ps or not qs:x=[None,2]
            else:
                P=sum(ps)/len(ps);Q=sum(qs)/len(qs)
                if not below and (P<0 or Q<0):x=[None,3]
                elif P+Q==0:x=[0 if zero else None,4]
                else:x=[near((P-Q)/(P+Q)*a/b),0]
            out+=x+[n,len(ps),len(qs)]
        else:
            v=sorted(r[3] for r in l if r[3] is not None);k=len(v)
            if n==0:x=[None,1]
            elif k==0:x=[None,2]
            elif what==2:x=[near((v[(k-1)//2]+v[k//2])/2*a/b),0]
            elif what==3:x=[near(sum(v)/k*a/b),0]
            else:
                v=sorted(z*z for z in v); z=(th(v[(k-1)//2])+th(v[k//2]))/2*a/b
                x=[int((z+D('0.5')).to_integral_value('ROUND_FLOOR')),0]
                if abs(z-(D(x[0])-D('0.5')))<D('1e-29') or abs(z-(D(x[0])+D('0.5')))<D('1e-29'): x=['?','?']
            out+=x+[n,k]
    return out
G=10**9
def solvec(w,r,u,lo,hi,leave,bydays,mean,least,a,b,ims):
    out=[0]; W=[(G-r)*(G-u),r*(G-u),(G-r)*u,r*u]
    def v4(c):
        c=[None if x is None or x<lo or x>hi else x for x in c]
        use=[(k,x) for k,x in zip(W,c) if k]
        if not leave and any(x is None for _,x in use):return None
        use=[z for z in use if z[1] is not None]
        return F(sum(k*x for k,x in use),sum(k for k,_ in use)) if use else None
    vs=[(d,s,v4(c)) for d,s,c in ims]
    for f,g in wins(w):
        bel=[]
        for d,s,v in vs:
            c=sum(f<=x<g for x in range(d,d+s)) if bydays else (s if f<=d<g else 0)
            if c:bel.append((c,s,v))
        kn=[z for z in bel if z[2] is not None]; C=sum(z[0] for z in kn);n=len(kn)
        if not bel:out+=[None,1,0,0]
        elif not kn:out+=[None,2,0,0]
        elif bydays and C<least:out+=[None,3,n,C]
        else:
            tot=sum(v*c/s for c,s,v in kn)
            if mean:tot/= C if bydays else 8*n
            out+=[near(tot*a/b),0,n,C]
    return out
NO=-10**18
def solved(A,L,maps,groups,weights,ims,lo,hi,least,a,b,a2,b2):
    n=len(weights);Wt=sum(weights);yrs=[y for y,_ in maps];ys=[]
    for d,_ in ims:
        s=A
        while d>s+L:s+=L
        y=next(y for y in YS if YS[y]<=s<YS[y+1])
        if y not in yrs:return [18]
        ys.append(y)
    out=[0]+ys+[n,Wt]
    sh=lambda x,y:near(F(x*10**6,y)) if y else None
    def ing(m,g):return [i for i in range(n) if g is None or m[i] is not None and m[i] in g]
    for y,m in maps:
        out.append(sum(w for w,c in zip(weights,m) if c is None))
        for g in groups:
            i=ing(m,g);S=sum(weights[x] for x in i);out+=[len(i),S,sh(S,Wt),near(F(S*a2,b2))]
    for (d,v),y in zip(ims,ys):
        m=dict(maps)[y]
        for g in groups:
            i=ing(m,g);S=sum(weights[x] for x in i);k=[x for x in i if v[x] is not None and lo<=v[x]<=hi];K=sum(weights[x] for x in k)
            why=2 if not i else 3 if not k else 4 if K*10**6<least*S else 0
            out+=[None if why else near(F(sum(weights[x]*v[x] for x in k)*a,K*b)),why,len(k),K,sh(K,S)]
    return out
f32=lambda x:struct.unpack('f',struct.pack('f',x))[0]
def dec(x):
    n,q=f32(x).as_integer_ratio();return (n,q.bit_length()-1)
OLI=([(1,114061,-1630,100000)],[(1,101991,-210,100000)]);MSI=([(1,100450,-760,100000)],[(1,105681,-240,100000)]);RF=(0,275,-2000000,10000000);U4=(0,1,0,10000)
def line(q):
    def L(l):return [len(l)]+[x for z in l for x in z]
    what,w,zone,be,ze,a,b,se,im=q
    o=[what]+list(w)+[0]*(6-len(w))+[zone,be,ze,a,b,len(se)]
    for m,p,r,li in se:o+=[len(m)]+m+L(p)+L(r)+([0] if li is None else [1]+list(li))
    o.append(len(im))
    for t,s,ql,p,r in im:o+=[t,s,len(ql)]+ql+list(p)+list(r)
    return o
def qv(i):
    kind=['227','hls','35','80','175','odd'][i%6]
    y=R.randint(1984,2026); zone=R.choice([0,0,330,-720,840,R.randint(-720,840)])
    if kind=='227':
        se=[([16],[],[],None),([16],*OLI,None),([3072],([U4] if i%4<2 else [])+MSI[0],([U4] if i%4<2 else [])+MSI[1],None)]
        A=md(y,7);w=(3,A,A+R.choice([364,365,40]),16,16,R.randint(0,2));what=2;fl_=(0,1)
    elif kind=='hls':
        se=[([],[],[],None),([],[],[],None)];A=md(y,7);w=(3,A,A+R.choice([364,28,60]),14,16,R.randint(0,2));what=2;fl_=(0,1)
    elif kind=='35':
        se=[([63,2072],[RF],[RF],(0,1,1))];w=(1,y,6,14);what=3;fl_=(0,0)
    elif kind=='80':
        se=[([31,65535],[],[],None)];w=R.choice([(0,md(y,7),md(y,10)+29),(0,md(y,7),md(y+1,6)+29)]);what=1;fl_=(0,1)
    elif kind=='175':
        se=[([24],[RF],[RF],None),([24],[RF,(0,)+OLI[0][0][1:]],[RF,(0,)+OLI[1][0][1:]],None)];w=(2,y);what=4;fl_=(0,1)
    else:
        se=[([R.choice([1,2,65535,32768,0]) for _ in range(R.randint(0,4))],[(R.randint(0,1),R.randint(1,9),R.randint(-9,9),R.randint(1,9)) for _ in range(R.randint(0,3))],[(R.randint(0,1),R.randint(1,9),R.randint(-9,9),R.randint(1,9)) for _ in range(R.randint(0,3))],R.choice([None,(-1,2,3),(0,5,1)])) for _ in range(R.randint(1,8))]
        w=R.choice([(0,md(y,2),md(y,3)),(1,y,12,3),(2,y),(3,md(y,1),md(y,1)+30,R.randint(1,40),R.randint(1,40),R.randint(0,2))]);what=R.randint(1,4);fl_=(R.randint(0,1),R.randint(0,1))
    W=wins(w) or [(w[1],w[1]+1)]; im=[]
    for _ in range(R.choice([0,1,2,3,5,8,20])):
        s=R.randint(1,len(se));f,g=R.choice(W)
        t=(R.choice([f,g,R.randint(f,max(f,g))]))*86400000-zone*60000+R.choice([0,-1,1,R.randint(0,86399999)])
        t=max(0,t)
        ql=[R.choice([0,64,128,R.choice([1,2,4,8,16,32,1024,2048,4096,32768]),R.choice([0]*5+[None])]) for _ in se[s-1][0]]
        def v():
            z=R.random()
            if z<.06:return (None,R.randint(0,149))
            if kind in('35','175'):return (R.randint(6500,30000) if z<.9 else R.choice([7272,7273,0,65535,43636,43637]),0)
            if kind=='227' and s==3:return (R.randint(100,6000),0)
            if kind=='odd':return (R.randint(-4,6),R.randint(0,2)) if z<.9 else (R.choice([10**16,-10**16,1]),R.choice([0,149]))
            return dec(R.uniform(-.02,.6)) if z<.93 else (0,R.choice([0,149]))
        p=v();r=v()
        if R.random()<.05:r=p
        im.append((t,s,ql,p,r))
        if R.random()<.1:im.append(im[-1])
    R.shuffle(im)
    return (what,w,zone,*fl_,R.choice([10**6,1000,10,1,G]),R.choice([1,1,3,7]),se,im)
def qc(i):
    y=R.randint(1984,2030)
    w=R.choice([(1,y,6,14),(1,y,2,1),(0,md(y,12),md(y+1,1)),(3,md(y,1),md(y,1)+40,R.randint(3,20),R.randint(3,20),R.randint(0,2))])
    ims=[];yy=y
    d=wins((1,y,1,1))[0][0]
    for yy in (y,y+1):
        s=YS[yy]
        while s<YS[yy+1]:
            sp=min(8,YS[yy+1]-s)
            z=R.random();c=[R.choice([None,32701,32766]) if R.random()<(.3 if z<.5 else 0) else R.randint(0,700) for _ in range(4)]
            if z<.05:c=[None]*4
            if R.random()<.9:ims.append((s,sp,c))
            s+=8
    pl=lambda:R.choice([0,G,1,G-1,G//2,R.randint(0,G)])
    return (w,pl(),pl(),0,R.choice([32700,32700,350]),R.randint(0,1),R.randint(0,1),R.randint(0,1),R.choice([1,8,16,28,31]),R.choice([1,100,8]),R.choice([1,3]),ims)
def qd(i):
    y=R.randint(1980,2020);A=md(y,7)+R.choice([0,0,1,184,183,-181]);L=R.choice([364,364,365,366,30,1]) ;n=R.randint(1,6);span=R.randint(1,9)
    ys=list(range(y-1,y+span+2));R.shuffle(ys)
    if R.random()<.15:ys.pop()
    cl=lambda:R.choice([8,9,10,11,6,13,12,None,7]);maps=[(q,[cl() for _ in range(n)]) for q in ys]
    ims=[]
    for _ in range(R.randint(1,12)):
        k=R.randint(0,max(0,span*365//L));d=A+L*k+R.choice([0,1,-1,14,R.randint(0,L)]);d=max(A,min(d,YS[y+span+1]))
        ims.append((d,[R.choice([None,R.randint(-10**9,10**9),R.randint(-9,9)]) for _ in range(n)]))
    return (A,L,maps,R.choice([[[8,9,10,11],[6,13],[12]],[None,[12,12]]]),[R.randint(1,900000) for _ in range(n)],ims,R.choice([-10**9,0]),10**9,R.choice([0,500000,10**6]),R.choice([1,1000]),R.choice([1,7]),R.choice([1,3]),R.choice([1,10000]))
def txt(l):return ' '.join('M' if x is None else str(x) for x in l)
def run(p,qs):
    open(T+'/own.in','w').write(''.join(txt(q)+'\n' for q in qs));subprocess.run([BIN+'/image_chains_'+p,T+'/own.in',T+'/own.out'],check=True,stdout=subprocess.DEVNULL)
    return open(T+'/own.out').read().split('\n')[:-1]
bad=0;reas={}
def cmp(name,q,want,got):
    global bad
    g=got.split();w=txt(want).split()
    ok=len(g)==len(w) and all(a==b or b=='?' for a,b in zip(g,w))
    if not ok:
        bad+=1
        if bad<4:print(name,str(q)[:900],'\nown ',txt(want)[:400],'\nprog',got[:400])
qs=[qv(i) for i in range(N)]
for q,g in zip(qs,run('values',[line(q) for q in qs]),strict=True):cmp('values',q,solve(*q),g)
qs=[qc(i) for i in range(N//4)]
for q,g in zip(qs,run('cells',[list(q[0])+[0]*(6-len(q[0]))+list(q[1:11])+[len(q[11])]+[x for d,s,c in q[11] for x in [d,s]+c] for q in qs]),strict=True):cmp('cells',q,solvec(*q),g)
for i in range(N//8):
    q=qd(i);A,L,maps,gr,we,ims,lo,hi,le,a,b,a2,b2=q
    l=[5,A,L,3,len(maps),a2,b2,1,len(we),len(gr),len(ims),lo,hi,le,a,b]+[-1 if g is None else len(g) for g in gr]+[c for g in gr if g for c in g]+we+[c for _,m in maps for c in m]+[c for _,v in ims for c in v]+[y for y,_ in maps]+[d for d,_ in ims]
    open(T+'/own.in','wb').write(struct.pack('<%dq'%len(l),*[NO if x is None else x for x in l]));subprocess.run([BIN+'/image_chains_dates',T+'/own.in',T+'/own.out'],check=True,stdout=subprocess.DEVNULL)
    w=solved(*q);reas[w[0]]=reas.get(w[0],0)+1
    cmp('dates',q,[ '-' if x is None else x for x in w],open(T+'/own.out').read())
print(N,N//4,N//8,'differ',bad,'dates refused/ok',reas)
