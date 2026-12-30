# Written from rule_1.md sections 1, 5-9 and T1/T2/places alone.
import random, sys, subprocess
from fractions import Fraction as Fr
from math import floor
M=-10**12
class C(tuple): pass   # (value or None, reason)
def miss(r): return (None,r)
def total(cells,strict):           # -> figure,k
    k=sum(1 for v,r in cells if r==0)
    if not cells: return miss(5),0
    bad=[c for c in cells if c[1]]
    if strict and bad: return miss(bad[0][1]),k
    if k==0: return miss(cells[0][1]),0
    return (sum(v for v,r in cells if r==0),0),k
def rnd(x): return floor(Fr(x)+Fr(1,2))
def clean(t):
    if t is None: return None
    s=''.join(chr(ord(c)+32) if 'A'<=c<='Z' else ' ' if c in '-_\t\n\r' else c for c in t)
    return ' '.join(p for p in s.split(' ') if p)
def byname(t):
    s=clean(t)
    if s is None or s in('','no data'): return miss(4)
    return ({'high':1,'medium':2,'low':3}[s],0) if s in('high','medium','low') else miss(6)
def bynum(c,low,high,top):
    v,r=c
    if r: return miss(r)
    if v<low: return (3,0)
    if v>high or (top=='in' and v==high): return (1,0)
    return (2,0)
SC={1:100,2:66,3:33}
def fig(c): return [M if c[1] else c[0],c[1]]
def cls(c): return [M,c[1],M] if c[1] else [c[0],0,SC[c[0]]]
def zero(c,absent): return (0,0) if absent=='zero' and c[1]==2 else c
def bad(c,lo,hi): # c raw (value word, reason)
    v,r=c
    if not 0<=r<=5: return True
    if v==M: return r==0
    return r!=0 or not lo<=v<=hi
def un(c): return miss(c[1]) if c[0]==M else (c[0],0)

def q324(gaps,absent,li,hi,ti,lw,hw,tw,F,vs):
    for l,h in((li,hi),(lw,hw)):
        if not(0<=l<=10**9 and 0<=h<=10**9) or l>h: return [11]
    if not(1<=len(vs)<=10**5 and 1<=F<=1000) or any(n is not None and len(n)>1000 for *_,n in vs): return [12]
    for ix,org,w,n in vs:
        if bad(ix,0,10**6) or bad(org,0,10**6) or any(bad(c,0,10**6) for c in w): return [13]
    out=[0]
    for ix,org,w,n in vs:
        ci=byname(n)
        if ci[1]==4: ci=bynum(un(ix),li,hi,ti)
        t,k=total([zero(un(c),absent) for c in w],gaps=='strict')
        cw=bynum(t,lw,hw,tw)
        o=un(org)
        if o[1]: s=miss(o[1])
        elif cw[1]: s=miss(cw[1])
        else: s=(rnd(Fr(o[0]+10000*SC[cw[0]],2)),0)
        out+=fig(s)+cls(ci)+cls(cw)+fig(t)+[k]
    return out
G=[((1,2,3),'far'),((4,5,6),'near'),((7,8),'far'),((9,10,11),'near'),((12,13,14,15),'far'),((16,17,18,19),'near'),((20,21),'near'),((22,),'near'),((23,),'near'),((18,),'near')]
DM=20015114000
def q322(far,near,le,lh,vs):
    if not(0<=le<=DM and 0<=lh<=DM): return [11]
    if not 1<=len(vs)<=10**5: return [12]
    if any(bad(c,0,DM) for v in vs for c in v): return [13]
    out=[0]
    for v in vs:
        ds=[];ks=[]
        for g,t in G:
            cs=[un(v[i-1]) for i in g]; kn=[a for a,r in cs if r==0]; ks.append(len(kn))
            st=(far if t=='far' else near)=='strict'
            ms=[r for a,r in cs if r]
            if not kn or (st and ms): ds.append(miss(ms[0]))
            else: ds.append(((max if t=='far' else min)(kn),0))
        e,h=ds[0],ds[1]
        c=miss(e[1]) if e[1] else miss(h[1]) if h[1] else ((3 if e[0]>le and h[0]>lh else 1 if e[0]<le and h[0]<lh else 2),0)
        for d in ds: out+=fig(d)
        out+=cls(c)+ks
    return out
def key(t):
    s=clean(t)
    return (1,()) if s is None or s in('','na','n/a','no data') else (0,tuple(map(ord,s)))
def q326(gaps,recs):
    if any(t is not None and len(t)>1000 for s,ty,_ in recs for t in(s,ty)): return [12]
    if any(bad(c,0,10**7) for *_,c in recs): return [13]
    g={}
    for i,(s,ty,c) in enumerate(recs): g.setdefault((key(s),key(ty)),[]).append(i)
    out=[0]
    for q in sorted(g):
        t,k=total([un(recs[i][2]) for i in g[q]],gaps=='strict')
        out+=[g[q][0]+1,len(g[q])]+fig(t)+[k]
    return out
OP={1:lambda a,b:a==b,2:lambda a,b:a!=b,3:lambda a,b:a>b,4:lambda a,b:a<b,5:lambda a,b:a>=b,6:lambda a,b:a<=b}
def find(lines,key,get):
    if lines is None: return miss(1)
    vs=[get(l) for l in lines if l[0]==key]
    if not vs: return miss(2)
    if any(v!=vs[0] for v in vs): return miss(3)
    return miss(4) if vs[0] is None else (vs[0],0)
def q319(by,op,limit,gaps,unknown,absent,W,F,asked,lists,data):
    if not 1<=op<=6 or abs(limit)>10**14 or not 1<=W<=10**5: return [11]
    if not 1<=F<=1000 or len(set(asked))!=len(asked): return [12]
    lo,hi=(-10**14,10**14) if by=='villages' else (0,10**6)
    if any(not 1<=a<=10**9 for a in asked) or any(l[0]<1 for l in (lists or [])+(data or [])): return [13]
    if any(v is not None and not lo<=v<=hi for l in data or [] for v in l[1]): return [13]
    L={w:find(lists,w,lambda l:l[1]) for w in range(1,W+1)}
    marks={}
    for w in range(1,W+1):
        if by=='villages':
            if L[w][1]: marks[w]=miss(L[w][1]); continue
            ts=[find(data,v,lambda l:l[1][0]) for v in L[w][0] if v>=1]
            if any(r==0 and OP[op](v,limit) for v,r in ts): marks[w]=(1,0)
            else:
                m=[r for v,r in ts if r]
                marks[w]=miss(m[0]) if m and unknown=='open' else (0,0)
        else:
            t,k=total([zero(find(data,w,lambda l,f=f:l[1][f]),absent) for f in range(F)],gaps=='strict')
            marks[w]=miss(t[1]) if t[1] else (int(OP[op](t[0],limit)),0)
    per=[];cnt=[0,0,0]
    for a in asked:
        ps=[marks[w] for w in range(1,W+1) if L[w][1]==0 and a in L[w][0]]
        kn=[v for v,r in ps if r==0]; ms=[r for v,r in ps if r]
        if not ps: f=miss(5)
        elif not kn or(gaps=='strict' and ms): f=miss(ms[0])
        else: f=(max(kn),0)
        per+=fig(f)+[len(kn),len(ps)]
        cnt[2 if f[1] else 1-f[0]]+=1
    return [0]+[x for w in range(1,W+1) for x in fig(marks[w])]+cnt+[sum(1 for w in L if L[w][1])]+per
# ---- encode
def T(t): return [M] if t is None else [len(t)]+[ord(c) for c in t]
def enc(q):
    k,a=q
    b=lambda x:{'strict':0,'skip':1,'missing':0,'zero':1,'in':0,'out':1,'villages':0,'works':1,'open':0,'fails':1}[x]
    if k==324:
        gaps,absent,li,hi,ti,lw,hw,tw,F,vs=a
        o=[5,324,b(gaps),b(absent),li,hi,b(ti),lw,hw,b(tw),F,1,len(vs)]
        for ix,org,w,n in vs:
            for c in [ix,org]+w: o+=list(c)
            o+=T(n)
    elif k==322:
        far,near,le,lh,vs=a; o=[6,322,b(far),b(near),le,lh,1,len(vs)]
        for v in vs:
            o+=[46]+[x for c in v for x in c]
    elif k==326:
        gaps,r=a; o=[7,326,b(gaps),0,0,0,1,len(r)]
        for s,t,c in r: o+=T(s)+T(t)
        o+=[1,len(r)]
        for s,t,c in r: o+=list(c)
    else:
        by,op,limit,gaps,unknown,absent,W,F,asked,lists,data=a
        o=[8,319,b(by),op,limit,b(gaps),b(unknown),b(absent),W,F,1,len(asked)]+asked
        if lists is None:o+=[0]
        else:
            o+=[1,len(lists)]
            for w,l in lists:o+=[w]+([M] if l is None else [len(l)]+l)
        if data is None:o+=[0]
        else:
            o+=[1,len(data)]
            for w,l in data:
                o+=[w]
                for v in l:o+=[M,4] if v is None else [v,0]
    return ' '.join(map(str,o))
# ---- generate
def cell(R,vals,pm): return (M,R.randint(1,5)) if R.random()<pm else (R.choice(vals),0)
NM=[None,'','High',' high_','HIGH','hig','highh','h igh','Medium','med-ium','MEDIUM\t','low','LOW ','lo w','No-Data','no  data','nodata','na','n/a','\u00a0high','Hígh','high\u2014']
def g324(R):
    F=R.choice([1,2,3,5,12,14]);li,hi=R.choice([(330000,660000),(0,0),(5,5),(0,10**9),(330001,330001)]);lw,hw=R.choice([(100,300),(0,0),(7,7),(0,5),(1,1)])
    pm=R.choice([0,.1,.5,.9]);W=R.choice([1,2,12,15])
    x=[lw//F,hw//F,lw-lw//F*(F-1),hw-hw//F*(F-1),0,1,50,100,10**6]
    vs=[(cell(R,[0,li,min(hi,10**6),max(li-1,0),min(hi+1,10**6),10**6],pm),cell(R,[0,1,333333,335000,10**6,R.randint(0,10**6)],pm/2),[cell(R,x,pm) for _ in range(F)],R.choice(NM) if R.random()<.7 else None) for _ in range(W)]
    if R.random()<.2: # exact sums
        for v in vs:
            v[2][:]=[(hw if i==0 else 0,0) for i in range(F)]
            if lw: v[2][-1]=(R.choice([0,1]),0)
    return (324,(R.choice(['strict','skip']),R.choice(['zero','missing']),li,hi,R.choice(['in','out']),lw,hw,R.choice(['in','out']),F,vs))
def g322(R):
    le,lh=R.choice([(2000000,8000000),(0,0),(0,5),(5,0),(DM,DM),(1,1)]);pm=R.choice([0,.05,.3,.7])
    vals=[le,lh,max(le-1,0),max(lh-1,0),min(le+1,DM),min(lh+1,DM),0,DM]
    vs=[]
    for _ in range(R.choice([1,2,13])):
        v=[cell(R,vals,pm) for _ in range(23)]
        if R.random()<.5:
            e=R.choice(vals);h=R.choice(vals)
            for i in range(3):v[i]=(R.choice([e,min(e,1)]),0)
            for i in range(3,6):v[i]=(R.choice([h,DM]),0)
            v[R.randint(0,2)]=(e,0);v[R.randint(3,5)]=(h,0)
        vs.append(v)
    return (322,(R.choice(['strict','skip']),R.choice(['strict','skip']),le,lh,vs))
SN=[None,'','NA','n/a','N-A','no data','No_Data','na ','Asha','asha ','ASHA','Asha-1','asha 1','asha1','ash','ashb','as ha','Åsha','åsha','aşa','z','\U0001f600','\u00a0asha','Asha  Nagar','asha nagar',' -_','a','b']
def g326(R):
    n=R.choice([0,1,2,3,12,15,25]);names=R.sample(SN,R.randint(1,6)) if R.random()<.5 else SN;w=R.random()<.3;pm=R.choice([0,.2,.8])
    return (326,(R.choice(['strict','skip']),[(R.choice(names),None if w else R.choice(names+['Pond','pond','check-dam']),cell(R,[0,1,5,10**7,R.randint(0,99)],pm)) for _ in range(n)]))
def g319(R):
    by=R.choice(['villages','works']);W=R.choice([1,2,4,11,13]);F=1 if by=='villages' else R.choice([1,2,3,12])
    lim=R.choice([0,0,100,-5,1,-10**12,10**14,-10**14]) if by=='villages' else R.choice([0,0,1,5,100,-1,-10**14])
    V=R.choice([3,6,14]);pm=R.choice([0,.1,.5])
    vals=[max(-10**14,lim-1),lim,min(10**14,lim+1),0] if by=='villages' else [0,0,1,lim//F,max(0,lim-lim//F*(F-1)),lim]
    def lst(): return None if R.random()<pm/2 else [R.choice([0,-3,10**9+1]+list(range(1,V+1))*4) for _ in range(R.choice([0,1,2,5,13]))]
    ls=[(R.randint(1,W+1) if R.random()<.3 else w,lst()) for w in range(1,W+1) if R.random()>.1]
    K=V if by=='villages' else W
    dl=[(k,[None if R.random()<pm else R.choice(vals) for _ in range(F)]) for k in range(1,K+2) if R.random()>pm/2]+[(10**9+1,[lim if by=='villages' else 0]*F)]
    for t in(ls,dl):
        if t and R.random()<.3:
            l=R.choice(t);t.append((l[0],list(l[1]) if l[1] is not None and R.random()<.6 else (R.choice(t)[1])))
        R.shuffle(t)
    asked=R.sample(range(1,V+3),R.choice([0,1,min(V,12)]))
    if R.random()<.05: ls=None
    if R.random()<.05: dl=None
    return (319,(by,R.randint(1,6),lim,R.choice(['strict','skip']),R.choice(['open','fails']),R.choice(['zero','missing']),W,F,asked,ls,dl))
import copy
def spoil(R,q):
    k,a=copy.deepcopy(q);a=list(a)
    def bc(hi,lo=0): return R.choice([(hi+1,0),(lo-1,0),(M,0),(M,6),(1,2),(M,-1),(0,4)])
    if k==324:
        for _ in range(R.randint(1,2)):
            c=R.randint(0,5)
            v=R.randrange(len(a[9]))
            if c==0:a[2]=a[3]+1
            elif c==1:a[6]=10**9+1
            elif c==2:a[9][v]=a[9][v][:3]+('x'*1001,)
            elif c==3:a[9][v]=(bc(10**6),)+a[9][v][1:]
            elif c==4:a[9][v]=(a[9][v][0],bc(10**6))+a[9][v][2:]
            else:a[9][v][2][-1]=bc(10**6)
    elif k==322:
        for _ in range(R.randint(1,2)):
            c=R.randint(0,3)
            if c==0:a[R.randint(2,3)]=R.choice([-1,DM+1])
            elif c==1 and R.random()<.3:a[4]=[]
            elif a[4]:R.choice(a[4])[R.randrange(23)]=bc(DM)
    elif k==326:
        if not a[1]:a[1]=[('a',None,(1,0))]
        for _ in range(R.randint(1,2)):
            i=R.randrange(len(a[1]));s,t,c=a[1][i]
            a[1][i]=R.choice([(' '*1001,t,c),(s,'y'*1001,c),(s,t,bc(10**7))])
    else:
        for _ in range(R.randint(1,2)):
            c=R.randint(0,6)
            if c==0:a[1]=R.choice([0,7])
            elif c==1:a[2]=R.choice([10**14+1,-10**14-1])
            elif c==2:a[6]=0
            elif c==3:a[8]=a[8]+[3,3]
            elif c==4:a[8]=a[8]+[R.choice([0,-1,10**9+1])]
            elif c==5 and a[9]:a[9].append((0,[1]))
            elif a[10]:a[10].append((R.choice([0,1]),[R.choice([10**14+1,-10**14-1]) ]*a[7]))
    return (k,tuple(a))
FN={324:q324,322:q322,326:q326,319:q319}
def ans(q):return FN[q[0]](*q[1])
if __name__=='__main__':
    B=sys.argv[1];n=int(sys.argv[2]);seed=int(sys.argv[3]);R=random.Random(seed);qs=[]
    for i in range(n):
        q=[g324,g322,g326,g319][i%4](R)
        if R.random()<.12:q=spoil(R,q)
        qs.append(q)
    import tempfile,os,collections
    d=tempfile.mkdtemp();open(d+'/i','w').write('\n'.join(map(enc,qs))+'\n')
    p=subprocess.run([B,d+'/i',d+'/o'],capture_output=True,text=True);assert p.returncode==0,(p.returncode,p.stderr)
    out=open(d+'/o').read().split('\n')[:-1];assert len(out)==n,len(out)
    st=collections.Counter();w=0
    for q,l in zip(qs,out):
        a=' '.join(map(str,ans(q)));st[q[0],a.split()[0]]+=1
        if a!=l:
            w+=1
            if w<6:print('DIFF',q,'\n mine',a,'\n prog',l)
    print(n,'questions',w,'differ',dict(st))
