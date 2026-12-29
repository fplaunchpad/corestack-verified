"""compare.py PROGRAM COUNT SEED: my reading beside the program."""
import random,sys,subprocess,tempfile,os,collections
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import mine as m
P,N,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); r=random.Random(seed); A14=m.A14; C5=384145882
def val(lo,hi,mode):
    span=[lo,lo+1,hi-1,hi]
    if mode==0: v=r.randint(max(lo,-3),min(hi,4))
    elif mode==1: v=r.choice(span+[0,1])
    elif mode==2: v=r.randint(max(lo,-200),min(hi,200))
    else: v=r.randint(lo,hi)
    return min(hi,max(lo,v))
def cel(rg,mode,miss,bad):
    x=r.random()
    if x<bad: return r.choice([(None,0),(rg[1]+1,0),(rg[0]-1,0),(1,4),(None,6),(None,-1)])
    if x<bad+miss: return (None,r.randint(1,5))
    return (val(*rg,mode),0)
def name(t):
    k=r.random()
    if k<.12: return r.randint(1,5)
    s=r.choice(list(m.NAMES[t])*3+['no data','','x','safe  x','semi','no-data ','saline'])
    s=''.join(r.choice(' -_\t\n\r')*r.randint(1,2) if c==' ' else c.upper() if r.random()<.3 else c for c in s); s=r.choice(['',' ','--','\n'])+s+r.choice(['',' ','_','\t '])
    if r.random()<.05: s=s.replace('a','\u00e5')
    return [ord(c) for c in s]
def series(rg,Y,mode,miss,bad):
    k=r.random()
    if k<.5:
        b=r.randint(0,60); st=r.choice([-1,1,-2,0]); return [cel(rg,mode,miss,bad) if r.random()<.15 else (min(rg[1],max(rg[0],b+st*i)),0) for i in range(Y)]
    return [cel(rg,mode,miss,bad) for _ in range(Y)]
def args(e,W,bad):
    f=lambda:r.randint(0,1); cr=lambda:r.choice([C5]*5+[0,10**9,r.randint(0,10**9)]); sh=lambda:r.choice([0,1,2,3,150000,300000,600000,10**6,r.randint(0,10**6)])
    d=r.choice([1,2,3,5,100,1000]); c=r.choice([0,d,r.randint(0,d)])
    if e in(304,316) and r.random()<.3: c,d=30 if e==316 else 80,100
    a={307:lambda:[r.randint(1,2),f(),cr(),f(),f()],305:lambda:[r.choice([0,1,2,5,A14,3]),f(),cr()],311:lambda:[r.randint(1,2),f(),cr(),f(),f()],316:lambda:[f(),cr(),f(),c,d],308:lambda:[r.choice([5,5,2,0,3,100]),f(),f(),f()],306:lambda:[r.randint(1,max(1,W)),f(),f()],304:lambda:[f(),*r.choice([[300000,600000],[sh(),sh()]]),c,d],300:lambda:[sh(),sh(),sh()],312:lambda:[r.choice([5,0,3,100]),f()],313:lambda:[f(),f()],298:lambda:[r.randint(1,max(1,W)),f(),r.choice([100,100,0,1,50,832,1000,r.randint(0,1000)]),f()]}[e]()
    if r.random()<bad: i=r.randrange(len(a)); a[i]=r.choice([-1,2,3,10**9+1,A14+1,1001,101,10**6+1])
    return a
Q=[]
for e in sorted(m.SPEC):
    for _ in range(N):
        o,ye=m.SPEC[e]; bad=.08 if r.random()<.2 else 0; W=r.choice([1,1,2,2,3,4,5,6] + ([0] if bad else [])); Y=r.choice([1,2,3,4,5,6,7,8,9]) if ye else 0
        if bad and r.random()<.2: Y=r.choice([0,1,101 if W<2 else 1])
        miss=r.choice([0,0,.05,.2,.6]); mode=r.choice([0,0,1,2,2,3]); cb=.02 if bad and r.random()<.5 else 0; a=args(e,W,bad and .5)
        sheds=[]
        for _ in range(W):
            on=[cel(x,mode,miss,cb) for x in o]
            if e==298 and r.random()<.5: on[0]=(r.randint(1,20),0) if r.random()<.9 else on[0]
            cols=[series(x,Y,mode,miss,cb) for x in ye]
            if e==316 and r.random()<.5: cols=[[ (x[0]//r.choice([2,3,4,5]),0) if x[0] and not x[1] and x[0]>0 else x for x in cols[1]],cols[1]]
            sheds.append((on,[[c[y] for c in cols] for y in range(Y)]))
        if e==298 and W>1 and r.random()<.3: sheds[1][0][1:]=[(max(0,min(10**6,c[0]+r.choice([-1,0,1,90000,-90000]))),0) if not c[1] and isinstance(c[0],int) else c for c in sheds[0][0][1:]]
        nn=[name(i%2) for i in range(2*W)] if e==311 else None
        if nn and cb and r.random()<.3: nn[0]=r.choice([[97]*1001,[1114112],[-1],0,6])
        Q.append((e,m.line(e,W,Y,a,sheds,nn),m.entry(e,W,Y,a,sheds,nn)))
for _ in range(N*2):
    bad=.05 if r.random()<.2 else 0; c=r.choice([1,1,2]); how=r.randint(1,7 if c==1 else 4) if not bad else r.randint(0,8); n=r.choice([0,1,2,5,6,7,9]); miss=r.choice([0,0,.1,.5]); mode=r.choice([0,0,1,2,3])
    t=[[(cel((-A14,A14),mode,miss,bad),cel((0,A14),mode,miss,0) if c==2 else (1,0)) for _ in range(n)] for _ in range(r.randint(1,3))]
    if bad and c==2 and n and r.random()<.5: t[0][0]=(t[0][0][0],(-1,0))
    a=(c,how,r.randint(0,1),r.choice([1,2,100,10**6,0 if bad else 3]),r.choice([C5,0,10**9]),t); Q.append(('rows',m.rowline(*a),m.rows(*a)))
for _ in range(N): t=r.randint(0,1); l=[name(t if r.random()<.8 else 1-t) for _ in range(r.randint(1,5))]; Q.append(('names',m.nameline(t,l),m.names(t,l)))
with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as d:
    open(d+'/i','w').write(''.join(' '.join(map(str,q))+'\n' for _,q,_ in Q)); subprocess.run([P,d+'/i',d+'/o'],check=True,capture_output=True); got=open(d+'/o').read().split('\n')[:-1]
assert len(got)==len(Q); bad=[(k,q,x,g) for (k,q,x),g in zip(Q,got) if ' '.join(map(str,x))!=g]; n=collections.Counter(k for k,*_ in bad)
an=collections.Counter((k,x[0]) for k,_,x in Q); print({str(k):v for k,v in sorted(an.items(),key=str)})
for k,q,x,g in sorted(bad,key=lambda b:len(b[1]))[:5]: print(k,'\n asked ',' '.join(map(str,q))[:400],'\n mine  ',' '.join(map(str,x))[:300],'\n theirs',g[:300])
print(len(bad),'of',len(Q),'differ',dict(n))
