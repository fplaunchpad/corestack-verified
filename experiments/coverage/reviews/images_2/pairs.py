"""pairs.py PROGRAM : every pair of single settings, each at an end of a range or one over it, for questions 10 and 11, on several bases; own.py against the program."""
import copy,sys,collections
from own import *
from compare import run
G=2*BIG; T=10**13; DD=84005
def s(**k):
    def f(q):
        for a,b in k.items(): q[a]=b
    return f
def o(**k):
    def f(q):
        if q['other']: q['other'].update({('from' if a=='from_' else a):b for a,b in k.items()})
        elif 'limit2' in k: q['limit2']=k['limit2']
    return f
def im(*i):
    def f(q): q['images']=q['images']+[tuple(i) if len(i)==1+two(q) else (tuple(i)+(1,))[:1+two(q)]]
    return f
def two(q): return 2 if q['step'][0] in('difference','speed') else 1
def crowd(n,t,v=1):
    def f(q): q['images']=q['images']+[(t,v,v)[:1+two(q)]]*n
    return f
def ends(lo,hi): return [lo-1,lo,hi,hi+1]
F10=[('one',s(way=('one',*w))) for w in((-1,3),(0,DD),(0,DD+1),(5,4),(5,5))]+[('months',s(way=('months',*w))) for w in((1969,12,1),(1970,1,1),(2199,11,1),(2199,12,1),(2199,11,2),(2000,0,1),(2000,13,1),(2000,1,0),(2000,1,1000),(2000,1,1001),(2199,12,0),(2200,1,0))]+[('year',s(way=('year',y))) for y in(1969,1970,2198,2199)]
F10+=[('steps',s(way=('steps',*w))) for w in((0,9,0,5,'cut'),(0,9,1,5,'cut'),(0,9,366,366,'cut'),(0,9,367,5,'cut'),(0,9,3,0,'cut'),(0,9,3,367,'fit'),(0,999,1,2,'cut'),(0,1000,1,2,'cut'),(0,1000,1,366,'fit'),(DD-5,DD,2,3,'whole'),(DD-5,DD,2,3,'fit'),(DD-5,DD,2,3,'cut'),(DD-2000,DD,1,3,'whole'),(9,8,1,1,'cut'),(-1,8,1,1,'cut'))]
F10+=[('zone',s(zone=z)) for z in ends(-720,840)]+[('other window',o(from_=a,to=b)) for a,b in((-1,3),(0,DD),(0,DD+1),(5,4),(5,5))]+[('limit',o(limit2=v)) for v in ends(-G,G)]+[('p',s(p=v)) for v in ends(0,100)]+[('other p',o(p=v)) for v in ends(0,100)]
F10+=[('a',s(a=v)) for v in ends(1,100000)]+[('b',s(b=v)) for v in ends(1,100000)]+[('time',im(v,1)) for v in ends(0,T)]+[('value',im(5*D,v)) for m in(5*10**8,BIG) for v in ends(-m,m)]+[('second',im(5*D,None,v)) for m in(5*10**8,BIG) for v in ends(-m,m)]
F10+=[('crowd',crowd(n,t)) for n in(10_000,10_001) for t in(0,40*D)]+[('all',crowd(n,9000*D,None)) for n in(99_990,100_001)]
F10+=[('valid',lambda q,v=v:q.update(step=('valid',*v)) if q['step'][0]=='valid' else None) for v in((-BIG,BIG),(-BIG-1,0),(0,BIG+1),(1,0),(4,4))]
B10=[]
for st in(('nothing',),('difference','zero'),('speed',),('valid',0,9)):
    for ot in(None,dict(what='mean',p=0,limit2=None),dict(what='percentile',p=95,limit2=2)):
        for w in('sum','percentile'):
            q=dict(kind=10,way=('one',0,30),zone=0,step=st,what=w,p=50,limit2=1,other=None,empty=['none','zero','none'],a=2,b=1,images=[(D,3),(2*D,None),(33*D,8)])
            if st[0] in('difference','speed'): q['images']=[(D,3,1),(2*D,None,4),(33*D,8,8)]
            if ot: q['other']=dict(ot,**{'from':0,'to':40}); q['limit2']=None
            B10.append(q)
def px(i,j,v):
    def f(q):
        if i<len(q['images']) and q['weights']: d,sp,l=q['images'][i]; l=list(l); l[j]=v; q['images'][i]=(d,sp,l)
    return f
def day(i,d=None,sp=None):
    def f(q):
        if i<len(q['images']): a,b,l=q['images'][i]; q['images'][i]=(a if d is None else d,b if sp is None else sp,l)
    return f
def many(n): return lambda q:q.update(images=[(k,1,[1]*len(q['weights'])) for k in range(n)])
def pixels(n): return lambda q:q.update(weights=[1]*n,images=[(d,x,[1]*n) for d,x,_ in q['images']])
F11=[x for x in F10 if x[0] in('one','months','year','steps','a','b')]+[('a2',s(a2=v)) for v in ends(1,100000)]+[('b2',s(b2=v)) for v in ends(1,100000)]+[('least',s(least=v)) for v in ends(1,366)]
F11+=[('day',day(0,d=v)) for v in(-1,0)]+[('day',day(2,d=v)) for v in(DD,DD+1)]+[('span',day(2,sp=v)) for v in ends(1,8)]+[('order',day(1,d=v)) for v in(7,8,0)]+[('number',px(1,j,v)) for j in(0,-1) for v in ends(-10**6,10**6)]
F11+=[('images',many(n)) for n in(0,1000,1001)]+[('pixels',pixels(n)) for n in(0,1,1000,1001)]+[('weight',lambda q,v=v:q['weights'].__setitem__(-1,v) if q['weights'] else None) for v in ends(1,10**12)]
F11+=[('valid',lambda q,v=v:q.update(step=('valid',*v)) if q['step'][0]=='valid' else None) for v in((-BIG,BIG),(-BIG-1,0),(0,BIG+1),(1,0),(4,4))]
B11=[dict(kind=11,way=('one',0,31),step=st,by=by,what=w,least=9,a=1,b=1,a2=3,b2=7,weights=[2,5],images=[(0,8,[3,None]),(8,8,[5,-4]),(40,5,[7,8])]) for st in(('nothing',),('valid',0,9)) for by in('start','days') for w in('total','mean')]
tot=0; wrong=[]; seen=collections.Counter()
for B,F in((B10,F10),(B11,F11)):
    for b in B:
        qs=[]
        for i,(n1,f1) in enumerate(F):
            for j,(n2,f2) in enumerate(F):
                if n1==n2 and i!=j: continue
                if n1 in('crowd','all') and (n2 in('crowd','all') or B.index(b)%12 or i>j): continue
                if n2 in('crowd','all') and B.index(b)%12: continue
                if n1=='all' and n2 not in('zone','time','one','value','p','a','steps') or n2=='all': continue
                if ('pixels'in(n1,n2) or 'images'in(n1,n2)) and B.index(b)%4: continue
                if n1=='pixels' and n2=='images' or n1=='images' and n2=='pixels': continue
                q=copy.deepcopy(b); f1(q)
                if i!=j: f2(q)
                qs.append(q)
        for k in range(0,len(qs),1500):
            c,bad=run(sys.argv[1],qs[k:k+1500]); tot+=len(qs[k:k+1500]); wrong+=bad; seen.update(c)
print(tot,'questions;',len(wrong),'differ;',dict(sorted(seen.items())))
for n,l,w,g in sorted(wrong)[:4]: print(l[:300],'\n right',w[:120],'\n got',g[:120])
