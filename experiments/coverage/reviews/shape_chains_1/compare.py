import random,sys,collections
from ask import *; from mine import U,area,near
from fractions import Fraction as F
R=random.Random(int(sys.argv[1])); N=int(sys.argv[2])
def grid(kind):
    if kind==0: g=U; return lambda:(R.randint(0,6)*g,R.randint(0,6)*g)       # small lattice, edges and corners hit
    if kind==1: g=U//200; return lambda:(78*U+R.randint(0,8)*g,13*U+48*U//100+R.randint(-2,8)*g)
    if kind==2: return lambda:(R.randint(-5,5),R.randint(-5,5))    # single units about the equator
    if kind==3: return lambda:(R.choice([-180,-179,179,180])*U,R.choice([-60,-59,59,60])*U)
    return lambda:(78*U+R.randint(0,U//20),13*U+R.randint(0,U//20))
def ring(c):
    k=R.randint(0,9)
    if k<4: # rectangle, both directions
        a,b=c(),c(); r=[a,(b[0],a[1]),b,(a[0],b[1])]; return r if R.random()<.5 else r[::-1]
    if k==4: a,b=c(),c(); return [a,b,(b[0],a[1]),(a[0],b[1])]   # figure of eight
    if k==5: r=ring(c); return r+r
    if k==6: return [c() for _ in range(R.randint(0,2))]
    r=[c() for _ in range(R.randint(3,7))]
    return r+[r[0]] if R.random()<.3 and r else r
def outline(c): return [[ring(c) for _ in range(R.choice([0,1,1,1,1,2,2,3]))] for _ in range(R.choice([0,1,1,1,2,2,3]))]
def point(c,sh):
    k=R.random()
    if k<.08: return None
    cs=[p for _,o in sh for q in o for r in q for p in r]
    es=[(r[i-1],r[i]) for _,o in sh for q in o for r in q for i in range(len(r))]
    if k<.3 and cs: return R.choice(cs)
    if k<.65 and es:
        a,b=R.choice(es); n=R.choice([2,2,3,4,5]); t=R.randint(1,n-1)
        x=a[0]+F((b[0]-a[0])*t,n); y=a[1]+F((b[1]-a[1])*t,n); return (int(x)+R.choice([0,0,0,1,-1]),int(y)+R.choice([0,0,0,0,1,-1]))
    return c()
qs=[]
for i in range(N):
    c=grid(R.choice([0,0,1,1,2,3,4]))
    if R.random()<.45:
        c=grid(R.choice([1,1,1,2,4]) if R.random()<.99 else R.choice([0,3]))
        os_=[None if R.random()<.1 else outline(c) for _ in range(R.randint(0,5))]
        ars=[near(area(o)) for o in os_ if o is not None]
        pool=[a+d for a in ars for d in(-1,0,0,1)]+[0,4*10**10,10**17,1]
        pool=[p for p in pool if 0<=p<=10**17] 
        L=R.choice(pool); st=[R.choice([None,None,L,L+1 if L<10**17 else L,R.choice(pool)]) for _ in os_]
        if R.random()<.15: st=[None]*len(os_)
        k=R.random()
        if k<.02: L=R.choice([-1,10**17+1])
        elif k<.04: st=st+[None]
        elif k<.06 and st: st[0]=R.choice([-1,10**17+1])
        elif k<.08: os_.append([[[(180*U+1,0)]]]); st.append(None)
        qs.append((2,R.choice([0,1,2,0,1,2,0,1,2,3]) if R.random()<.2 else R.randint(0,2),L,os_,st))
    else:
        sh=[(R.choice([1,2,3,4,5,10**9]),outline(c)) for _ in range(R.randint(0,6))]
        h=[point(c,sh) for _ in range(R.randint(0,6))]; w=[point(c,sh) for _ in range(R.randint(0,5))]
        k=R.random()
        if k<.02 and sh: sh[-1]=(R.choice([0,10**9+1]),sh[-1][1])
        elif k<.04: w.append((0,60*U+1))
        elif k<.05: h.append((-180*U-1,0))
        qs.append((3,R.randint(0,1),R.randint(0,1),sh,h,w))
out=run(qs); bad=0; seen=collections.Counter()
assert len(out)==len(qs)
for q,o in zip(qs,out):
    e=mine(q); seen[(q[0],e.split()[0])]+=1
    if q[0]==2 and e[0]=='0' and e!='0':
        for v in e.split()[2+int(e.split()[1])::2]: seen['reason',v]+=1
    if e!=o:
        bad+=1
        if bad<4: print(line(q)[:1500]); print(' prog',o[:300]); print(' mine',e[:300])
print(len(qs),'asked',bad,'differ',dict(seen))
