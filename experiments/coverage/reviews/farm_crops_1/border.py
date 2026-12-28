"""Shared borders of watersheds, made up, compared with another way: which south-west corners of squares are free, as a polygon of shapely."""
import random,subprocess,sys,time
from shapely.geometry import box as sbox, MultiPoint
from shapely.ops import unary_union
prog,W=sys.argv[1],sys.argv[2]; T=10**10
def on(a,b,x,y): return min(a[0],b[0])<=x<=max(a[0],b[0]) and min(a[1],b[1])<=y<=max(a[1],b[1]) and (b[0]-a[0])*(y-a[1])==(b[1]-a[1])*(x-a[0])
def cross(a,b,x,y):
    if (a[1]>y)==(b[1]>y): return False
    d=b[1]-a[1]; return ((a[0]-x)*d+(y-a[1])*(b[0]-a[0]))*d>0
def edges(r): return list(zip(r,r[1:]+r[:1]))
def want(E,idx,x,y,t):
    """1, 0, 2; or None when the free part is too thin for machine numbers. E: edges by ring; every ring is a part of its own."""
    s=2*t
    for es in E:
        if any(on(a,b,x,y) for a,b in idx(es,y,0)): return 1
        if sum(cross(a,b,x,y) for a,b in idx(es,y,0))%2: return 1
    bl=[]
    for es in E:
        for a,b in idx(es,y,s):
            if max(a[0],b[0])<x-s or min(a[0],b[0])>x+s or max(a[1],b[1])<y-s or min(a[1],b[1])>y+s: continue
            p=[(c[0]-x-dx,c[1]-y-dy) for c in (a,b) for dx in (0,s) for dy in (0,s)]; bl.append(MultiPoint(p).convex_hull)
    free=sbox(-s,-s,0,0)
    if bl: free=free.difference(unary_union(bl))
    if free.is_empty: return 2
    return 0 if free.area>1e6 else None   # 1e6 of 4e20
class Idx:
    def __init__(s,es):
        s.cell=3*10**11; s.d={}
        for a,b in es:
            for k in range((min(a[1],b[1])-2*10**12)//s.cell*0+min(a[1],b[1])//s.cell,max(a[1],b[1])//s.cell+1): s.d.setdefault(k,[]).append((a,b))
    def __call__(s,_,y,r):
        out={}
        for k in range((y-r)//s.cell,(y+r)//s.cell+1):
            for e in s.d.get(k,()): out[e]=1
        return list(out)
def border(rng,n,kind):
    """A line from south to north: stairs of 30 m pixels, or a free line."""
    x,y=78*10**15,13*10**15; l=[(x,y)]; px=27*10**10
    for i in range(n):
        if kind=='stairs':
            if i%2: y+=px*rng.randint(1,3)
            else: x+=px*rng.choice((-2,-1,1,2))
        else: y+=rng.randint(1,3*px); x+=rng.randint(-2*px,2*px)
        l.append((x,y))
    return l
def shaken(rng,l,by,drop,add):
    r=[]
    for i,(x,y) in enumerate(l):
        if 0<i<len(l)-1 and rng.random()<drop: continue
        if r and rng.random()<add:
            f=rng.random(); a=r[-1]; r.append((int(a[0]+(x-a[0])*f)+rng.randint(-by,by),int(a[1]+(y-a[1])*f)+rng.randint(-by,by)))
        r.append((x+rng.randint(-by,by),y+rng.randint(-by,by)))
    return r
tot={}; amb=bad=0
for seed in range(int(sys.argv[3])):
    rng=random.Random(seed); n=rng.choice((100,300,1000,3000)); kind=rng.choice(('stairs','free')); by=rng.choice((3*10**9,10**10,2*10**10)); l=border(rng,n,kind)
    a=shaken(rng,l,by,0.02,0.2); b=shaken(rng,l,by,0.02,0.2); w=5*10**12
    A=a+[(a[-1][0]-w,a[-1][1]),(a[0][0]-w,a[0][1])]; B=b+[(b[-1][0]+w,b[-1][1]),(b[0][0]+w,b[0][1])]
    pts=[]
    for _ in range(1500):
        i=rng.randrange(len(l)-1); f=rng.random(); x=int(l[i][0]+(l[i+1][0]-l[i][0])*f); y=int(l[i][1]+(l[i+1][1]-l[i][1])*f); pts.append((x+rng.randint(-2*by,2*by),y+rng.randint(-2*by,2*by)))
    line=f"2 {T} 2 1 1 {len(A)} "+' '.join(f'{x} {y}' for x,y in A)+f" 1 1 {len(B)} "+' '.join(f'{x} {y}' for x,y in B)+f" {len(pts)} "+' '.join(f'{x} {y}' for x,y in pts)
    open(W+'/in','w').write(line+'\n'); t0=time.time(); subprocess.run([prog,W+'/in',W+'/out'],check=True,capture_output=True); dt=time.time()-t0
    got=list(map(int,open(W+'/out').read().split())); assert got[0]==0 and len(got)==1501
    E=[edges(A),edges(B)]; I=[Idx(e) for e in E]; m={id(e):i for e,i in zip(E,I)}; idx=lambda es,y,r: m[id(es)](es,y,r)
    for p,g in zip(pts,got[1:]):
        v=want(E,idx,*p,T)
        if v is None: amb+=1
        elif v!=g: bad+=1; print('DIFF',seed,p,'program',g,'mine',v)
        tot[g]=tot.get(g,0)+1
    print(seed,kind,len(A)+len(B),'corners, shaken by',by,f'{dt:.2f}s',flush=True)
print('answers',tot,'too thin',amb,'different',bad)
