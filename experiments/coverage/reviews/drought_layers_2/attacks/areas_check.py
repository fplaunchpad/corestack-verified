"""Areas of hard outlines, by a second reckoning written for this review: exact slabs between all heights where an edge ends or two cross; a point is in
a part when an odd number of all edges of its rings is east of it, and in the outline when it is in one part. areas_check.py PROGRAM [SEEDS]"""
import sys,random,subprocess,tempfile,os,time
from fractions import Fraction as F
U=10**28
def edges(ring): return [(ring[i],ring[(i+1)%len(ring)]) for i in range(len(ring))]
def area(o):
    es=[(k,a,b) if a[1]<b[1] else (k,b,a) for k,p in enumerate(o) for r in p for a,b in edges(r) if a[1]!=b[1]]
    ys={y for _,a,b in es for y in(a[1],b[1])}
    for i,(_,a,b) in enumerate(es):
        for _,c,d in es[:i]:
            r=(b[0]-a[0],b[1]-a[1]); s=(d[0]-c[0],d[1]-c[1]); den=r[0]*s[1]-r[1]*s[0]
            if den:
                t=F((c[0]-a[0])*s[1]-(c[1]-a[1])*s[0],den); y=a[1]+t*r[1]
                if max(a[1],c[1])<y<min(b[1],d[1]): ys.add(y)
    ys=sorted(ys); tot=F(0)
    for lo,hi in zip(ys,ys[1:]):
        m=F(lo+hi)/2; xs=sorted((a[0]+(m-a[1])*F(b[0]-a[0],b[1]-a[1]),k) for k,a,b in es if a[1]<=lo and b[1]>=hi)
        on=set(); last=None
        for x,k in xs:
            if on: tot+=(x-last)*(hi-lo)
            on^={k}; last=x
    return (2*tot+U)//(2*U)
def flat(o): return [len(o)]+[v for p in o for v in [len(p)]+[w for r in p for w in [len(r)]+[c for q in r for c in q]]]
R=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
def case():
    big=R.choice([1,5*10**13,10**14,3*10**14+7,10**16,4633127165277777,10**18+1,10**20,10**22,10**23//8]); n=R.choice([2,3,4,6,8]); off=R.choice([0,0,-10**23+8*big if 16*big<10**23 else 0,10**22 if 8*big<=9*10**22 else 0,1])
    if off==1 and 8*big>=10**23: off=0
    P=lambda:(off+R.randint(-n,n)*big,(off+R.randint(-n,n)*big))
    kind=R.randrange(7)
    if kind==0: return [[[P() for _ in range(R.randint(0,14))] for _ in range(R.randint(0,3))] for _ in range(R.randint(0,3))]
    if kind==1: # a star that crosses itself, corners repeated
        r=[P() for _ in range(R.randint(3,9))]; return [[[c for c in r for _ in range(R.randint(1,3))]+r[:R.randint(0,2)]]]
    if kind==2: # shell with holes that touch it and one another
        a=[(off,off),(off+4*big,off),(off+4*big,off+4*big),(off,off+4*big)]; sq=lambda x,y,s:[(off+x*big,off+y*big),(off+(x+s)*big,off+y*big),(off+(x+s)*big,off+(y+s)*big),(off+x*big,off+(y+s)*big)]
        return [[a]+[sq(R.randint(0,3),R.randint(0,3),R.randint(1,2)) for _ in range(R.randint(1,5))]]
    if kind==3: # many corners at one height
        return [[[(off+R.randint(-n,n)*big,off+R.choice([0,0,0,big,-big])) for _ in range(R.randint(3,16))]] for _ in range(R.randint(1,2))]
    if kind==4: # the same part twice, or a ring twice
        r=[P() for _ in range(6)]; return R.choice([[[r],[r]],[[r,r]],[[r],[r[::-1]]],[[r],[r],[r]]])
    if kind==5: # flat needles
        h=R.choice([1,2,3,10**5]); return [[[(off,off),(off+R.randint(1,9)*10**22%(9*10**22)+1 if off==0 else off+big,off+h),(off+big//2,off+h+1)]]]
    # close to a half of a hundredth
    w=R.randint(1,50); d=R.choice([-1,0,1]); return [[[(0,0),(10**14*(2*w+1),0),(10**14*(2*w+1),5*10**13+d),(0,5*10**13+d)]]]
qs=[[case() for _ in range(R.randint(1,3))] for _ in range(1500)]
E=[c for q in qs for o in q for p in o for r in p for c in r]; assert all(abs(v)<=10**23 for c in E for v in c)
with tempfile.TemporaryDirectory() as t:
    i,o=t+'/i',t+'/o'; open(i,'w').write(''.join(' '.join(map(str,[1,len(q)]+[v for x in q for v in flat(x)]))+'\n' for q in qs)); t0=time.time(); subprocess.run([sys.argv[1],i,o],check=True,stdout=subprocess.DEVNULL); dt=time.time()-t0
    got=[list(map(int,l.split())) for l in open(o)]
bad=0
for q,g in zip(qs,got):
    w=[0]+[area(x) for x in q]
    if w!=g: bad+=1; print('WRONG',q,g,w) if bad<3 else None
print(len(qs),'lines',sum(map(len,qs)),'outlines',bad,'wrong; program',round(dt,1),'s; not zero:',sum(v>0 for g in got for v in g[1:]))
