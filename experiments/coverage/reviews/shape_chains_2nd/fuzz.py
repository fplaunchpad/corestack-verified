"""compare mine.py with a program: fuzz.py PROGRAM SEED N ; writes files next to it"""
import random,sys,subprocess,signal,os,tempfile
sys.path.insert(0,os.path.dirname(__file__))
import mine,math
from mine import U
def land_w(o): 
    if o is None: return ['M']
    r=[len(o)]
    for p in o:
        r.append(len(p))
        for q in p:
            r.append(len(q))
            for c in q: r+=c
    return r
def pos(l): return [len(l)]+[v for p in l for v in (p if p else ['M'])]
def words(q):
    if q[0]==2: _,s,l,ws,st=q; r=[2,s,l,len(ws)]+[v for o in ws for v in land_w(o)]+[len(st)]+['M' if v is None else v for v in st]
    else: _,p,a,ws,ss,wl=q; r=[3,p,a,len(ws)]+[v for n,o in ws for v in [n]+land_w(o)]+pos(ss)+pos(wl)
    return ' '.join(map(str,r))
E={'Argument':'11','Size':'12','Range':'13'}
def mm(v): return 'M' if v is None else str(v)
def expect(q):
    if q[0]==2:
        r=mine.large({0:'column',1:'each',2:'drawn'}.get(q[1]),*q[2:])
        if isinstance(r,str): return E[r]
        return ' '.join(['0',str(len(r[0]))]+list(map(str,r[0]))+[mm(v) for p in r[1] for v in p])
    r=mine.village({0:'largest',1:'first'}.get(q[1]),{0:'chosen',1:'all'}.get(q[2]),*q[3:])
    if isinstance(r,str): return E[r]
    s,ch,c,w=r
    o=['0']+[str(v) for p in s for v in p]+[str(len(ch))]
    for n,k in ch: o+=[str(n)]+([mm(None)]*2 if k is None else list(map(str,k)))
    o+=['M','M'] if c is None else list(map(str,c))
    return ' '.join(o+[str(v) for p in w for v in p])
BIG=.002
def make(R):
    kind=R.choice(['grid','grid','grid','fine','edge','shift']+(['big'] if R.random()<BIG else []))
    if kind=='grid': g=R.choice([U,U//10,U//10,U//10,U//4]);ox=R.randint(-8,8)*U;oy=R.randint(-8,8)*U;n=R.choice([4,6,10])
    elif kind=='fine': g=R.randint(1,10**12);ox=R.randint(-170,170)*U;oy=R.randint(-59,59)*U;n=R.choice([6,30,1000])
    elif kind=='edge': g=U//R.choice([1,1000]);n=6;ox=R.choice([-180*U,180*U-n*g]);oy=R.choice([-60*U,60*U-n*g])
    elif kind=='big': g=U;ox=-180*U;oy=-60*U;n=120
    else: g=U//100;ox=78*U+R.randint(0,U);oy=13*U+R.choice([0,R.randint(0,U)]);n=8
    P=lambda:(ox+g*R.randint(0,n),oy+g*R.randint(0,n))
    def ring(k=None):
        t=R.random()
        if t<.5:
            a,b=P(),P();x0,x1=sorted((a[0],b[0]));y0,y1=sorted((a[1],b[1]));r=[(x0,y0),(x1,y0),(x1,y1),(x0,y1)]
        elif t<.95: r=[P() for _ in range(R.choice([1,2,3,3,4,5,6,9,14]))]
        else: r=[]
        if r and R.random()<.2: r=r+[r[0]]
        if R.random()<.3: r=r[::-1]
        if R.random()<.05: r=r+r
        return r
    def land(): return [[ring() for _ in range(R.choice([1,1,1,2,3,4,0] if R.random()<.5 else [1]))] for _ in range(R.choice([1,1,1,2,3,0] if R.random()<.7 else [1,2,5]))]
    if R.random()<.45:
        ws=[None if R.random()<.08 else land() for _ in range(R.choice([0,1,2,3,4,7]))]
        for i in range(1,len(ws)):
            if ws[i-1] and R.random()<.25: # twin whose last corner is a unit off
                ws[i]=[[list(r) for r in p] for p in ws[i-1]]
                p=R.choice(ws[i])
                if p and p[-1]: 
                    c=p[-1][0];nx=c[0]+R.choice([-1,1])
                    if abs(nx)<=180*U: p[-1][0]=(nx,c[1])
        ar=[int(mine.area(o))+R.choice([0,0,1]) for o in ws if o]
        least=R.choice([0,0,4*10**10,10**17]+[min(a,10**17) for a in ar]*3)
        st=[R.choice([None,0,least,min(10**17,least+1),max(0,least-1),R.randint(0,10**17)]) for _ in ws]
        if R.random()<.35: st=[None]*len(ws)
        if R.random()<.2 and st: k=R.randrange(len(st));st=[None]*len(st);st[k]=least+1 if least<10**17 else least
        q=[2,R.randint(0,2),least,ws,st]
        t=R.random()
        if t<.01:q[1]=R.choice([-1,3])
        elif t<.02:q[2]=R.choice([-1,10**17+1])
        elif t<.03:st.append(None)
        elif t<.04 and st: st[-1]=R.choice([-1,10**17+1])
        elif t<.05 and ws: ws[-1]=[[[(180*U+1,0)]]]
        elif t<.06 and ws: ws[0]=[[[(0,-60*U-1)]]]
        return q
    nums=[R.randint(1,5) for _ in range(5)]+[10**9,R.randint(1,10**9)]
    ws=[(R.choice(nums),land()) for _ in range(R.choice([0,1,2,3,4,6,9]))]
    cs=mine.corners([o for _,o in ws])
    def pt():
        t=R.random()
        if t<.07:return None
        if t<.35 and cs: c=R.choice(cs);return c
        if t<.6 and cs:
            r=R.choice([r for _,o in ws for p in o for r in p if r]);i=R.randrange(len(r));a,b=r[i],r[(i+1)%len(r)]
            c=((a[0]+b[0])//2,(a[1]+b[1])//2);c=(c[0]+R.choice([0,0,0,-1,1]),c[1]+R.choice([0,0,0,-1,1]))
            return (max(-180*U,min(180*U,c[0])),max(-60*U,min(60*U,c[1])))
        return P()
    ss=[pt() for _ in range(R.choice([0,1,2,3,6]))]
    wl=[R.choice(ss) if ss and R.random()<.4 else pt() for _ in range(R.choice([0,1,2,4,8]))]
    q=[3,R.randint(0,1),R.randint(0,1),ws,ss,wl]
    t=R.random()
    if t<.01:q[R.choice([1,2])]=R.choice([-1,2])
    elif t<.02 and ws:ws[-1]=(R.choice([0,10**9+1,-3]),[])
    elif t<.03:ss.append((180*U+1,0))
    elif t<.04:wl.append((0,60*U+1))
    return q
def run(prog,qs,limit=300):
    with tempfile.TemporaryDirectory() as d:
        open(d+'/i','w').write(''.join(words(q)+'\n' for q in qs))
        subprocess.run([prog,d+'/i',d+'/o'],check=True,timeout=limit,stdout=subprocess.DEVNULL)
        return open(d+'/o').read().split('\n')[:-1]
if __name__=='__main__':
    signal.alarm(1500)
    prog,seed,n=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);R=random.Random(seed)
    qs=[make(R) for _ in range(n)];ex=[expect(q) for q in qs];got=run(prog,qs)
    from collections import Counter
    print(Counter((q[0],e if len(e)==2 else 'answer') for q,e in zip(qs,ex)))
    print('reasons',Counter(v for q,e in zip(qs,ex) if q[0]==2 and len(e)>2 for v in e.split()[2+int(e.split()[1])::2]))
    print('states',Counter(v for q,e in zip(qs,ex) if q[0]==3 and len(e)>2 for v in e.split()[1:1+2*len(q[4]):2]),'no centre',sum(' M M ' in e+' ' for q,e in zip(qs,ex) if q[0]==3))
    bad=[i for i in range(n) if ex[i]!=got[i]]
    print(len(bad),'differ of',n)
    for i in bad[:3]: print(words(qs[i])[:1500]);print(' mine',ex[i][:600]);print(' prog',got[i][:600])
