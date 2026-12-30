"""compare.py PROGRAM COUNT SEED: my questions, answered by mine.py and by the proved program."""
import random, subprocess, sys, pathlib, tempfile, collections
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import mine
from fractions import Fraction as F
import math
D=mine.DEG; M=None
def words(a, regions, works):
    out=[4,*a,len(regions)]
    for n,o in regions:
        out+=[n,len(o)]
        for p in o:
            out.append(len(p))
            for r in p: out+=[len(r),*[v for c in r for v in c]]
    out.append(len(works))
    for p,s,k in works:
        out+=[M] if p is M else list(p)
        for t in (s,k): out+=[M] if t is M else [len(t),*map(ord,t)]
    return ' '.join('M' if v is M else str(v) for v in out)
CODE={'Argument':'11','Size':'12','Range':'13'}
def said(a, x):
    if type(x) is str: return CODE[x]
    ys=range(a[0],a[1]+1); out=[0,len(x['total'])]
    for i in sorted(x['total']): out+=[i,*[x['counts'].get((i,y,k),0) for y in ys for k in range(8)],x['total'][i],x['low'][i]]
    return ' '.join(map(str,out+x['five']+[x['nopos']]))
NAMES=['SWC - Landscape level impact','Agri Impact - HH, Community','Agri Impact - HH,  Community','Plantation','Irrigation - Site level impact','Irrigation Site level - Non RWH','Household Livelihood','Others - HH, Community']
def kind(r):
    if r.random()<.07: return M
    s=r.choice(NAMES)
    q=r.random()
    if q<.25: s=''.join(c.swapcase() if r.random()<.5 else c for c in s)
    elif q<.45: s=r.choice(['',' ','\t','__','\r\n'])+s.replace(' ',r.choice(['_','  ','-','\n','\t ']))+r.choice(['',' ','-','\n'])
    elif q<.6:
        i=r.randrange(len(s)); s=s[:i]+r.choice(['','x','\u00a0','\u2013',',','\x0b','\u0130','\u212a','.'])+s[i+r.randint(0,1):]
    return s
MO='jan feb mar apr may jun jul aug sep oct nov dec'.split()
def stamp(r, a):
    if r.random()<.05: return r.choice([M,'',' ','   ','\t'])
    y=r.choice([a[0],a[1],a[0]-1,a[1]+1,r.randint(a[0],a[1]),r.randint(a[0],a[1])]); m=r.randint(1,12); d=r.randint(1,28)
    if r.random()<.15: m=r.choice([0,2,2,13,1]); d=r.choice([0,29,30,31,32])
    w=MO[(m-1)%12]; w=r.choice([w,w.upper(),w.title(),w[:2]+w[2].upper(),w+'e'if r.random()<.1 else w])
    z=lambda v:r.choice([str(v),f'{v:02d}'])
    s=r.choice([f'{y}-{z(m)}-{z(d)}',f'{y}/{z(m)}/{z(d)}',f'{z(d)}-{z(m)}-{y}',f'{z(d)}-{z(m)}-{y%100:02d}',f'{z(d)}-{w}-{y}',f'{z(d)}-{w}-{y%100:02d}'])
    s+=r.choice(['','','',' 12:04:33','T10:00:00Z',' x','T','Z','\t',' ','t1','.'])
    if r.random()<.12:
        i=r.randrange(len(s)); s=s[:i]+r.choice(['','0','-','/',' ','\u0665','1'])+s[i+r.randint(0,1):]
    return r.choice(['',' ','','   '])+s
def question(r):
    first=r.choice([2017,2019,1900,2150,2000,r.randint(1900,2190)]); last=min(2200,first+r.choice([0,1,2,5,10,99 if r.random()<.1 else 3]))
    a=(first,last,r.randint(0,2),r.randint(0,1),r.choice([0,1,2,3,5,100]))
    # a lattice of corners, jittered, with common sides; the unit of small ones is tiny so that sides have lattice points
    U=r.choice([1,3,D//7,D]); n=r.randint(2,5)
    X=lambda i,j:(i*6*U+r.choice([0,0,1,-1,2])*U, j*6*U+r.choice([0,0,1,-1,2])*U)
    g={(i,j):X(i,j) for i in range(n+1) for j in range(n+1)}
    cells=[]
    for i in range(n):
        for j in range(n):
            q=[g[i,j],g[i+1,j],g[i+1,j+1],g[i,j+1]]
            if r.random()<.4: cells+=[[q[0],q[1],q[2]],[q[0],q[2],q[3]]]
            else: cells.append(q)
    ids=[r.choice([r.randint(1,40),r.randint(1,10**9)]) for _ in range(r.randint(1,9))]
    regs=[]
    for c in cells:
        c=c[::-1] if r.random()<.5 else c; k=r.randrange(len(c)); c=c[k:]+c[:k]
        if r.random()<.2: c=c+[c[0]]
        o=[[c]]
        if r.random()<.15: o=[[c],[r.choice(cells)]]
        if r.random()<.15: o=[[c,r.choice(cells)]]
        if r.random()<.05: o=[]
        regs.append((r.choice(ids),o))
    if r.random()<.5: regs.append((r.choice(ids),[[[g[0,0],g[n,0],g[n,n],g[0,n]]]]))
    r.shuffle(regs)
    corners=[p for _,o in regs for q in o for l in q for p in l] or [(0,0)]
    def pos():
        q=r.random()
        if q<.08: return M
        if q<.25: return r.choice(corners)
        if q<.65:   # on an edge exactly, if the lattice allows, or one unit beside it
            c=r.choice(cells); i=r.randrange(len(c)); (ax,ay),(bx,by)=c[i],c[(i+1)%len(c)]
            t=math.gcd(bx-ax,by-ay) or 1; k=r.randint(0,t) if t<100 else r.randint(0,6)*t//6
            return ax+(bx-ax)//t*k+r.choice([0,0,0,1,-1]), ay+(by-ay)//t*k+r.choice([0,0,0,1,-1])
        return r.randint(-2*U,(6*n+2)*U), r.randint(-2*U,(6*n+2)*U)
    works=[(pos(),stamp(r,a),kind(r)) for _ in range(r.choice([0,1,5,20,60]))]
    q=r.random()
    if q<.02: a=a[:2]+(3,)+a[3:]
    elif q<.04: a=(a[1]+1,a[0])+a[2:]
    elif q<.06: regs.append((r.choice([0,-1,10**9+1]),[]))
    elif q<.08: works.append(((180*D+r.randint(0,1),-60*D),M,M))
    elif q<.10: works.append((M,'2'*r.choice([1000,1001]),M))
    elif q<.12: works.append((M,M,'\u0905'*r.choice([1000,1001])))
    elif q<.14: regs.append((1,[[[(0,60*D+r.randint(0,1))]]]))
    return a,regs,works
def main(prog,count,seed):
    r=random.Random(seed); qs=[question(r) for _ in range(count)]; tally=collections.Counter()
    want=[]
    for a,g,w in qs:
        x=mine.solve(a,g,w); want.append(said(a,x)); tally[x if type(x) is str else 'answered']+=1
        if type(x) is dict:
            for k,v in x['five_names'].items() if 'five_names' in x else zip(('undated','other','left','outside','counted'),x['five']): tally['works '+k]+=v
            tally['region counts']+=sum(x['total'].values())
    with tempfile.TemporaryDirectory() as t:
        f=pathlib.Path(t)/'in'; o=pathlib.Path(t)/'out'; f.write_text(''.join(words(*q)+'\n' for q in qs))
        subprocess.run([prog,f,o],check=True,timeout=300,stdout=subprocess.DEVNULL); got=o.read_text().split('\n')[:-1]
    bad=[i for i in range(count) if got[i]!=want[i]]
    print(dict(tally)); print(count,'asked',len(bad),'differ')
    for i in bad[:3]: print(qs[i][0],words(*qs[i])[:600],'\nwant',want[i][:300],'\ngot ',got[i][:300])
if __name__=='__main__': main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
