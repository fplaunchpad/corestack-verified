"""The rule once more, written from rule_2.md by this reviewer, against the built program: many equal keys, three and more lines of one key. oracle.py PROG SEEDS"""
import random,subprocess,sys,pathlib
from fractions import Fraction as F
from math import floor
M=-10**12; H=pathlib.Path(__file__).parent
R=lambda a,b: floor(F(a,b)+F(1,2))
def cell(L,k,j,low=True):
    if L is None: return M,1
    if k==M or k<1: return M,7
    v=[x[1+j] for x in L if x[0]==k]
    if not v: return M,2
    if len(set(v))>1: return M,3
    return (M,4) if v[0]==M else (v[0],0)
def gaps(c,skip,f):
    n=len(c); good=[x for x in c if x[1]==0]; k=len(good)
    if n==0: return (M,5),0
    bad=[x[1] for x in c if x[1]]
    if bad and not(skip and k): return (M,bad[0]),k
    return f(good),k
def st(L,k): return 1 if L is None else 7 if k<1 else 0 if any(x[0]==k for x in L) else 2
def s3(Fn,rows,L):
    s=[st(L,k) for k in rows]; vs={k for k in rows if k>=1}; mv={k for k in vs if st(L,k)==0}
    cov=lambda a,b:(M,1) if L is None else (M,5) if b==0 else (R(10**6*a,b),0)
    o=[len(rows),sum(k<1 for k in rows),s.count(0),*cov(s.count(0),len(rows)),len(vs),len(mv),*cov(len(mv),len(vs)),0 if L is None else len({x[0] for x in L}-set(rows))]
    for k,t in zip(rows,s): o+=[t]+[v for j in range(Fn) for v in cell(L,k,j)]
    return o
def s4(q,ks,L):
    o=[]
    for k in ks:
        c=[cell(L,k,j) for j in range(10)]; kn=sum(x[1]==0 for x in c); d=[(0,0) if q and x[1]==4 else x for x in c]
        for a,b in((0,2),(2,4),(4,6),(6,8),(8,10),(0,4),(4,10),(0,10)):
            bad=[x[1] for x in d[a:b] if x[1]]; o+=[M,bad[0]] if bad else [sum(x[0] for x in d[a:b]),0]
        o.append(kn)
    return o
def s6(each,skip,ppl,rows,L):
    o=[]; gs=sorted({g for _,g in rows}-{M})+([M] if any(g==M for _,g in rows) else [])
    for g in gs:
        r=[v for v,h in rows if h==g]; p=[]; seen=set()
        for v in r:
            if each or v<1 or v not in seen: p.append(v)
            seen.add(v)
        A,ka=gaps([cell(L,v,0) for v in p],skip,lambda z:(sum(x[0] for x in z),0))
        if ppl:
            c=[]
            for v in p:
                x,q=cell(L,v,1),cell(L,v,2); c.append((M,x[1]) if x[1] else (M,q[1]) if q[1] else ((x[0],q[0]),0))
            f=lambda z:(M,5) if sum(x[0][1] for x in z)==0 else (R(sum(x[0][0]*x[0][1] for x in z),sum(x[0][1] for x in z)),0)
        else: c=[cell(L,v,1) for v in p]; f=lambda z:(R(sum(x[0] for x in z),len(z)),0)
        X,kx=gaps(c,skip,f); cl=[cell(L,v,3) for v in p]
        o+=[g,len(r),len(p),sum(st(L,v)==0 for v in p),*A,ka,*X,kx]+[sum(x==(i,0) for x in cl) for i in(1,2,3)]+[sum(x[1]!=0 for x in cl)]
    return o
def s7(W,fr,least,A,T):
    o=[]; col=any(cell(A,w,0)[1]==0 for w in range(1,W+1))
    for w in range(1,W+1):
        a,b=cell(A,w,0),cell(A,w,1); c=[a,b,a if a[1]==0 else b,a if col else b][fr]; t=cell(T,w,0); o+=c
        for S in((0,1,3),(0,3)): o+=(M,c[1]) if c[1] else (0,0) if c[0]<=least else (M,t[1]) if t[1] else (int(t[0] in S),0)
    return o
def lay(L): return [0] if L is None else [1,len(L)]+[v for x in L for v in x]
def made(r):
    k=r.choice((3,4,6,7)); keys=r.choice(([1,2],[1,2,3,4,5,6],[10**9,7,8,999999999])); n=r.choice((0,1,3,9,30)); key=lambda:r.choice(keys); no=r.random()<.08
    def L(f): return None if no else [[key(),*f()] for _ in range(n)]
    same=r.random()<.6
    def v(l,h): return M if r.random()<.15 else r.choice((l,l,h)) if same else r.randint(l,h)
    row=lambda:r.choice((M,0,-5,key(),key(),key(),key(),key()))
    if k==3:
        f=r.randint(0,3); T=L(lambda:[v(-9,10**18) for _ in range(f)]); q=[row() for _ in range(r.randint(0,12))]; return [3,f,0,0,0,1,len(q),*q]+([0] if T is None else [1,len(T)]+[z for x in T for z in(x[0],f,*x[1:])]), s3(f,q,T)
    if k==4: T=L(lambda:[v(0,10**7) if r.random()<.5 else 3 for _ in range(10)]); q=[key() for _ in range(r.randint(0,4))]; u=r.randint(0,1); return [4,u,0,0,0,1,len(q),*q]+lay(T), s4(u,q,T)
    if k==6: T=L(lambda:[v(0,10**8),v(0,10**6),v(0,3),v(1,3)]); g=[M,1,2,10**9]; q=[(row(),r.choice(g)) for _ in range(r.randint(0,14))]; e=[r.randint(0,1) for _ in range(3)]; return [6,*e,0,1,len(q),*[z for x in q for z in x]]+lay(T), s6(*e,q,T)
    A=L(lambda:[v(3,9),v(3,9)]); T=None if r.random()<.1 else [[key(),v(0,3)] for _ in range(n)]; W=r.randint(1,7); fr=r.randint(0,3); le=r.randint(2,9); return [7,W,fr,le,0]+lay(A)+lay(T), s7(W,fr,le,A,T)
bad=0
for s in range(int(sys.argv[2])):
    r=random.Random(s); Q=[made(r) for _ in range(5000)]; (H/'o.in').write_text(''.join(' '.join(map(str,q))+'\n' for q,_ in Q)); subprocess.run([sys.argv[1],H/'o.in',H/'o.out'],check=True,capture_output=True)
    for (q,w),l in zip(Q,(H/'o.out').read_text().splitlines()):
        if l!=' '.join(map(str,[0]+w)): bad+=1; bad<4 and print('DIFFERS',q,'\n got',l,'\n mine',w)
print(5000*int(sys.argv[2]),'questions',bad,'differ')
