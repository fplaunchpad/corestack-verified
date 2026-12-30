import random,subprocess,sys,signal
from fractions import Fraction as F
from mine import *
signal.alarm(560)
seed,N,P=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
R=random.Random(seed); from collections import Counter
def ring(cx,cy,s,kind):
    g=lambda:R.choice([R.randint(-s,s),R.randint(-4,4)*(s//4)])
    if kind=='rect':
        w,e=sorted((g(),g()));a,b=sorted((g(),g())); r=[(w,a),(e,a),(e,b),(w,b)]
        if R.random()<.5:r=r[::-1]
    elif kind=='poly': r=[(g(),g()) for _ in range(R.choice([3,3,4,5,6,7]))]
    elif kind=='thin': 
        w,a=g(),g(); t=max(1,s//R.choice([5,50,10**6])); r=[(w,a),(w+s,a),(w+s,a+t),(w,a+t)] if R.random()<.5 else [(w,a),(w+t,a),(w+t,a+s),(w,a+s)]
    elif kind=='few': r=[(g(),g()) for _ in range(R.randint(0,2))]
    elif kind=='eight': r=[(-s,-s),(s,s),(s,-s),(-s,R.choice([s,s//2,s-1]))]
    elif kind=='twice': r=[(-s,-s),(s,-s),(s,s),(-s,s)]*2
    k=R.random()
    if r and k<.1: r=r+[r[0]]
    return [(cx+x,cy+y) for x,y in r]
C=Counter(); qs=[];A=[]
for i in range(N):
    s=R.choice([1,3*10**9,10**11,3*10**11,10**12,5*10**12,10**14,10**15,R.randint(1,10**15)]) if R.random()<.35 else R.choice([4*10**10,10**11,15*10**10,3*10**11,10**12])
    cx=R.choice([0,-77*U,77*U,R.randint(-179*U,179*U),180*U-s,-180*U+s]); cy=R.choice([0,-23*U,R.randint(-59*U,59*U),60*U-s,-60*U+s,int(F('13.5')*U)])
    if R.random()<.01: cx=180*U-s+1
    K=['rect']*6+['poly']*6+['thin','thin','few','eight','twice']
    o=[]
    for _ in range(R.choice([1,1,1,2,2,3])):
        p=[ring(cx,cy,s,R.choice(K))]
        for _ in range(R.choice([0,0,1,2])):
            z=max(1,s//R.choice([1,2,3])); p.append(ring(cx+R.randint(-1,1)*(s//4),cy,z,R.choice(K)))
        o.append(p)
    if R.random()<.02:o.append([])
    maps=[]
    for _ in (0,1):
        px=[max(1,min(U,R.choice([s,s//2,s//3,2*s//5,2*s,s//4*2,300000000000 if s<10**12 else s]))) for _ in (0,1)]
        nr,nc=R.randint(0,5),R.randint(0,5)
        x0=cx-R.choice([0,s,px[0]*nc//2,s//2,R.randint(0,2*s)]); y0=cy+R.choice([0,s,px[1]*nr//2,s//2,R.randint(0,2*s)])
        if R.random()<.03:x0+=10*s
        v=lambda:R.choice([None,0,-5,-3,7,7,6,R.randint(-U,U),U,-U])
        few=R.random()<.3
        x0=max(-180*U,min(180*U,x0)); y0=max(-60*U,min(60*U,y0))
        maps.append((x0,y0,*px,[[ (None if few and R.random()<.8 else v()) for _ in range(nc)] for _ in range(nr)]))
    take=R.choice([0,0,1]); grow=R.choice([15000,0,1,1000000,R.randint(0,10**6),max(0,min(10**6,s*110//10**12))]); small=9000000
    c=centre(o)
    if c and abs(c[1])<=60*10**9:
        kx,ky=scales(c[1]); ar=area(o)*kx*ky/100/U**2
        small=R.choice([9000000,min(10**17,math.floor(ar)),min(10**17,math.floor(ar)+1),10**17,0,min(10**17,math.ceil(ar))])
        if R.random()<.3 and s<10**13:   # margin exactly at a centre
            m=maps[0]; e=R.choice([e for p in o for r in p for e in edges(r)] or [((cx,cy),(cx,cy))])[0]
            d=abs(F(2*m[0]+m[2],2)-e[0])*kx/U; grow=max(0,min(10**6,math.floor(d)+R.choice([0,1]))); small=10**17
    if R.random()<.01: small=R.choice([-1,10**17+1]) 
    if R.random()<.01: grow=R.choice([-1,10**6+1])
    if R.random()<.01 and maps[1][4]: maps[1][4][-1].append(1)
    if R.random()<.02: maps[1]=(*maps[1][:2],R.choice([0,U+1,U]),*maps[1][3:])
    if R.random()<.02 and maps[0][4] and maps[0][4][0]: maps[0][4][0][0]=R.choice([U+1,-U-1])
    a=answer(grow,small,take,o,maps); A.append(a); qs.append(line(grow,small,take,o,maps))
    f=a.split(); C['refused '+f[0] if f[0]!='0' else 'answered']+=1
    if f[0]=='0':
        C['margin']+=f[8]!='0' ; C['none1']+=f[2]=='0'; C['taken']+=f[2]!='0'; C['area0']+=f[7]=='0';C['touched' if take else 'centre']+=1; C['holes']+=any(len(p)>1 for p in o); C['parts']+=len(o)>1
        if f[8]!='0' and take==0: C['margin adds']+=answer(0,small,take,o,maps).split()[1:7]!=f[1:7]
open(f'{P}.in','w').write('\n'.join(qs)+'\n')
subprocess.run([sys.argv[4],f'{P}.in',f'{P}.out'],check=True,timeout=120,stdout=subprocess.DEVNULL)
B=open(f'{P}.out').read().splitlines()
bad=[i for i in range(N) if A[i]!=B[i]]
print(C,len(B),'differ',len(bad)); 
for i in bad[:5]: print(qs[i][:600],'\n mine',A[i],'\n prog',B[i])
