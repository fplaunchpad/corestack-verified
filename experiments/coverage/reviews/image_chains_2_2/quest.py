"""Made-up questions aimed at the places named in the brief."""
import random
from own import NAMES,DAY,H12
def text(n,rnd):
    out=[]
    dec=lambda v,k:(('-' if v<0 else '')+f'{abs(v)//10**k}.{abs(v)%10**k:0{k}d}')
    def go(i,k,d,q):
        x=n[i]; head='  '*d+f'{k}) '+('root' if q is None else q); tail=' 9 1.5 '+(dec(x[1],6) if x[0]==0 else '1.0')+(' (2)' if q is None else '')+(' *' if x[0]==0 else '')
        out.append(head+tail)
        if x[0]:
            L=dec(x[2],9); go(x[3],2*k,d+1,f'{NAMES[x[1]]} <= {L}'); go(x[4],2*k+1,d+1,f'{NAMES[x[1]]} > {L}')
    go(0,1,0,None); return [ord(c) for c in '\n'.join(out)+'\n']
def tree(r,depth,special):
    n=[]
    def go(d):
        i=len(n); n.append(None)
        if d==0 or r.random()<.2: n[i]=(0,r.choice([r.randrange(-5,60),r.randrange(0,60*10**6),-3,0])); return i
        k=r.choice([0,1,2,3,4,5,6,7,8]+[9,10,11,24,25]*2) if not special else r.choice(special)
        L=r.randrange(-2,60)*10**9 if k>8 or k==7 else r.choice([r.randrange(-10**9,2*10**9),0,2*10**8,5*10**8,285720800000,-10**9])
        if k>8 and r.random()<.5: L=r.randrange(-3,12)*10**9//r.choice([1,2,3,4])
        a=go(d-1); b=go(d-1); n[i]=(1,k,L,a,b); return i
    go(depth); return n
def q(seed):
    r=random.Random(seed); side=r.choice([1,1,1,2,2,3,4]); short=r.choice([0,1,1,1])
    kind=r.randrange(4); y=r.randrange(1971,2030)
    import datetime as D
    base=(D.date(y,r.randrange(1,13),1)-D.date(1970,1,1)).days; dd=D.date(1970,1,1)+D.timedelta(base)
    w=[[0,base,base+r.choice([0,1,2,31]),0,0,0],[1,y,dd.month,r.choice([1,2,3]),0,0],[2,y-(dd.month<7),0,0,0,0],[3,base,base+r.randrange(0,40),r.randrange(1,20),r.randrange(1,20),r.randrange(3)]][kind]
    edges=[base,base+1,base+16,base+28,base+30,base+31,base+59]
    sc=[]
    for _ in range(r.choice([0,1,1,2,2,3,5,9])):
        t=r.choice(edges)*DAY+r.choice([0,-1,0,H12,H12-1,H12+1,r.randrange(DAY),18000000])
        if sc and r.random()<.3: t=r.choice(sc)[0]+r.choice([0,24000,1])
        v=[r.choice([0,1,5,10,1000,2000,40000,65535,r.randrange(65536)]) for _ in range(8)]
        if r.random()<.12: v[r.randrange(8)]=None
        if r.random()<.1: v=[0]*8
        sc.append((t,v))
    ts=set()
    for t,_ in sc:
        for d in r.sample([-H12-1,-H12,-H12+1,0,-5400000,5400000,H12-1,H12,H12+1,-10800000,10800000],r.choice([0,1,2,3,5]) if side<3 else r.choice([0,1,2])): ts.add(max(0,t+d))
    miss=r.choice([0,0,.02,.1]); lean=r.choice([None,None,0,1,2,3]); drop=r.choice([None,None]+list(range(17))); few=r.random()<.3
    we=[]
    for t in sorted(ts):
        big=r.choice([1,1,10**9])
        c=[]
        for j in range(side*side):
            for k in range(17):
                for g in range(4):
                    x=r.choice([r.randrange(-3,12)*10**9,r.randrange(0,5),r.randrange(-10**10,10**10)])
                    if r.random()<miss or (g==lean and r.random()<.7) or (k==drop and r.random()<.5) or (few and j and r.random()<.8 and k in(1,2)): x=None
                    c.append(x)
        we.append((t,c))
    tr=[tree(r,r.randrange(0,4),None) for _ in range(r.choice([1,1,2,3,7]))]
    p=lambda:r.choice([0,10**9,5*10**8,1,10**9-1,r.randrange(10**9)])
    l=w+[p(),p(),short,r.choice([1,1,3,7]),r.choice([1,2,3,10**4,10**6]),side,len(sc)]
    for t,v in sc: l+=[max(0,t)]+v
    l+=[len(we)]
    for t,c in we: l+=[t]+c
    l+=[len(tr)]
    for n in tr:
        if r.random()<.3: s=text(n,r); l+=[-1,len(s)]+s
        else:
            l+=[len(n)]
            for x in n: l+=list(x)
    if r.random()<.12:
        # one fault at a known place, or two
        for _ in range(r.choice([1,2])):
            i=r.choice([1,2,6,7,8,9,10,11,12,13,13+9*len(sc),14+9*len(sc),len(l)-1,len(l)-2,14])
            if i<len(l): l[i]=r.choice([-1,0,5,65536,10**9+1,10**18+1,None,10**13+1])
    return l
