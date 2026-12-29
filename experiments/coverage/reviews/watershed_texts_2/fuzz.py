import random,sys,mine
from ask import ask
R=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1); A14=10**14
def cl(vals,miss=.15): return ('M',R.randint(1,5)) if R.random()<miss else (R.choice(vals) if isinstance(vals,list) else R.randint(*vals),0)
def cs(n,vals,miss=.15): return [x for _ in range(n) for x in cl(vals,miss)]
def q():
    k=R.choice([3,4,5,6,7,8,9,10,11,12,120]); m=R.choice([0,.1,.4,.9])
    if k==3:
        th=R.random()>.05; n=R.randint(0,7) if th else 0; d=R.choice([1,2,3,5,1000]); v=R.choice([[-1,0,1,2],[A14,-A14,A14-1],(-9,9)])
        return [3,R.randint(1,6),R.choice([0,1,-1,A14,-A14]),R.randint(0,d),d,R.randint(0,1),R.randint(0,1),int(th),n]+cs(n,v,m)
    if k==4: return [4,*cl(R.choice([(0,10**10),(0,20),[0,1,10**10]]),.1),*cl(R.choice([(0,A14),(0,20),[0,1,A14]]),.1)]
    if k==5: return [5,R.randint(0,1)]+[x for l in (180,90,180,90) for x in cl([0,1,-1,l*10**9,-l*10**9],m/3)]
    if k==6:
        th=R.random()>.05; n=R.randint(0,9) if th else 0; return [6,R.choice([0,1,2,A14]),R.choice([0,1,2,3,5,10**6]),int(th),n]+cs(n,R.choice([[0,1,2,3],[A14,A14-1]]),m)
    if k==7:
        a=cs(5,R.choice([(0,3),(0,10**6),[0,0,10**6]]),m/6); b=cs(5,R.choice([(0,3),(0,10**6),[0,0,10**6]]),m/6)
        if R.random()<.3: b=[x if i%2 or x=='M' else x*R.choice([1,1,1,1,1]) for i,x in enumerate(a)]
        return [7,R.randint(0,1),R.choice([0,1,2,100,300,693,694,832,833,1000,R.randint(0,1000)]),5,5]+a+b
    if k==8:
        n=R.randint(1,6); v=R.choice([(0,9),(0,A14),[A14,0]]); return [8,R.randint(1,6),R.choice([0,5,20,10**16,A14]),n,*cl(v,m/2)]+cs(n,v,m/2)
    if k==9:
        n=R.randint(0,6); m=m/2; v=R.choice([(-3,6),(1,9),(-A14,A14),[0,1]]); w=R.choice([[0,1,2,3],[2,3],(0,100)]); return [9,R.choice([5,5,4,0,100]),*[R.randint(0,1) for _ in 'ab'],R.choice([0,1,2,A14]),R.randint(0,1),R.randint(0,1),n]+[x for _ in range(n) for x in cs(2,w,m/2)+cs(2,v,m)]
    if k==10: return [10,R.randint(0,1),R.randint(0,1),*cl([-A14,-1,0,1,A14]),*cl([-1,0,1]),*cl([0,1]),*cl([0,1,2,3,4])]
    if k==11:
        W,Fc,Y=R.randint(1,3),R.randint(1,4),R.randint(1,4); S=R.randint(0,3); c=[]
        for _ in range(Fc*Y):
            c+=cs(W,R.choice([[0,0,1],[0],(-5,5)]),m) if R.random()<.7 else ['M',R.choice([1,1,4])]*W
        s=[]
        for _ in range(S): x=R.sample(range(1,Fc+1),R.randint(1,Fc)); s+=[len(x)]+x
        return [11,R.randint(1,W),R.randint(0,1),R.randint(0,1),W,Fc,Y,S]+c+s
    def v(z=m/2):
        if R.random()<z: return ['M','M',R.randint(1,5)]
        a,b=R.choice([(1,2),(2,4),(-1,2),(0,1),(0,7),(3,1),(mine.T300,mine.T300),(-mine.T300,1),(5,3),(10,6)]); return [a,b,0]
    def ent(kd,f=v):
        if kd==0: return f()
        if R.random()<.15: return [0,R.randint(1,5)]
        n=R.randint(0,3); return [1,n]+[x for _ in range(n) for x in f()]
    W=R.randint(0,3)
    if k==12:
        Fn=R.randint(1,4); ks=[R.randint(0,1) for _ in range(Fn)]; P=R.randint(0,3); t=[]
        for _ in range(P):
            n=R.randint(1,3); t+=[R.randint(0,1),n]+[x for _ in range(n) for x in [R.randint(1,Fn),R.randint(1,6)]+v(0)[:2]]
        return [12,R.randint(0,1),W,Fn,P]+ks+t+[x for _ in range(W) for kd in ks for x in ent(kd)]
    pv=[[0,1,4],[-1,0,1],[1,2,3],[1,2,3],None,[-1,0],[3*10**9,3*10**9+1],[3*10**9,3*10**9+1],[5*10**9,5*10**9+1],[0,1],[17,18],[33,34],[99,100]]
    out=[120,R.randint(0,1),W]
    for _ in range(W):
        for i,p in enumerate(pv):
            def f():
                if R.random()<m/3: return ['M','M',R.randint(1,5)]
                return R.choice([[3,10,0],[299,1000,0],[2999999,10**7,0]]) if p is None else [R.choice(p),1,0]
            out+=ent(int(i in(10,11)),f)
    return out
SP=['M','m','7.0','-','+1','--1',-1,0,1,2,3,4,5,6,7,100,101,200,201,1000,1001,10**6,10**6+1,10**10,10**10+1,A14,-A14,A14+1,-A14-1,10**16,10**16+1,90*10**9+1,mine.T300+1,-mine.T300-1,'-0','007']
def spoil(l):
    l=list(l)
    for _ in range(R.choice([1,1,2,2,3])):
        z=R.random(); i=R.randrange(len(l))
        if z<.75: l[i]=R.choice(SP)
        elif z<.85 and len(l)>1: del l[i:i+R.choice([1,2,2,3])]
        else: l[i:i]=[R.choice(SP) for _ in range(R.choice([1,2,2]))]
        if not l: l=[3]
    return l
if __name__=='__main__':
    n=int(sys.argv[3]); prog=sys.argv[1]; bad=0; cnt={}
    lines=[]
    for i in range(n):
        x=q(); x=spoil(x) if i%2 else x; 
        if x[0]==12 and len(x)>3 and x[3]==0 and isinstance(x[2],int) and x[2]>1000: x[2]=1000
        lines.append(' '.join(map(str,x)))
    got=ask(prog,lines)
    assert len(got)==n
    for l,g in zip(lines,got):
        w=mine.text(mine.ans(l)); s=l.split()[0]; key=(w if len(w)<3 else 'answer'); cnt[key]=cnt.get(key,0)+1
        if w!=g:
            bad+=1
            if bad<6: print('DIFF',l[:300],'\n want',w[:300],'\n got ',g[:300])
    print(n,'asked',bad,'differ',cnt)
