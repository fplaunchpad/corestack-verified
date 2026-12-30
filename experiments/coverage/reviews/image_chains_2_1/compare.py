import sys,random,collections
sys.path.insert(0,sys.argv[1]); from mine import *
R=random.Random(int(sys.argv[3])); prog=sys.argv[2]; N=int(sys.argv[4])
def fv(q,s,k):
    """a limit at or next to the feature"""
    B1,B2,B3,B4,B5,B6,B7,T=[x or 0 for x in s[1:]]
    f=[F(math.isqrt(10**20*max(0,(2*B5+1)**2-8*(B5-B4))),10**10),frac(B5,B6),frac(B5,B4),frac(B3,B5),F(3,2)*(B5-B4)/(B5+B4+F(1,2)),frac(B6,B5),frac(B5,B7),F(356*B1+130*B2+373*B3+85*B4+72*B5-18,1016),F(341802,10**8)*T+149]
    if k==0: return math.floor((2*B5+1-f[0])/2*10**9)
    if k<9: return math.floor(f[k]*10**9)
def mk():
    side=R.choice([1,1,2,2,3,4]); ms=R.choice([.0,.1,.3,.6]); small=R.random()<.6
    y,m=R.randint(1970,2030),R.randint(1,12); d0=day(y,m)
    k=R.randrange(4)
    w={0:[0,d0,min(d0+R.choice([0,1,31,365]),TOP),0,0,0],1:[1,y,m,R.randint(1,14),0,0],2:[2,y,0,0,0,0],3:[3,d0,d0+R.randint(0,60),R.randint(1,40),R.randint(1,40),R.randint(0,2)]}[k]
    base=windows(w); a,b=R.choice(base) if base else (d0,d0+1)
    def st():
        x=R.random()
        if x<.35: return max(0,R.choice([a,b])*DAY+R.choice([-1,0,1]))
        return max(0,R.randint(a,max(a,b))*DAY+R.choice([0,5*H,DAY-1,R.randrange(DAY)]))
    P=lambda: None if R.random()<ms/5 else (R.randint(0,4) if small else R.choice([0,65535,R.randint(5000,30000)]))
    sc=[[st()]+[P() for _ in range(8)] for _ in range(R.choice([0,1,2,3,5]))]
    if sc and R.random()<.2: sc.append(R.choice(sc))
    times=set()
    for s in sc:
        for _ in range(R.randint(0,4)): times.add(max(0,s[0]+R.choice([-12*H-1,-12*H,-12*H+1,0,12*H-1,12*H,R.randint(-12*H,12*H)])))
    if not sc: times={R.randrange(10**13)}
    hi=R.choice([3,3,10**10,E18])
    gone=[[[R.random()<ms/4 for _ in range(side*side)] for _ in range(4)] for _ in range(17)]
    base_=[R.randint(-hi,hi) for _ in range(17)]; vary=R.random()<.8
    def V(k,c,j): return None if gone[k][c][j] or R.random()<ms/6 else (R.randint(-hi,hi) if vary else base_[k])
    we=[[t,[[[V(k,c,j) for j in range(side*side)] for c in range(4)] for k in range(17)]] for t in sorted(times)]
    q=dict(w=w,right=R.choice([0,10**9,5*10**8,R.randint(0,10**9),R.randint(0,10**9)]),up=R.choice([0,10**9,5*10**8,250000000,R.randint(0,10**9)]),short=R.choice([0,1,1]),a=R.choice([1,1,7,1000,10**9]),b=R.choice([1,2,3,10**4,10**6,R.randint(1,10**9)]),side=side,scenes=sc,weather=we)
    def lim(f):
        s=R.choice(sc) if sc else [0]*9
        if f<9: return fv(q,s,f)+R.choice([-1,0,0,1])
        o=[v for x in we for c in x[1][f-9] for v in c if v is not None] or [0]
        z=R.random()
        return max(-E18,min(E18,(R.choice(o) if z<.4 else sum(R.choices(o,k=4))//4)+R.choice([-1,0,1])))
    def tr(depth):
        L=lambda:R.choice([R.randint(-10**9,10**9),R.randint(0,5),R.randint(0,10**7),R.choice([1,2])*10**6])
        n=[None]; todo=[(0,depth)]
        while todo:
            i,d=todo.pop(R.randrange(len(todo)))
            if d==0 or R.random()<.1: n[i]=[L()]; continue
            f=R.randrange(26); j=len(n); n+= [None,None]; x=[j,j+1]
            if R.random()<.5: x.reverse()
            n[i]=[f,lim(f),*x]; todo+=[(j,d-1),(j+1,d-1)]
        return n
    def tx(n):
        def dc(v,k):
            s=str(abs(v)).rjust(k+1,'0'); z=s[:-k]+'.'+s[-k:]
            if R.random()<.5: z=z.rstrip('0').rstrip('.')
            return ('-' if v<0 else '')+z
        num=lambda:R.choice(['7','1.5','3.','.5','0.25']); out=[]
        def rec(i,k,d,cond):
            x=n[i]; lf=len(x)==1; val=dc(x[0],6) if lf else num()
            out.append(('1) root %s %s %s (%s)'%(num(),num(),val,num()) if k==1 else '  '*d+f'{k}) {cond} {num()} {num()} {val}')+(' *' if lf else ''))
            if not lf:
                l=dc(x[1],9); rec(x[2],2*k,d+1,f'{NAMES[x[0]]} <= {l}'); rec(x[3],2*k+1,d+1,f'{NAMES[x[0]]} > {l}')
        rec(0,1,0,''); return '\n'.join(out)+'\n'
    q['trees']=[tr(R.choice([0,1,1,2,3,4])) for _ in range(R.choice([1,1,2,3,7]))]
    q['trees']=[tx(t) if R.random()<.3 else t for t in q['trees']]
    return q
def spoil(q):
    for _ in range(R.choice([1,1,2,3])):
        z=R.randrange(12)
        if z==0: q['w']=R.choice([[0,5,4,0,0,0],[0,-1,4,0,0,0],[0,0,TOP+1,0,0,0],[0,TOP,TOP,0,0,0],[1,2199,11,1,0,0],[1,2199,11,2,0,0],[1,2199,12,0,0,0],[1,2199,12,1,0,0],[1,2000,0,1,0,0],[1,2000,13,1,0,0],[1,2000,1,0,0,0],[1,1990,1,1001,0,0],[1,1990,1,1000,0,0],[1,2190,1,1001,0,0],[1,1969,1,1,0,0],[2,2198,0,0,0,0],[2,2199,0,0,0,0],[2,1969,0,0,0,0],[3,0,1000,1,1,1],[3,0,999,1,1,1],[3,0,999,1,1,0],[3,TOP-3,TOP,1,2,1],[3,TOP-3,TOP,1,2,2],[3,TOP-3,TOP,1,2,0],[3,0,9,0,1,0],[3,0,9,1,367,0],[3,0,9,366,366,0],[3,0,5,7,9,2],[3,83000,TOP,1,2,1],[3,83000,TOP,1,2,2]])
        if z==1 and q['scenes']: s=R.choice(q['scenes']); s[R.randint(1,8)]=R.choice([-1,65536,65535,None])
        if z==2 and q['scenes']: R.choice(q['scenes'])[0]=R.choice([-1,10**13,10**13+1])
        if z==3 and len(q['weather'])>1: q['weather'].insert(0,q['weather'].pop())
        if z==4 and q['weather']: w=R.choice(q['weather']); R.choice(R.choice(w[1]))[0]=R.choice([E18,-E18,E18+1,-E18-1])
        if z==5: q[R.choice(['right','up'])]=R.choice([-1,10**9+1])
        if z==6: q['trees']=R.choice([[],q['trees']+[[[10**9]]],[[[10**9+1]]],[[[-10**9-1]]],[[[1]]]*1001,[[[1]]]*1000,[[]],[[[2,0,1,1],[5]]],[[[2,0,1,2],[5],[6],[7]]],[[[26,0,1,2],[5],[6]]],[[[25,0,1,2],[5],[6]]],[[[2,E18+1,1,2],[5],[6]]],[[[-1,0,1,2],[5],[6]]],[[[2,0,0,2],[5],[6]]],['1) root 1 1 2 (3) *'],['1) root 1 1 2 (3) *\n'],['1) root 1 1 2 (3)\n']])
        if z==7: q[R.choice('ab')]=R.choice([0,10**9+1,-1])
        if z==8 and not q['weather']: q['side']=R.choice([0,5,-1])
        if z==9: q['scenes']=[list(R.choice(q['scenes'] or [[0]*9])) for _ in range(R.choice([100,101]))]
        if z==10: q['weather']=[[t,[[[0]*q['side']**2]*4]*17] for t in range(R.choice([1000,1001]))] if R.random()<.1 else q['weather']
        if z==11 and q['trees']:
            t=R.choice(q['trees'])
            if isinstance(t,str):
                i=R.randrange(len(t)); q['trees']=[t[:i]+R.choice(['',' ','0','\n','*','>','-','.',t[i]*2])+t[i+1:]]
    return q
import tempfile
c=collections.Counter(); qs=[]
for i in range(N):
    q=mk()
    if i%4==3: q=spoil(q)
    qs.append(q)
with tempfile.TemporaryDirectory() as t: got=run(prog,qs,t)
assert len(got)==len(qs); bad=[]
for q,g in zip(qs,got):
    a=answer(q); c['refused %d'%a[0] if a[0] else 'figure' if any(a[2::4][i]==0 for i in range(len(a[2::4]))) else 'answered, no figure']+=1
    if show(a)!=g: bad.append((len(line(q)),line(q),show(a),g))
print(dict(sorted(c.items())),'differ',len(bad))
for b in sorted(bad)[:3]: print(b[1][:1500],'\n mine',b[2][:300],'\n prog',b[3][:300])
