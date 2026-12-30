"""My own reading of rule_1.md sections 1-4 and 9. Values: int/Fraction, missing = 'M1'..'M5' strings."""
from fractions import Fraction as Q
import random, subprocess, sys, os
miss=lambda v:isinstance(v,str)
def firstm(it): return next((v for v in it if miss(v)),None)
def pairs(l,gaps):            # returns used list, reason or None
    ok=[(x,y) for x,y in l if not miss(x) and not miss(y)]
    if not l: return ok,'M5'
    lost=firstm(v for p in l for v in p)
    if lost and (gaps=='strict' or not ok): return ok,lost
    return ok,None
def total(l,g): ok,r=pairs(l,g); return r or sum(x*y for x,y in ok)
def mean(l,g):
    ok,r=pairs(l,g); w=sum(y for _,y in ok)
    return r or ('M5' if w==0 else Q(sum(x*y for x,y in ok),1)/w)
def kk(l): return len(pairs(l,'skip')[0])
def one(l): return [(x,1) for x in l]
def rnd(v,s=1): return v if miss(v) else (lambda z:(z.numerator*2+z.denominator)//(2*z.denominator))(Q(v)*s)
def test(v,f): return v if miss(v) else int(f(v))
def fail(v,u): return 0 if miss(v) and u=='fails' else v
def ratios(l,g):
    ok,r=pairs(l,g); z=[Q(x,y) for x,y in ok if y>0]
    return r or (sum(z,Q(0))/len(z) if z else 'M5')
def trend(l,g,crit):
    ok,r=pairs(one(l),g); v=[x for x,_ in ok]; n=len(v)
    if r: return r
    if n<5: return 'M5'
    S=0
    for j in range(n):
        for i in range(j): S+=(v[i]<v[j])-(v[i]>v[j])
    V=n*(n-1)*(2*n+5)
    for t in {x:v.count(x) for x in v}.values(): V-=t*(t-1)*(2*t+5)
    return 0 if S==0 or 18*(abs(S)-1)**2*10**8<=crit*V else (S>0)-(S<0)
def s2(gaps,absent,single,W):
    W=[[a]+[0 if absent=='zero' and v=='M2' else v for v in r] for a,*r in W]; F=[]
    for w in W: F.append((total(one(w[4:8]),'strict'),total(one([w[11],w[13],w[14]] if single=='kharif' else w[11:15]),'strict')))
    L=[[(w[i],w[0]) for w in W] for i in (1,2,3)]+[[(f[0],w[0]) for f,w in zip(F,W)]]+[[(w[i],w[0]) for w in W] for i in (8,9,10)]+[[(f[1],w[0]) for f,w in zip(F,W)]]
    return [rnd(mean(l,gaps)) for l in L]+[('n',kk(l)) for l in L]+[v for f in F for v in f]
def s3(gaps,unknown,weeks,edge,later,often,spell,among,W):
    en=lambda e:(lambda v:v>weeks) if e=='above' else (lambda v:v>=weeks); H=[]
    for a,ys in W:
        wk=[total(one(y[:2]),'strict') for y in ys]; t=one([test(v,en(edge)) for v in wk]); c=total(t,gaps); d=one([y[2] for y in ys]); m=mean(d,gaps)
        f=test(c,lambda v:v>=often); g=test(m,lambda v:v>=spell)
        both=1 if f==1 and g==1 else 0 if f==0 or g==0 else fail(firstm((f,g)),unknown)
        any_=1 if f==1 or g==1 else 0 if f==0 and g==0 else fail(firstm((f,g)),unknown)
        ok=pairs(d,'skip')[0]
        H.append((a,wk,both,any_,c,kk(t),m if miss(m) else sum(x for x,_ in ok),m if miss(m) else len(ok)))
    P=[(h[2],h[0]) for h in H]; Y=[]
    for j in range(len(W[0][1])):
        l=[]
        for h in H:
            if among=='one' and h[3]==0: continue
            l.append((h[3] if among=='one' and miss(h[3]) else test(h[1][j],en(later)),h[0]))
        Y.append(l)
    return [total(P,gaps),rnd(mean(P,gaps),10**6)]+[rnd(mean(l,gaps),10**6) for l in Y]+[('n',kk(l)) for l in Y]+[v for h in H for v in (h[2],h[3],h[4],('n',h[5]),h[6],h[7])]
def s4(gaps,unknown,crit,c,d,dry,W):
    H=[]
    for a,ys in W:
        se=[]
        for i in (0,1):
            l=[(y[i],y[2]) for y in ys]
            if dry=='zero': l=[(0,1) if not miss(x) and v==0 else (x,v) for x,v in l]
            se.append(ratios(l,gaps))
        t=trend([y[2] for y in ys],gaps,crit); T=[test(v,lambda v:v*d>c) for v in se]+[test(t,lambda v:v!=-1)]
        T=[fail(v,unknown) for v in T]; s=firstm(T) or 34*T[0]+33*T[1]+33*T[2]; H.append((a,s,s if miss(s) else int(s==100),*se,t))
    P=[(h[2],h[0]) for h in H]
    return [rnd(mean(P,gaps),10**6),total(P,gaps)]+[v for h in H for v in h[1:3]]+[('n',kk(P))]+[v for h in H for v in (rnd(h[3],10**6),rnd(h[4],10**6),h[5])]
def show(l): return ' '.join(['0']+[str(v[1]) if isinstance(v,tuple) else f'M {v[1]}' if miss(v) else f'{v} 0' for v in l])
def w(v): return f'M {v[1]}' if miss(v) else f'{v} 0'
G={'strict':0,'skip':1,'missing':0,'zero':1,'both':0,'kharif':1,'open':0,'fails':1,'at_least':0,'above':1,'all':0,'one':1,'out':0}
def ask(sec,args,W):
    if sec==2: return ' '.join(map(str,[2,299,len(W),0]+[G[a] for a in args]))+' '+' '.join(w(v) for r in W for v in r), show(s2(*args,W))
    Y=len(W[0][1]); return ' '.join(map(str,[sec,{3:317,4:320}[sec],len(W),Y]+[G.get(a,a) for a in args]))+' '+' '.join(w(v) for a,ys in W for v in [a]+[z for y in ys for z in y]), show((s3 if sec==3 else s4)(*args,W))
def make(n,seed):
    r=random.Random(seed); out=[]
    for i in range(n):
        p=r.choice([0,.03,.15,.6]); W=r.randint(1,7); ch=r.choice
        c=lambda *vals:'M%d'%r.randint(1,5) if r.random()<p else ch(vals)
        a=lambda:c(0,1,2,3,7,10**r.randint(0,14))
        g=ch(['strict','skip']); u=ch(['open','fails']); sec=2+i%3
        if sec==2:
            args=(g,ch(['missing','zero']),ch(['both','kharif'])); P=[]
            for _ in range(W):
                no=[r.random()<.3,r.random()<.3]; P.append([a()]+['M2' if no[k//7] else c(0,1,3,r.randint(0,10**6),10**6) for k in range(14)])
        elif sec==3:
            Y=r.randint(1,12); wk=ch([0,1,4,5,5,99,100]); sp=ch([0,1,2,2,3,10**14]); args=(g,u,wk,ch(['at_least','above']),ch(['at_least','above']),ch([0,1,2,3,Y]),sp,ch(['one','all']))
            P=[(a(),[[c(0,wk//2,min(100,wk//2+1),wk),c(0,(wk+1)//2,min(100,wk//2+1)),c(max(0,sp-1),sp,min(10**14,sp+1),0)] for _ in range(Y)]) for _ in range(W)]
        else:
            Y=ch([3,4,5,5,6,7,10,14]); d=ch([1,2,3,7,100,1000]); cc=r.randint(0,d); args=(g,u,ch([0,384145882,384145882,270554345,10**9]),cc,d,ch(['out','zero'])); P=[]
            for _ in range(W):
                kind=ch('udtr0'); ys=[]
                for j in range(Y):
                    y=max(0,{'u':j,'d':Y-j,'t':j//2,'r':r.randint(0,4),'0':0}[kind]+ch([0,0,0,1]))*d
                    f=lambda:max(0,min(10**14,y*cc//d+ch([0,0,1,-1,3]))); ys.append(['M%d'%r.randint(1,5) if r.random()<p else v for v in (f(),f(),y)])
                P.append((a(),ys))
        out.append((*ask(sec,args,P),(sec,args,P)))
    return out
def run(prog,lines,d=os.environ.get('TMPDIR')):
    open(d+'/i','w').write('\n'.join(lines)+'\n'); subprocess.run([prog,d+'/i',d+'/o'],check=True,capture_output=True); return open(d+'/o').read().split('\n')[:-1]
if __name__=='__main__':
    q=make(int(sys.argv[2]),int(sys.argv[3])); got=run(sys.argv[1],[x[0] for x in q]); bad=[(x,g) for x,g in zip(q,got) if x[1]!=g]; print(len(q),len(got),'differ',len(bad))
    for x,g in bad[:4]: print(x[0][:400],'\nmine',x[1][:300],'\nprog',g[:300])
