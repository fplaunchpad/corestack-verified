"""The reviewer's own reading of sections 1 to 3 of rule_7.md. mine.py PROGRAM COUNT SEED"""
import random, subprocess, sys, pathlib, collections, os
from fractions import Fraction as F
from math import isqrt
M=None; G=10**9
NAMES='Size Window Day Rain Band Quality Weight Least Scale'.split(); CODE={x:11+i for i,x in enumerate(NAMES)}
def win_ok(w): d,e=w; return 0<=d<=84005 and 0<=e<=84005 and 1<=e-d<=366
def days_ok(l): return all(0<=d<=84004 for d in l) and all(l[i]>l[i-1] for i in range(1,len(l)))
def rain(q):
    C,D=q['cells'],q['days']
    if not(1<=len(C)<=1000 and len(D)<=84005 and 1<=len(q['past'])<=200): return [11]
    if not all(win_ok(w) for w in q['past']+[q['now']]): return [12]
    if not days_ok([d for d,_ in D]): return [13]
    if any(v is not M and not 0<=v<=10**7 for _,l in D for v in l): return [14]
    if any(not 1<=w<=G for w in C): return [17]
    if not 2<=q['least']<=200: return [18]
    a,b=q['a'],q['b']
    if not(1<=a<=G and 1<=b<=G and a<=1000*b): return [19]
    T={d:(M if M in l else sum(w*v for w,v in zip(C,l))) for d,l in D}
    def tot(w):
        l=[T.get(d) for d in range(*w)]; return M if M in l else sum(l)
    x=tot(q['now']); p=[tot(w) for w in q['past']]; k=[v for v in p if v is not M]; tail=[len(k),len([v for v in k if v>0])]
    if x is M: return [0,M,1]+tail
    if len(k)<len(p): return [0,M,2]+tail
    if len(p)<q['least']: return [0,M,3]+tail
    if max(p)==min(p): return [0,M,4]+tail
    n=len(p); m=F(sum(p),n); V=sum((v-m)**2 for v in p)/(n-q['less'])
    # nearest(z a/b), a half up: floor(z a/b + 1/2). z a / b = sign * sqrt(r).
    r=(x-m)**2/V*F(a,b)**2; s=4*r   # 2|z a/b| = sqrt(s);  floor((sign*sqrt(s)+1)/2)
    f=isqrt(s.numerator*s.denominator)//s.denominator    # floor sqrt(s)
    exact=F(f)*f==s
    y=f if x>=m else (-f if exact else -f-1)              # floor(sign*sqrt(s))
    return [0,(y+1)//2,0]+tail
def green(q):
    W,S,P=q['windows'],q['starts'],q['pixels']
    if len(S)>5000 or not 1<=len(P)<=1000 or not 1<=len(W)<=200 or len(P)*len(S)>10**6: return [11]
    if not all(win_ok(w) for w in W) or not(q['inside']=='start' or 1<=q['inside']<=8): return [12]
    if not days_ok(S): return [13]
    if any(v is not M and not -32768<=v<=32767 for v in [q['lo'],q['hi']]+[v for _,l in P for s in l for v in s[:3]]) or q['lo']>q['hi']: return [15]
    if any(s[3] is not M and not 0<=s[3]<=65535 for _,l in P for s in l): return [16]
    if any(not 1<=w<=G for w,_ in P): return [17]
    if not 1<=q['least']<=200: return [18]
    if not(1<=q['a']<=G and 1<=q['b']<=G): return [19]
    def idx(u,v):
        for z in (u,v):
            if z is M or z<q['lo'] or z>q['hi']: return M
        if u+v==0: return F(0) if q['zero'] else M
        return F(u-v)/(u+v)
    def member(w,f):
        if q['inside']=='start': return f in range(*w)
        return len(set(range(f,f+8))&set(range(*w)))>=q['inside']
    clear=lambda z: z is not M and z&4==0 and z&1024==0 and z&3 in(0,3)
    mem=[[i for i,f in enumerate(S) if member(w,f)] for w in W]
    Sx=F(0);K=C=0
    for wt,l in P:
        conds=[];cl=False
        for which in (0,1):
            vals=[]
            for im in mem:
                have=[(idx(l[i][1],l[i][0]) if which==0 else idx(l[i][2],l[i][1]) if q['third'] else idx(l[i][1],l[i][2]),clear(l[i][3])) for i in im]
                have=[h for h in have if h[0] is not M]; good=[h for h in have if h[1]]; cloudy=False
                if q['clouds']==2: use=have
                elif good: use=good
                elif q['clouds']==0: use=have; cloudy=bool(have)
                else: use=[]
                use=[h[0] for h in use]
                vals.append((M if not use else sum(use,F(0))/len(use) if q['mean'] else max(use),cloudy))
            s,cs=vals[-1]; cl|=cs
            rng=[v for v,c in vals if v is not M and not(q['leave'] and c)]
            if s is M or len(rng)<q['least']: conds.append(M)
            elif len(set(rng))==1: conds.append(F(0) if q['flat'] else M)
            else: conds.append(sorted([F(0),(s-min(rng))/(max(rng)-min(rng)),F(1)])[1])
        t=[c for c in conds if c is not M]; c=min(t) if len(t)==2 or (t and not q['none']) else M
        if c is not M: Sx+=wt*c;K+=wt;C+=wt*cl
    if K==0: return [0,M,1,0,0]
    v=100*Sx/(sum(w for w,_ in P) if q['gone'] else K)*q['a']/q['b']
    return [0,(v+(F(1,2) if q['near'] else 0)).__floor__(),0,K,C]
def line(k,q):
    fl=lambda l:[y for x in l for y in x]
    if k==1: return [1,q['least'],q['less'],q['a'],q['b'],*q['now'],len(q['past']),*fl(q['past']),len(q['cells']),*q['cells'],len(q['days']),*fl([d,*l] for d,l in q['days'])]
    return [2,*([0] if q['inside']=='start' else [1,q['inside']]),q['third'],q['lo'],q['hi'],q['zero'],q['clouds'],q['mean'],q['leave'],q['least'],q['flat'],q['none'],q['gone'],q['near'],q['a'],q['b'],len(q['windows']),*fl(q['windows']),len(q['starts']),*q['starts'],len(q['pixels']),*fl([w,*fl(l)] for w,l in q['pixels'])]
def make(r):
    ch=r.choice; base=ch([0,0,40,83950]); faults=ch([0,0,0,0,1,2,2])
    def w(): d=base+r.randint(0,45); return [d,min(84005,d+ch([1,1,2,3,7,8,9,28,29]))]
    a,b=ch([(1,1),(100,1),(2,1),(1000,1),(1,2),(3,7),(1,G),(G,10**6),(G,G),(r.randint(1,999),r.randint(1,9))])
    focus=r.random()<.6
    if r.random()<.45 and not focus:
        n=ch([1,1,2,3]); top=ch([1,2,5,9,1000,10**7]); pm=ch([0,0,0,.01,.1]); drop=ch([0,0,.02])
        cells=[ch([1,2,3,G,r.randint(1,G)]) for _ in range(n)]
        days=[[d,[M if r.random()<pm else ch([0,top,r.randint(0,top)]) for _ in range(n)]] for d in range(base,min(84005,base+60)) if r.random()>=drop]
        q=dict(cells=cells,days=days,now=w(),past=[w() for _ in range(ch([1,2,2,3,4,8,20]))],least=ch([2,2,3,4,8]),less=ch([0,1]),a=a,b=b)
        if r.random()<.1: q['past']=q['past']*3
        for _ in range(faults):
            t=r.randrange(9)
            if t==0: q[ch(['cells'])]=[]; q['days']=[[d,[]] for d,_ in q['days']]
            elif t==1: q['past']=ch([[],[w()]*200,[w()]*201])
            elif t==2: z=ch([q['now'],*q['past']]) if q['past'] else q['now']; z[ch([0,1])]=ch([-1,84005,84006,z[0]+366,z[0]+367,z[0],0])
            elif t==3 and q['days']: ch(q['days'])[0]=ch([-1,0,84004,84005,base+3])
            elif t==4 and q['days'] and q['cells']: l=ch(q['days'])[1]; l[r.randrange(len(l))]=ch([-1,10**7,10**7+1])
            elif t==5 and q['cells']: q['cells'][r.randrange(len(q['cells']))]=ch([0,-1,G,G+1])
            elif t==6: q['least']=ch([0,1,2,200,201,-5])
            elif t==7: q[ch('ab')]=ch([0,-1,1,G,G+1])
            elif t==8: q['a'],q['b']=ch([(1000,1),(1001,1),(G,10**6-1),(G,10**6)])
        return 1,q
    S=[];d=base
    for _ in range(ch([0,1,3,5,7,9])): S.append(min(d,84004)); d+=ch([1,4,8,8,8,8])
    S=sorted(set(S)); top=ch([3,6,20,16000,32767]); low=ch([0,0,-3,-32768]); pm=ch([0,0,.1,.3]); pc=ch([0,.4,.8,1])
    if focus: S=[base+8*i for i in range(ch([3,5,8])) if base+8*i<=84004]
    im=lambda:[*(M if r.random()<pm else r.randint(low,top) for _ in range(3)),ch([M,1,2,4,1024,1027,65535,r.randint(0,65535)]) if r.random()<pc else ch([0,3,8,2048,64504])]
    q=dict(windows=[w() for _ in range(ch([1,2,3,4,7,12]))],starts=S,pixels=[[ch([1,2,G,r.randint(1,G)]),[im() for _ in S]] for _ in range(ch([1,1,2,4]))],inside=ch(['start','start',1,2,3,4,4,4,5,7,8]),third=ch([0,1]),
        lo=ch([low,0,1]),hi=ch([32767,16000,top]),zero=ch([0,1]),clouds=ch([0,0,1,2]),mean=ch([0,1]),leave=ch([0,1]),least=ch([1,1,2,3]),flat=ch([0,1]),none=ch([0,1]),gone=ch([0,1]),near=ch([0,1]),a=a,b=b)
    if focus: q['windows']=[[f,min(84005,f+ch([8,16,20,29]))] for f in [ch(S) for _ in range(ch([3,4,6]))]]; q['least']=ch([1,2,2,3]); faults=ch([0]*9+[1,2])
    if q['hi']<q['lo']: q['hi']=q['lo']
    for _ in range(faults):
        t=r.randrange(10); p=ch(q['pixels']) if q['pixels'] else None
        if t==0: q['pixels']=[]
        elif t==1: q['windows']=ch([[],q['windows'][:1]*200,q['windows'][:1]*201])
        elif t==2 and q['windows']: z=ch(q['windows']); z[ch([0,1])]=ch([-1,84005,84006,z[0]+366,z[0]+367,z[0],0])
        elif t==3 and S: S[r.randrange(len(S))]=ch([-1,0,84004,84005,base+3])
        elif t==4 and S and p: ch(p[1])[r.randrange(3)]=ch([-32769,-32768,32767,32768])
        elif t==5 and S and p: ch(p[1])[3]=ch([-1,0,65535,65536])
        elif t==6 and p: p[0]=ch([0,-1,G,G+1])
        elif t==7: q['least']=ch([0,1,200,201])
        elif t==8: q[ch('ab')]=ch([0,-1,1,G,G+1])
        elif t==9: q[ch(['lo','hi'])]=ch([-32769,-32768,32767,32768]); q['inside']=ch([q['inside'],q['inside'],0,9])
    return 2,q
def main():
    prog,n,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); r=random.Random(seed); qs=[make(r) for _ in range(n)]; d=pathlib.Path(os.environ['TMPDIR'])/f'mine{os.getpid()}'
    d.mkdir(); (d/'in').write_text(''.join(' '.join('M' if v is M else str(v) for v in line(k,q))+'\n' for k,q in qs)); subprocess.run([prog,d/'in',d/'out'],check=True,capture_output=True)
    got=[[None if v=='M' else int(v) for v in x.split()] for x in (d/'out').read_text().splitlines()]; assert len(got)==n; bad=[];c=collections.Counter()
    for (k,q),g in zip(qs,got):
        w=(rain if k==1 else green)(q); c[k,w[0] if w[0] else f'reason {w[2]}']+=1
        if w!=g: bad.append((len(line(k,q)),k,q,w,g))
    for x in d.iterdir(): x.unlink()
    d.rmdir(); bad.sort(key=lambda x:x[0]); print(n,'questions,',len(bad),'differ'); 
    if len(sys.argv)<5: print(sorted(c.items(),key=str))
    for x in bad[:1]: print(' '.join('M' if v is M else str(v) for v in line(x[1],x[2]))[:600],'| right',x[3],'| program',x[4])
if __name__=='__main__': main()
