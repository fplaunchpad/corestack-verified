"""mine.py SEED COUNT: a reading of rule_7.md of my own, against the proved runner, on questions made here. Questions are made as structures and answered from them."""
import random,sys,subprocess,pathlib,collections
from fractions import Fraction as Q
from math import isqrt,floor
O=pathlib.Path(__file__).resolve().parent; RUN=sys.argv[3] if len(sys.argv)>3 else str(O/'copy/native/build/image_scores/image_scores')
R=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); M=None; G=10**9
def nearest(v): return floor(v+Q(1,2))
def zround(D,V,s):
    """nearest(D/sqrt(V)*s): with t=(D s)^2/V, the root is compared with half numbers."""
    t=(D*s)**2/V; r=isqrt(t.numerator//t.denominator)      # floor of the root
    if D>=0: return r+1 if t>=Q(2*r+1,2)**2 else r          # a half goes up
    return -(r+1) if t>Q(2*r+1,2)**2 else -r               # -(r+1/2) goes up to -r
def sec2(now,past,weights,days,least,less,flat,s):
    def tot(w):
        a=0
        for d in range(*w):
            if d not in days or M in days[d]: return M
            a+=sum(x*y for x,y in zip(days[d],weights))
        return a
    x=tot(now); p=[tot(w) for w in past]; k=[v for v in p if v is not M]; c=(len(k),sum(v>0 for v in k)); n=len(p)
    fl=False
    if x is M: r=(M,1)
    elif len(k)<n: r=(M,2)
    elif n<least: r=(M,3)
    elif min(p)==max(p): fl=True; r=(0,0) if flat else (M,4)
    else:
        m=Q(sum(p),n); V=sum((v-m)**2 for v in p)/(n-less); r=(zround(x-m,V,s),0)
    return r,c,fl
def bad(q):
    k=q['k']; win=lambda w: not(0<=w[0]<=84005 and 0<=w[1]<=84005 and 1<=w[1]-w[0]<=366)
    if k!=2:
        c=q['cells'];dd=q['days']
        if not 1<=len(c)<=1000 or len(dd)>84005 or not 1<=len(q['past'])<=200: return 11
        if win(q['now']) or any(map(win,q['past'])): return 12
        ds=[d for d,_ in dd]
        if any(not 0<=d<=84004 for d in ds) or ds!=sorted(set(ds)): return 13
        if any(v is not M and not 0<=v<=10**7 for _,l in dd for v in l): return 14
        if any(not 1<=w<=G for w in c): return 17
        if not 2<=q['least']<=200: return 18
        if not(1<=q['a']<=G and 1<=q['b']<=G and q['a']<=1000*q['b']): return 19
        if k==3 and not 1<=q['fine']<=10**12: return 19
        return 0
    if len(q['starts'])>5000 or not 1<=len(q['pix'])<=1000 or not 1<=len(q['wins'])<=200 or len(q['pix'])*len(q['starts'])>10**6: return 11
    if any(map(win,q['wins'])) or (q['inside'] is not None and not 1<=q['inside']<=8): return 12
    f=q['starts']
    if any(not 0<=d<=84004 for d in f) or f!=sorted(set(f)): return 13
    B=lambda v: v is not M and not -32768<=v<=32767
    if B(q['lo']) or B(q['hi']) or q['lo']>q['hi'] or any(B(v) for _,l in q['pix'] for s in l for v in s[:3]): return 15
    if any(s[3] is not M and not 0<=s[3]<=65535 for _,l in q['pix'] for s in l): return 16
    if any(not 1<=w<=G for w,_ in q['pix']): return 17
    if not 1<=q['least']<=200: return 18
    if not(1<=q['a']<=G and 1<=q['b']<=G): return 19
    return 0
def answer(q):
    if bad(q): return [bad(q)]
    if q['k']==1:
        r,c,_=sec2(q['now'],q['past'],q['cells'],dict(q['days']),q['least'],q['less'],q['flat'],Q(q['a'],q['b'])); return [0,*r,*c]
    if q['k']==3:
        got=[(w,*sec2(q['now'],q['past'],[1],{d:[l[i]] for d,l in q['days']},q['least'],q['less'],q['flat'],Q(q['fine']))) for i,w in enumerate(q['cells'])]
        K=sum(w for w,r,_,_ in got if r[1]==0); F=sum(w for w,_,_,f in got if f)
        if K==0: return [0,M,1,0,F]
        if q['short'] and any(r[1] for _,r,_,_ in got): return [0,M,2,K,F]
        return [0,nearest(sum(Q(w*r[0],q['fine']) for w,r,_,_ in got if r[1]==0)/K*Q(q['a'],q['b'])),0,K,F]
    def ind(u,v):
        if u is M or v is M or min(u,v)<q['lo'] or max(u,v)>q['hi']: return M
        if u==-v: return Q(0) if q['zero'] else M
        return Q(u-v,u+v)
    def clear(x): return x is not M and x&4==0 and x&1024==0 and x&3 in (0,3)
    def mem(w,f): return w[0]<=f<w[1] if q['inside'] is None else len(set(range(*w))&set(range(f,f+8)))>=q['inside']
    S=Q(0);K=C=T=0
    for w,sh in q['pix']:
        cs=[];cl=False
        for j in (0,1):
            vals=[]
            for win in q['wins']:
                L=[]
                for f,s in zip(q['starts'],sh):
                    if mem(win,f):
                        v=ind(s[1],s[0]) if j==0 else ind(s[2],s[1]) if q['green'] else ind(s[1],s[2])
                        if v is not M: L.append((v,clear(s[3])))
                good=[v for v,c in L if c]; al=[v for v,_ in L]; cloudy=False
                if q['clouds']==2: use=al
                elif good: use=good
                elif q['clouds']==0: use=al; cloudy=bool(al)
                else: use=[]
                vals.append(((sum(use)/len(use) if q['mean'] else max(use)) if use else M,cloudy))
            v,c=vals[-1]; cl|=c; rg=[a for a,b in vals if a is not M and not(b and q['pc'])]
            if v is M or len(rg)<q['least']: cs.append(M)
            elif max(rg)==min(rg): cs.append(Q(0) if q['flat'] else M)
            else: cs.append(max(Q(0),min(Q(1),(v-min(rg))/(max(rg)-min(rg)))))
        h=[x for x in cs if x is not M]; T+=w
        x=M if not h or (len(h)==1 and q['one']) else min(h)
        if x is not M: S+=w*x;K+=w;C+=w*cl
    if K==0: return [0,0,0,0,0] if q['gone']==2 else [0,M,1,0,0]
    v=100*S/(K if q['gone']==0 else T)*Q(q['a'],q['b']); return [0,nearest(v) if q['half'] else floor(v),0,K,C]
def words(q):
    fl=lambda l:[v for x in l for v in x]
    if q['k']!=2:
        h=[q['k'],q['least'],q['less'],q['flat']]+([q['short'],q['fine']] if q['k']==3 else [])
        return h+[q['a'],q['b'],*q['now'],len(q['past']),*fl(q['past']),len(q['cells']),*q['cells'],len(q['days']),*fl([d,*l] for d,l in q['days'])]
    return [2,*([0] if q['inside'] is None else [1,q['inside']]),q['green'],q['lo'],q['hi'],q['zero'],q['clouds'],q['mean'],q['pc'],q['least'],q['flat'],q['one'],q['gone'],q['half'],q['a'],q['b'],len(q['wins']),*fl(q['wins']),len(q['starts']),*q['starts'],len(q['pix']),*fl([w,*fl(l)] for w,l in q['pix'])]
def ab(): return R.choice([(1,1),(2,1),(1,2),(1,3),(5,2),(100,1),(1000,1),(G,G),(G,10**6),(1,G),(7,3)])
def rainq(k):
    n=R.choice([1,2,2,3,4,5,8]); ln=R.choice([1,1,1,2,3]); base=R.choice([0,0,0,84005-(n+1)*ln]); nc=R.choice([1,1,2,2,3,4]) 
    val=lambda m=R.choice([1,2,3,9,10**7]): R.choice([0,m,R.randint(0,m)])
    past=[(base+i*ln,base+i*ln+ln) for i in range(n)]; now=(base+n*ln,base+n*ln+ln)
    cols=[]
    for _ in range(nc):
        t=R.random()
        if t<.3: v=val(); c=[v]*(n*ln)
        elif t<.4: v=val(); c=[v if i%ln==0 else 0 for i in range(n*ln)]
        else: c=[val() for _ in range(n*ln)]
        c+=[val() for _ in range(ln)]
        if R.random()<.15: c[R.randrange(len(c))]=M
        if R.random()<.05: c[-1]=M
        cols.append(c)
    days=[(base+i,[c[i] for c in cols]) for i in range((n+1)*ln)]
    if R.random()<.05: days.pop(R.randrange(len(days)))
    if R.random()<.1: days=[]
    if R.random()<.2: past.append(R.choice(past+[now])); 
    if R.random()<.1: past[0]=(past[0][0],now[1])
    R.shuffle(past); a,b=ab()
    q=dict(k=k,least=R.choice([2,2,2,3,n,n+1]),less=R.randint(0,1),flat=R.randint(0,1),a=a,b=b,now=now,past=past,cells=[R.choice([1,2,3,G,R.randint(1,9)]) for _ in range(nc)],days=days)
    if q['least']<2:q['least']=2
    if k==3:q|=dict(short=R.randint(0,1),fine=R.choice([1,1,2,3,10,100,1000,10**12,10**12-1]))
    return q
def greenq():
    nw=R.choice([1,2,3,3,4,5]); ni=R.randint(0,7); ln=R.choice([1,4,8,10,16]); base=R.choice([0,0,83900])
    wins=[(base+i*ln,base+i*ln+ln) for i in range(nw)]; hi=min(84004,base+nw*ln+3); starts=sorted(R.sample(range(max(0,base-8),hi+1),min(ni,hi-base+1)))
    if R.random()<.5: starts=[w[0] for w in wins][:7]
    m=R.choice([2,4,9]); vb=lambda:R.choice([R.randint(0,m)]*8+[M,R.randint(-m,m),-1])
    qa=lambda:R.choice([0,0,0,3,1,2,4,1024,1027,8,7,65535,M,R.randint(0,65535)])
    a,b=ab(); lo=R.choice([0,0,-32768,1]); 
    if R.random()<.2 and nw>1: wins[0]=R.choice(wins)
    return dict(k=2,inside=R.choice([M,1,4,4,5,8]),green=R.randint(0,1),lo=lo,hi=R.choice([32767,m-1 if m-1>=lo else 5,m]) ,zero=R.randint(0,1),clouds=R.randint(0,2),mean=R.randint(0,1),pc=R.randint(0,1),least=R.choice([1,1,2,3]),flat=R.randint(0,1),one=R.randint(0,1),gone=R.randint(0,2),half=R.randint(0,1),a=a,b=b,wins=wins,starts=starts,
      pix=[(R.choice([1,2,3,G]),[(vb(),vb(),vb(),qa()) for _ in starts]) for _ in range(R.choice([1,1,2,3]))])
def spoil(q):
    for _ in range(R.choice([1,2,2])):
        t=R.randrange(9)
        if t==0: q[R.choice('ab')]=R.choice([0,-1,G+1])
        elif t==1: q['least']=R.choice([0,1,201])
        elif q['k']==2:
            if t==2: i=R.randrange(len(q['pix'])) if q['pix'] else M; 
            if t==2 and i is not M: q['pix'][i]=(R.choice([0,G+1,-1]),q['pix'][i][1])
            elif t==3: q['wins'][R.randrange(len(q['wins']))]=R.choice([(5,5),(-1,1),(0,367),(84004,84006),(0,366),(9,3)]) if q['wins'] else 0
            elif t==4: q['lo'],q['hi']=R.choice([(1,0),(-32769,0),(0,32768),(5,5)])
            elif t==5: q['inside']=R.choice([0,9,1,8])
            elif t==6 and q['starts']: q['starts'][R.randrange(len(q['starts']))]=R.choice([-1,84005,84004,0])
            elif t==7 and q['starts'] and q['pix']: 
                p=R.choice(q['pix']);i=R.randrange(len(p[1])); s=list(p[1][i]); s[R.randrange(4)]=R.choice([-32769,32768,65536,-1,-32768]); p[1][i]=tuple(s)
            elif t==8: q['pix']=[]
        else:
            if t==2: q['cells'][R.randrange(len(q['cells']))]=R.choice([0,G+1,-1])
            elif t==3: q['now']=R.choice([(5,5),(0,367),(-1,0),(84004,84005),(84005,84006),(0,366)])
            elif t==4: q['past'][0]=R.choice([(5,5),(0,367),(-1,0),(84004,84005),(84005,84006)])
            elif t==5 and q['days']: d=R.choice(q['days']); d[1][R.randrange(len(d[1]))]=R.choice([-1,10**7+1])
            elif t==6 and q['days']: i=R.randrange(len(q['days'])); q['days'][i]=(R.choice([-1,84005,q['days'][i-1][0]]),q['days'][i][1])
            elif t==7: q['fine']=R.choice([0,10**12+1,-5]) if q['k']==3 else 1
            elif t==8: q['past']=q['past']*R.choice([201])
    return q
def main():
    qs=[]
    while len(qs)<N:
        i=len(qs)%4; q=rainq(1) if i==0 else greenq() if i==3 else rainq(3)
        if R.random()<.12: q=spoil(q)
        qs.append(q)
    d=O/'tmp'/f'mine{sys.argv[1]}'; d.mkdir(exist_ok=True); (d/'in').write_text(''.join(' '.join('M' if v is M else str(v) for v in words(q))+'\n' for q in qs))
    subprocess.run([RUN,d/'in',d/'out'],check=True,stdout=subprocess.DEVNULL); bad_=0; seen=collections.Counter()
    for q,l in zip(qs,(d/'out').read_text().splitlines(),strict=True):
        w=answer(q); g=[M if x=='M' else int(x) for x in l.split()]; seen[(q['k'],w[0],w[2] if len(w)>1 else '')]+=1
        if w!=g:
            bad_+=1
            if bad_<=3: print('DIFFER mine',w,'theirs',g,' '.join('M' if v is M else str(v) for v in words(q))[:700])
    print('seed',sys.argv[1],N,'questions,',bad_,'differ',sorted(seen.items(),key=str))
if __name__=='__main__': main()
