"""Rule 8, sections 0 to 2, from the words alone. usage: own.py PROGRAM SEED COUNT asks the program and compares.
The rounding: sums of c/sqrt(n) in whole numbers of 60 digits, then 700, and 0 when 700 digits do not part it from 0."""
import json,math,random,sys,subprocess,tempfile,pathlib,collections
from fractions import Fraction as F
B,G=10**15,10**9
def root_sum(terms,digits):
    s=e=0
    for c,n in terms:                      # c/sqrt(n) = c*sqrt(n)/n
        r=math.isqrt(n*100**digits); s+=c*r//n; e+=abs(c)//n+2
    return s,e
def reached(terms):
    for d in (60,700):
        s,e=root_sum(terms,d)
        if s>e: return True
        if s<-e: return False
    return True
def gap(q,a,b):                            # q: (n, value as a fraction)
    m=math.lcm(*(v.denominator for _,v in q))
    ok=lambda k: reached([(int(2*a*v*m)-(2*k-1)*b*m,n) for n,v in q])
    est=sum(float(v)/math.sqrt(n) for n,v in q)/sum(1/math.sqrt(n) for n,_ in q); k=math.floor(F(est)*a/b)
    step=1
    if ok(k):
        while ok(k+step): k+=step; step*=2
        while step>1:
            step//=2
            if ok(k+step): k+=step
        return k
    while not ok(k-step): k-=step; step*=2
    lo,hi=k-step,k
    while hi-lo>1:
        c=(lo+hi)//2
        if ok(c): lo=c
        else: hi=c
    return lo
def answer(q):
    c=q['cells']; H=len(c); W=len(c[0]) if c else 0; R=q['reach']; a,b,low=q['a'],q['b'],q['low']
    if not(1<=H<=4000 and 1<=W<=4000): return {'refused':'Size'}
    if R!='size' and not 1<=R<=10000: return {'refused':'Reach'}
    if abs(low)>B: return {'refused':'Low'}
    if any(v is not None and abs(v)>B for r in c for v in r): return {'refused':'Value'}
    if not(1<=a<=G and 1<=b<=G): return {'refused':'Scale'}
    if R=='size': R=max(W,H)
    val={(x,y):v for y,r in enumerate(c) for x,v in enumerate(r) if v is not None and v>=low}; V=[];K=[]
    for j in range(H):
        V.append([]);K.append([])
        for i in range(W):
            if (i,j) in val: V[-1].append(math.floor(F(val[i,j]*a,b)+F(1,2)));K[-1].append(0);continue
            best={}
            for (x,y),v in val.items():
                dx,dy=x-i,y-j;n=dx*dx+dy*dy
                if n<=R*R: best.setdefault((dx>0,dy>0),{}).setdefault(n,[]).append((abs(dx),abs(dy),v))
            q4=[]
            for d in best.values():
                n=min(d);l=d[n]
                q4.append((n,F(sum(t[2] for t in l),len(l)) if q['tie']=='mean' else F(min(l)[2]) if q['tie']=='column' else F(min(l,key=lambda t:t[1])[2])))
            V[-1].append(gap(q4,a,b) if q4 else None);K[-1].append(1 if q4 else 2)
    return {'values':V,'marks':K}
def made(r):
    p=r.random(); W,H=(r.randint(1,11),r.randint(1,11)) if p<.8 else (r.randint(1,40),1) if p<.88 else (1,r.randint(1,40)) if p<.96 else (r.randint(12,26),r.randint(12,26))
    low=r.choice([0,0,-B,-5,3,-B+1,B]); top=r.choice([1,3,9,1000,B,B]); share=r.choice([.02,.1,.25,.5,.9])
    def v():
        if r.random()>share: return r.choice([None,None,None,low-1 if low>-B else None,-B,-1])
        return r.choice([low,min(low+1,B),B,0,1]) if r.random()<.1 else r.randint(max(low,-top),max(top,low)) if low<=top else low
    q={'question':'gaps','cells':[[v() for _ in range(W)] for _ in range(H)],'low':low,'reach':r.choice(['size','size',1,2,3,4,5,7,10,13,10000]),'tie':r.choice(['mean','column','row']),'a':r.choice([1,1,2,5,1000,G,G-1,r.randint(1,G)]),'b':r.choice([1,2,2,3,4,6,G,G-1,r.randint(1,G)])}
    if r.random()<.15:                     # few cells at whole or like roots, and small numbers: exact halves
        q['a'],q['b']=1,r.choice([1,2,4,6]); q['cells']=[[None if x is None or x<low else max(low,r.randint(0,6)) for x in l] for l in q['cells']]
    if r.random()<.12:
        for f in r.sample(['cells','size','reach','low','a','b'],r.choice([1,2,2,3])):
            if f=='cells': y=r.randrange(H);q['cells'][y][r.randrange(W)]=r.choice([B+1,-B-1]) if q['cells'][y] else None
            elif f=='size': q['cells']=r.choice([[],[[]],[[],[]],[[1]*4001],[[None]]*4001])
            else: q[f]=r.choice({'reach':[0,-1,10001],'low':[B+1,-B-1],'a':[0,-1,G+1],'b':[0,-1,G+1]}[f])
            if f=='size': H=1;W=1
            if not q['cells'] or not q['cells'][0]: break
    return q
if __name__=='__main__':
    P,seed,count=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); r=random.Random(seed); qs=[made(r) for _ in range(count)]; seen=collections.Counter()
    with tempfile.TemporaryDirectory() as t:
        t=pathlib.Path(t);(t/'i').write_text(''.join(json.dumps(q)+'\n' for q in qs));subprocess.run([P,t/'i',t/'o'],check=True,capture_output=True);got=(t/'o').read_text().split('\n')[:-1]
    assert len(got)==count; bad=0
    for q,g in zip(qs,got):
        w=answer(q);seen[w.get('refused','answered')]+=1
        for m in w.get('marks',[]):
            for x in m: seen[f'mark {x}']+=1
        if json.loads(g)!=w:
            bad+=1
            if bad<4: print('DIFFERENT',json.dumps(q)[:600],g[:300],json.dumps(w)[:300])
    print(dict(seen),bad,'of',count,'differ')
