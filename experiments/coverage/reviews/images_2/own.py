"""Second reviewer's own reading of section 6b (questions 10 and 11), from the words of rule_1.md only.
A question is a dict; line() writes it in the format of the README; answer() gives the values, or the name of the refusal."""
from fractions import Fraction as F
import math
D=86_400_000; BIG=10**9
CODE=dict(Window=11,Zone=12,Size=13,Time=14,Value=15,Percent=16,Scale=17,Image=19,Least=20,Weight=31)
class No(Exception): pass
def near(x): return (2*x.numerator+x.denominator)//(2*x.denominator)
def leap(y): return (y%4==0 and y%100!=0) or y%400==0
START=[0]
for i in range(1970*12,2202*12):
    y,m=divmod(i,12); START.append(START[-1]+(29 if m==1 and leap(y) else (31,28,31,30,31,30,31,31,30,31,30,31)[m]))
def first(y,m): return START[(y-1970)*12+m-1]
def ok(v,lo,hi): return lo<=v<=hi
def okday(d): return ok(d,0,84005)
# --- windows: returns set of faults and the list (None when there is none to make)
def wins(w):
    k=w[0]; f=set()
    if k=='one':
        _,p,q=w
        if not(okday(p) and okday(q) and p<=q): f.add('Window')
        return f,None if f else [(p,q)]
    if k=='months':
        _,y,m,n=w
        if not ok(n,1,1000): f.add('Size')
        if not(ok(y,1970,2199) and ok(m,1,12)): f.add('Window')
        elif n>=1:
            last=(y-1970)*12+m-1+n   # index of the first day behind the last window
            if last>=len(START) or START[last]>84005: f.add('Window')
        return f,None if f else [(first(y,m+k),first(y,m+k+1)) if m+k<12 else (START[(y-1970)*12+m-1+k],START[(y-1970)*12+m+k]) for k in range(n)]
    if k=='year':
        y=w[1]
        if not ok(y,1970,2199) or first(y+1,7)>84005: f.add('Window')
        return f,None if f else [(first(y,7),first(y+1,7))]
    _,A,B,s,L,end=w
    if not(okday(A) and okday(B) and A<=B and ok(s,1,366) and ok(L,1,366)): return {'Window'},None
    out=[]; a=A; begun=0
    while a<=B:
        begun+=1; e=a+L
        if end=='cut': out.append((a,min(e,B)))
        elif end=='whole': out.append((a,e))
        elif e<=B: out.append((a,e))
        a+=s
    if any(e>84005 for _,e in out): f.add('Window')
    if begun>1000: f.add('Size')
    return f,None if f else out
def raise_first(f,order):
    for n in order:
        if n in f: raise No(n)
def member(w,zone,t): return w[0]*D-zone*60000<=t<w[1]*D-zone*60000
# --- section 6
def val(step,x,y):
    k=step[0]
    if k=='nothing': return x
    if k=='valid': return x if x is not None and step[1]<=x<=step[2] else None
    if x is None or y is None: return None
    if k=='difference':
        if x<0 or y<0: return None
        if x+y==0: return 0 if step[1]=='zero' else None
        return near(F(10**6*(x-y),x+y))
    n=x*x+y*y; r=math.isqrt(n); return r if r*r==n else r+1
def fig(vals,what,p,limit,empty,a,b):
    """limit: None, a number, or ('M', reason)"""
    if isinstance(limit,tuple): return [None,limit[1],None,None,None]
    known=[v for v in vals if v is not None]; kept=[v for v in known if limit is None or 2*v>limit]
    why=1 if not vals else 2 if not known else 3 if not kept else 0; t=[len(vals),len(known),len(kept)]
    if why: return [0 if empty[why-1]=='zero' else None,why,*t]
    k=len(kept); s=sorted(kept)
    if what=='sum': e=F(sum(kept))
    elif what=='count': e=F(k)
    elif what=='mean': e=F(sum(kept),k)
    elif what=='largest': e=F(s[-1])
    else:
        q=k*p//100
        if (k*p)%100==0: e=F(s[0]) if p==0 else F(s[-1]) if p==100 else F(s[q-1]+s[q],2)
        else: e=F(s[q])
    return [near(e*a/b),0,*t]
def figures(q):
    f,ws=wins(q['way']); o=q.get('other')
    if o and not(okday(o['from']) and okday(o['to']) and o['from']<=o['to']): f.add('Window')
    if not ok(q['zone'],-720,840): f.add('Zone')
    im=q['images']
    if len(im)>100_000: f.add('Size')
    every=(ws or [])+([(o['from'],o['to'])] if o else [])
    if 'Window' not in f and 'Zone' not in f and 'Size' not in f:
        for w in every:
            if sum(member(w,q['zone'],i[0]) for i in im)>10_000: f.add('Size')
    if any(not ok(i[0],0,10**13) for i in im): f.add('Time')
    st=q['step']; most=500_000_000 if st[0]=='speed' else BIG
    if any(v is not None and abs(v)>most for i in im for v in i[1:]): f.add('Value')
    if st[0]=='valid' and (not ok(st[1],-BIG,BIG) or not ok(st[2],-BIG,BIG) or st[1]>st[2]): f.add('Value')
    for l in ([q['limit2']] if not o else [o['limit2']]):
        if l is not None and abs(l)>2*BIG: f.add('Value')
    if q['what']=='percentile' and not ok(q['p'],0,100): f.add('Percent')
    if o and o['what']=='percentile' and not ok(o['p'],0,100): f.add('Percent')
    if not(ok(q['a'],1,100000) and ok(q['b'],1,100000)): f.add('Scale')
    raise_first(f,['Window','Zone','Size','Time','Value','Percent','Scale'])
    vs=[(i[0],val(st,i[1],i[2] if len(i)>2 else None)) for i in im]; of=lambda w:[v for t,v in vs if member(w,q['zone'],t)]
    out=[0,len(ws)]+[x for w in ws for x in w]; lim=q['limit2'] if not o else None
    if o:
        g=fig(of((o['from'],o['to'])),o['what'],o['p'],o['limit2'],['none']*3,2,1); out+=g; lim=('M',g[1]) if g[0] is None else g[0]
    for w in ws: out+=fig(of(w),q['what'],q['p'],lim,q['empty'],q['a'],q['b'])
    return out
def month(im,w,by,what,least):
    n=C=belong=0; e=F(0)
    for d,s,v in im:
        c=(s if w[0]<=d<w[1] else 0) if by=='start' else sum(w[0]<=x<w[1] for x in range(d,d+s))
        if not c: continue
        belong+=1
        if v is None: continue
        n+=1; C+=c; e+=F(v*c,s)
    if not belong: return None,1,0,0
    if not n: return None,2,0,0
    if by=='days' and C<least: return None,3,n,C
    if what=='mean': e/= C if by=='days' else 8*n
    return e,0,n,C
def months(q):
    f,ws=wins(q['way']); im=q['images']; px=q['weights']
    if len(im)>1000 or not 1<=len(px)<=1000: f.add('Size')
    if any(not okday(d) or not ok(s,1,8) for d,s,_ in im) or any(x[0]+x[1]>y[0] for x,y in zip(im,im[1:])): f.add('Image')
    if any(v is not None and abs(v)>10**6 for *_,l in im for v in l): f.add('Value')
    st=q['step']
    if st[0]=='valid' and (not ok(st[1],-BIG,BIG) or not ok(st[2],-BIG,BIG) or st[1]>st[2]): f.add('Value')
    if not ok(q['least'],1,366): f.add('Least')
    if not all(ok(q[x],1,100000) for x in ('a','b','a2','b2')): f.add('Scale')
    if any(not ok(g,1,10**12) for g in px): f.add('Weight')
    raise_first(f,['Window','Size','Image','Value','Least','Scale','Weight'])
    out=[0,len(ws)]+[x for w in ws for x in w]
    for w in ws:
        r=[month([(d,s,val(st,l[j],None)) for d,s,l in im],w,q['by'],q['what'],q['least']) for j in range(len(px))]
        kn=[(g,x[0]) for g,x in zip(px,r) if x[1]==0]; K=sum(g for g,_ in kn)
        out+=[near(sum(g*e for g,e in kn)*q['a2']/(K*q['b2'])) if kn else None,0 if kn else 1,len(kn),K]
        for e,why,n,C in r: out+=[None if e is None else near(e*q['a']/q['b']),why,n,C]
    return out
W=['sum','count','mean','largest','percentile']
def way(w):
    k=['one','months','year','steps'].index(w[0]); a=list(w[1:])
    if k==3: a[4]=['cut','whole','fit'].index(a[4])
    return [k]+a+[0]*(5-len(a))
def flat(l): return [x for y in l for x in y]
def line(q):
    st=q['step']; c=list(st[1:])+[0]*(3-len(st))
    if st[0]=='difference': c[0]=int(c[0]=='zero')
    if q['kind']==10:
        o=q.get('other'); h=lambda x:[0,0] if x is None else [1,x]
        return [10,*way(q['way']),q['zone'],['nothing','difference','speed','valid'].index(st[0]),*c,W.index(q['what']),q['p'],*([2,0] if o else h(q['limit2'])),
          *([o['from'],o['to'],W.index(o['what']),o['p'],*h(o['limit2'])] if o else [0]*6),*[int(e=='zero') for e in q['empty']],q['a'],q['b'],len(q['images']),*flat((*i,None)[:3] for i in q['images'])]
    im=q['images']
    return [11,*way(q['way']),['nothing','valid'].index(st[0]),*c,int(q['by']=='days'),int(q['what']=='mean'),q['least'],q['a'],q['b'],q['a2'],q['b2'],len(q['weights']),len(im),*flat(i[:2] for i in im),*flat([g]+[i[2][j] for i in im] for j,g in enumerate(q['weights']))]
def answer(q):
    try: return figures(q) if q['kind']==10 else months(q)
    except No as n: return [CODE[str(n)]]
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
