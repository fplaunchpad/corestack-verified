"""My own reading of sections 15 to 17, from the words of the rule. A cell is (value or None, reason). Questions are lists of words."""
from fractions import Fraction as F
import math
from decimal import Decimal, getcontext
getcontext().prec=80
A14=10**14
def R(x): return math.floor(F(x)+F(1,2))
OK=lambda v:(v,0)
def gone(r): return (None,r)
def w(c): return ['M' if c[0] is None else c[0], c[1]]
def firstbad(cs):
    for c in cs:
        if c[1]: return c[1]
    return 0
# a row: list of (x,y) cells -> (used pairs, reason)
def use(row,gaps):
    if not row: return [],5
    good=[(x[0],y[0]) for x,y in row if x[1]==0 and y[1]==0]
    bad=[x[1] or y[1] for x,y in row if x[1] or y[1]]
    if not bad: return good,0
    if gaps and good: return good,0
    return good,bad[0]
def mk(vals,crit):
    k=len(vals); S=0
    for i in range(k):
        for j in range(i+1,k): S+= (vals[j]>vals[i])-(vals[j]<vals[i])
    V=k*(k-1)*(2*k+5)
    for v in set(vals):
        t=vals.count(v); V-=t*(t-1)*(2*t+5)
    if S==0 or 18*(abs(S)-1)**2*10**8<=crit*V: return 0
    return 1 if S>0 else -1
def fig(how,row,gaps,crit=0):
    """(A,B,reason,k)"""
    good,why=use(row,0 if how=='level' else gaps); k=len(good); xs=[x for x,_ in good]
    if why: return (None,None,why,k)
    if how=='total': return (sum(x*y for x,y in good),1,0,k)
    if how=='mean': a,b=sum(x*y for x,y in good),sum(y for _,y in good)
    elif how=='ratio': a,b=sum(xs),sum(y for _,y in good)
    elif how=='ratios':
        p=[(x,y) for x,y in good if y>0]; pr=math.prod(y for _,y in p); a,b=sum(x*(pr//y) for x,y in p),len(p)*pr
    elif how=='frequent':
        m=max(xs.count(x) for x in xs); return (min(x for x in xs if xs.count(x)==m),1,0,k)
    else:
        if k<5: return (None,None,5,k)
        if how=='level':
            t=[];s=0
            for x in xs: s+=x;t.append(s)
            xs=t
        return (mk(xs,crit),1,0,k)
    return (a,b,0,k) if b else (None,None,5,k)
def cell(f,scale=1): return gone(f[2]) if f[2] else OK(R(F(scale*f[0],f[1])))
one=lambda cs:[(c,OK(1)) for c in cs]
HOW=['total','mean','ratio','ratios','frequent','trend','level']
NAMES=[{'hard rock':0,'alluvium':1,'alluvial':1},{'safe':0,'semi critical':1,'critical':2,'over exploited':3,'not assessed':4,'not accessed':4}]
def code(t,n):
    if isinstance(n,int): return gone(n)
    s=''
    for c in n: s+= chr(c+32) if 65<=c<=90 else ' ' if c in(45,95,9,10,13,32) else chr(c)
    s=' '.join(p for p in s.split(' ') if p)
    if s in('','no data'): return gone(4)
    return OK(NAMES[t][s]) if s in NAMES[t] else gone(5)
def cond(c,f):
    """f: cell with value"""
    return gone(c[1]) if c[1] else OK(int(f(c[0])))
def pat(cs,unknown):
    if unknown: cs=[OK(0) if c[1] else c for c in cs]
    if any(c==(0,0) for c in cs): return OK(0)
    b=firstbad(cs); return gone(b) if b else OK(1)
def ln(x): return Decimal(x.numerator).ln()-Decimal(x.denominator).ln()
def differs(a,b,on,limit):
    r=firstbad(a+b)
    if r: return gone(r)
    sa,sb=sum(x[0] for x in a),sum(x[0] for x in b)
    if not sa or not sb: return gone(5)
    p=[F(x[0],sa) for x in a]; q=[F(x[0],sb) for x in b]
    if p==q: return OK(0)
    D=Decimal(0)
    for u,v in zip(p,q):
        m=(u+v)/2
        for z in(u,v):
            if z: D+=Decimal(z.numerator)/Decimal(z.denominator)*ln(z/m)/2
    t=Decimal(limit)/1000; t=t*t if on==0 else t
    if t==0: return OK(1)
    return OK(int(D>t))
def largest(a):
    r=firstbad(a)
    if r or not sum(x[0] for x in a): return [gone(r or 5)]*3
    v=[x[0] for x in a]; o=sorted(range(5),key=lambda i:(-v[i],i)); return [OK(o[0]+1),OK(o[1]+1),OK(v.count(max(v)))]
def rngs(cells,lo,hi): return all((c[1]==0 and isinstance(c[0],int) and lo<=c[0]<=hi) or (c[0] is None and 1<=c[1]<=5) for c in cells)
SH=(0,10**6); AR=(0,A14); AM=(-A14,A14); WK=(0,100)
SPEC={307:([],[AM]),305:([AR],[AR]),311:([AR],[AM]),316:([AR],[AR]*2),308:([],[WK]*2+[AM]*5),306:([AR],[AR]*4),304:([AR],[AR]*3),300:([SH]*5,[]),312:([],[WK]*3),313:([WK,AR]+[SH]*5,[]),298:([AR]+[SH]*5,[])}
def G(lo,hi): return (lo,hi)
def argok(e,W,a):
    f=(0,1); c=(0,10**9)
    r={307:[(1,2),f,c,f,f],305:[AR,f,c],311:[(1,2),f,c,f,f],316:[f,c,f,(0,a[4] if e==316 else 0),(1,1000)],308:[WK,f,f,f],306:[(1,W),f,f],304:[f,SH,SH,(0,a[4] if e==304 else 0),(1,1000)],300:[SH]*3,312:[WK,f],313:[f,f],298:[(1,W),f,(0,1000),f]}[e]
    return all(lo<=x<=hi for x,(lo,hi) in zip(a,r))
def entry(e,W,Y,a,sheds,names=None):
    """sheds: (once cells, [year cells])"""
    if not argok(e,W,a): return [11]
    if not(1<=W<=10**5 and (1<=Y<=100 if SPEC[e][1] else Y==0)): return [12]
    if names and any(not isinstance(n,int) and len(n)>1000 for n in names): return [12]
    if names and any(not 1<=n<=5 if isinstance(n,int) else any(not 0<=c<=1114111 for c in n) for n in names): return [13]
    for o,ys in sheds:
        for c,r in zip(o,SPEC[e][0]):
            if not rngs([c],*r): return [13]
        for y in ys:
            for c,r in zip(y,SPEC[e][1]):
                if not rngs([c],*r): return [13]
    fin,st=[],[]
    TR=['trend','level']
    if e==307:
        turn,gaps,crit,zero,flat=a
        for _,ys in sheds:
            r=one([y[0] for y in ys]); t=fig('total',r,gaps); m=fig('mean',r,gaps); d=fig(TR[turn-1],r,gaps,crit)
            if t[2] or d[2]: fin.append(gone(t[2] or d[2]))
            else:
                b=t[0]; row=0 if b>0 or(b==0 and zero==0) else 1 if b==0 else 2; col=0 if d[0]==1 else 1 if d[0]==0 and flat else 2; fin.append(OK(3*row+col+1))
            st+=[cell(t),cell(m),cell(d),t[3]]
    elif e==305:
        least,gaps,crit=a; tr=[cell(fig('trend',one([y[0] for y in ys]),gaps,crit)) for _,ys in sheds]; ar=[o[0] for o,_ in sheds]
        kn=[c[0] for c in tr if not c[1]]; b=firstbad(tr); share=gone(b) if b and not(gaps and kn) else OK(R(F(10**6*kn.count(-1),len(kn))))
        fin=[sum(1 for c in ar if not c[1] and c[0]>least),share]; st=[sum(1 for c in ar if not c[1]),kn.count(-1),len(kn)]+tr
    elif e in(311,316):
        S=[]
        for i,(o,ys) in enumerate(sheds):
            if e==311:
                turn,gaps,crit,unknown,unrated=a; aq,cl=code(0,names[2*i]),code(1,names[2*i+1]); d=cell(fig(TR[turn-1],one([y[0] for y in ys]),gaps,crit))
                c2=gone(4) if unrated and cl==(4,0) else cl; s=pat([cond(c2,lambda v:v!=0),cond(d,lambda v:v==-1)],unknown)
                ex=gone(aq[1]) if aq[1] else OK(0) if aq[0]==0 else gone(cl[1]) if cl[1] else gone(5) if cl[0]==4 else OK(cl[0]+1); st+=[s,ex,cl,d]
            else:
                gaps,crit,unknown,c,dd=a; m=fig('ratios',[(y[0],y[1]) for y in ys],gaps); d=cell(fig('trend',one([y[1] for y in ys]),gaps,crit))
                q=gone(m[2]) if m[2] else OK(F(m[0],m[1])); s=pat([cond(q,lambda v:v<F(c,dd)),cond(d,lambda v:v==-1)],unknown); st+=[s,cell(m,10**6),d]
            S.append((s,o[0]))
        fin=[cell(fig('total',S,gaps)),cell(fig('mean',S,gaps),10**6)]
    elif e==308:
        weeks,edge,gaps,ratio=a
        for _,ys in sheds:
            grp=[[],[],[]]; fw=0
            for y in ys:
                r=firstbad(y[:2]); fw=fw or r
                if r: grp[2].append(y); continue
                n=y[0][0]+y[1][0]; grp[0 if(n>=weeks if edge==0 else n>weeks) else 1].append(y)
            for g in grp[:2]:
                chg=[]
                for y in g:
                    b=firstbad(y[4:7]); chg.append(gone(b) if b else OK(sum(c[0] for c in y[4:7])))
                def head(cells2):  # rows of several cells
                    u=[r for r in cells2 if not firstbad(r)]; b=[firstbad(r) for r in cells2 if firstbad(r)]
                    why= fw if (not gaps and fw) else 5 if not cells2 else 0 if not b or(gaps and u) else b[0]
                    return u,why
                fin.append(len(g))
                u,why=head([[y[2]] for y in g]); fin+=[gone(why) if why else OK(R(F(sum(r[0][0] for r in u),len(u)))),len(u)]
                u,why=head([[c] for c in chg]); s=sum(r[0][0] for r in u); fin+=[gone(why) if why else OK(R(F(s,len(u)))),len(u),gone(why) if why else OK((s>0)-(s<0)),len(u)]
                u,why=head([[y[2],y[3]] for y in g]); 
                if not why:
                    if ratio==0:
                        s=sum(r[0][0] for r in u); p=gone(5) if s<=0 else OK(R(F(10**6*sum(r[1][0] for r in u),s)))
                    else:
                        z=[F(r[1][0],r[0][0]) for r in u if r[0][0]>0]; p=OK(R(10**6*sum(z)/len(z))) if z else gone(5)
                else: p=gone(why)
                fin+=[p,len(u)]
            st.append(len(grp[2]))
    elif e==306:
        ww,filled,gaps=a; yr=0
        for y in range(Y):
            if any(not s[1][y][3][1] and (filled or s[1][y][3][0]!=0) for s in sheds): yr=y+1
        me=sheds[ww-1]; area=me[0][0]
        sf=me[1][yr-1][3] if yr else gone(1 if all(s[1][y][3][1]==1 for s in sheds for y in range(Y)) else 5)
        fin=[yr,sf,cell(fig('ratio',[(sf,area)],gaps),10**6)]+[cell(fig('ratio',[(y[i],area) for y in me[1]],gaps),10**6) for i in(1,2)]
        st=[cell(fig('ratio',[(s[1][y][i],s[1][y][3]) for s in sheds],gaps),10**6) for y in range(Y) for i in range(3)]
    elif e==304:
        gaps,low,high,c,d=a; cl=[]
        for o,ys in sheds:
            f=fig('ratio',[(y[1],o[0]) for y in ys],gaps); q=None if f[2] else F(10**6*f[0],f[1]); cl.append(gone(f[2]) if f[2] else OK(1 if q<=low else 3 if q>=high else 2))
        kn=[x[0] for x in cl if not x[1]]; b=firstbad(cl)
        fin=[gone(b) if b and not(gaps and kn) else OK(next((v for v in(1,2,3) if kn.count(v)*d>=c*len(kn)),0))]
        st=[kn.count(v) for v in(1,2,3)]
        for y in range(Y):
            rows=[s[1][y]+[s[0][0]] for s in sheds]; u=[r for r in rows if not firstbad(r)]; b=firstbad([x for r in rows for x in r]); L=sum(r[3][0] for r in u); why=b if b and not(gaps and u) else 0 if L else 5
            t=[sum(r[i][0] for r in u) for i in range(3)]; t.append(max(0,L-sum(t))); st+=[gone(why) if why else OK(R(F(10**6*v,L))) for v in t]
        st+=cl
    elif e==300:
        for o,_ in sheds:
            b=firstbad(o[2:]); s=gone(b) if b else OK(sum(x[0] for x in o[2:])); st.append(s); fin+=[cond(x,lambda v:v>l) for x,l in zip((o[0],o[1],s),a)] if 0 else [cond(o[0],lambda v:v>a[0]),cond(o[1],lambda v:v>a[1]),cond(s,lambda v:v>a[2])]
    elif e==312:
        for _,ys in sheds:
            for m,o,s in ys:
                b=firstbad([m,o,s]); fin.append(gone(b) if b else OK(R(F(10**4*(m[0]+2*o[0]+3*s[0]),6)))); b=firstbad([o,s]); fin.append(gone(b) if b else OK(int(o[0]+s[0]>=a[0]+a[1])))
    elif e==313:
        gaps,weigh=a; f=fig('frequent',one([s[0][0] for s in sheds]),gaps); fin=[cell(f)]+[cell(fig('mean',[(s[0][i],s[0][1] if weigh else OK(1)) for s in sheds],gaps)) for i in range(2,7)]
        st=[0 if f[2] else sum(s[0][0]==(f[0],0) for s in sheds),f[3]]
    elif e==298:
        ww,on,limit,gaps=a; m=[cell(fig('mean',[(s[0][i],s[0][0]) for s in sheds],gaps)) for i in range(1,6)]; me=list(sheds[ww-1][0][1:]); fin=[differs(me,m,on,limit)]; st=largest(me)+largest(m)+m
    return [0]+[z for x in fin+st for z in(w(x) if isinstance(x,tuple) else [x])]
def nw(n): return [0,n] if isinstance(n,int) else [1,len(n),*n]
def line(e,W,Y,a,sheds,names=None):
    return [17,e,W,Y,*a,*[z for n in names or [] for z in nw(n)],*[z for o,ys in sheds for c in [*o,*[c for y in ys for c in y]] for z in w(c)]]
def rows(c,how,gaps,scale,crit,table):
    n=len(table[0]) if table else 0
    if not(1<=how<=(7 if c==1 else 4) and gaps in(0,1) and 1<=scale<=10**6 and 0<=crit<=10**9) or(c==2 and any((y[0] or 0)<0 for r in table for _,y in r)): return [11]
    if not 1<=len(table)<=10**6 or n>(100 if how==4 else 1000 if how>4 else 10**6): return [12]
    if not rngs([z for r in table for p in r for z in p],-A14,A14): return [13]
    out=[0]
    for r in table:
        f=fig(HOW[how-1],r,gaps,crit); out+=w(cell(f,scale))+(['M','M',f[2]] if f[2] else [f[0],f[1],0])+[f[3]]
    return out
def rowline(c,how,gaps,scale,crit,table): return [15,c,how,gaps,scale,crit,len(table),len(table[0]) if table else 0,*[z for r in table for x,y in r for z in w(x)+(w(y) if c==2 else [])]]
def names(t,l):
    if t not in(0,1): return [11]
    if not 1<=len(l)<=10**5 or any(not isinstance(n,int) and len(n)>1000 for n in l): return [12]
    if any(not 1<=n<=5 if isinstance(n,int) else any(not 0<=c<=1114111 for c in n) for n in l): return [13]
    return [0]+[z for n in l for c in [code(t,n)] for z in w(c)+(['M','M',c[1]] if c[1] else [c[0],1,0])]
def nameline(t,l): return [16,t,len(l),*[z for n in l for z in nw(n)]]
