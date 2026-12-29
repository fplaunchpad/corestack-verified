"""The stages and their joins once more, from their descriptions and with exact fractions, to compare
the proved program with on made-up watersheds. Written without the OCaml or JavaScript text."""
import datetime as dt, math
from decimal import Decimal as D, getcontext, ROUND_HALF_UP
from fractions import Fraction as F
getcontext().prec=40
CN={'trees':(30,55,70,77),'shrub':(39,61,74,80),'bare':(49,69,79,84),'crops':(64,75,82,85),'built':(82,88,91,93)}
def reten(cov,g,b):
    s=D(1)/2 if b>=100 else D(2*b+1)/400
    c=D(CN[cov][g]); w=c*(D('0.00673')*(100-c)).exp()
    c=(w-c)/3*(1-2*(-D('13.86')*s).exp())+c
    o=[]
    for x in (D('4.2')*c/(10-D('0.058')*c), c, 23*c/(10+D('0.13')*c)):
        o.append(int(((D(25400)/x-254)*1000).to_integral_value(ROUND_HALF_UP)))
    return o
memo={}
def R(cov,g,b):
    k=(cov,g,b)
    if k not in memo: memo[k]=reten(*k)
    return memo[k]
# class -> cover by season, from the prose of the README
def cover(k,s):
    if k==1: return 'built'
    if k in(2,3,4): return 'water'
    if k in(6,13): return 'trees'
    if k==7: return 'bare'
    if k in(5,12): return 'shrub'
    sown={8:[0],9:[1],10:[0,1],11:[0,1,2]}[k]
    return 'crops' if s in sown else 'shrub'
GRP={0:3,1:0,2:1,3:2,4:3,11:0,12:1,13:2,14:3}
D0=dt.date(2017,6,26)
def ys(d):
    x=D0+dt.timedelta(days=d); y=x.year-2017-(x.month<7)
    return y, 0 if 7<=x.month<=10 else 1 if x.month in(11,12,1,2) else 2
def binof(g): return min(math.floor(F(g,100)+F(1,2))//50,100)
def scs(p,S): # um
    if 5*p<=S: return 0
    return math.floor(F((5*p-S)**2,5*(5*p+4*S)))
def runoff(parts,years,ro,rain,d):
    P=rain[d]; b=rain[d-5:d]
    if P<0 or min(b)<0: return -1
    a5=sum(b); w=0 if a5<=35000 else 1 if a5<=52500 else 2
    y,s=ys(d); top=A=0
    for k,so,g,ar in parts:
        a=ar[y]
        if k==0 or a==0: continue
        c=cover(k,s)
        q=(P if ro else 0) if c=='water' else scs(P,R(c,GRP[so],binof(g))[w])
        top+=q*a; A+=a
    return top//A if A else -1
def balance(p,q,et):
    o=[];ok=True;st=0
    for i,e in enumerate(et):
        a=p[14*i:14*i+14];b=q[14*i:14*i+14]
        ra=-1 if min(a)<0 else sum(a); rb=-1 if min(b)<0 else sum(b)
        kn=ra>=0 and rb>=0 and e>=0; ch=ra-rb-e if kn else 0
        ok=ok and kn; st+=ch
        o+=[14*i,14,ra,rb,e,int(kn),ch,int(ok),st if ok else 0]
    return o
def crops(areas): # list of 14-lists
    kn=[a[13]==0 and sum(a)>0 for a in areas]
    sown=[a[7]+a[8]+a[9]+a[10] for a in areas]
    m=max([s for s,k in zip(sown,kn) if k],default=-1); o=[]
    for a,k,s in zip(areas,kn,sown):
        c=a[7]+a[8]+2*a[9]+3*a[10]
        o+=[s,a[7]+a[9]+a[10],c,c*10000//s if s else -1,s*10000//m if m>0 else -1,c*10000//m if m>0 else -1] if k else [-1]*6
    return o
def drought(areas,j,W,land=None):
    # land: the area sown and the usual area, both 8 times, or -1. Without it they come from the areas of the classes.
    # W: rain[j][52] normal spi known vci mai onset
    def kh(y):
        if y>=len(areas): return None
        a=areas[y]
        if a[13]>0 or sum(a)==0: return None
        return a[7]+a[9]+a[10]
    if land is None:
        base=[kh(y) for y in range(8)]; k=kh(j)
        land=[-1,-1] if None in base or k is None else [k*8,sum(base)]
    lev=0
    if land[0]>=0 and land[1]>0:
        r=F(*land); lev=2 if r<=F(3,4) else 1 if r<F(17,20) else 0
    rain,nor,spi,kn,vci,mai,on=[x[j] for x in W]
    on=on[0] if isinstance(on,list) else on
    onset=None if on<0 or on>43 else max(on,19)
    dry=lambda w: rain[w-1]>=0 and nor[w-1]>=0 and F(rain[w-1])<F(nor[w-1],2)
    win={}
    for w in range(19,41):
        i=w-19; rr=rain[w-1:w+3]; nn=nor[w-1:w+3]
        t=all(dry(x) for x in range(w,w+4))
        if min(rr)>=0 and min(nn)>=0 and sum(nn)>0: t|= F(sum(rr),sum(nn))<=F(4,10)
        if kn[i]==1: t|= F(spi[i],10000)<F(-3,2)
        v=0 if vci[i]<0 else 2 if vci[i]<4000 else 1 if vci[i]<6000 else 0
        m=0 if mai[i]<0 else 2 if mai[i]<=5000 else 1 if mai[i]<=7500 else 0
        L=sorted((v,m,lev))
        c=3 if L[1]==2 and L[0]>=1 else 2 if L[1]>=1 else 1
        win[w]=c if t and onset is not None and w>=onset else 0
    lab=[max(win.get(x,0) for x in range(w-3,w+1)) for w in range(19,44)]
    best=run=0
    for w in range(19,44):
        run=run+1 if onset is not None and w>=onset and dry(w) else 0; best=max(best,run)
    return ([-1 if onset is None else onset-19],[best if best>=4 else 0],lab,list(win.values()))
