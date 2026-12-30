"""rule_11.md sections 2, 3, 6 with rule 9 section 6 and rule 1 section 5, from the words. Written before model.py, the second program and the proof were opened. ask(line) -> words, or a list of allowed answers' words with '?' where the rule allows reason 5."""
from fractions import Fraction as F
from wn import windows, near
P=10**90
def pi_():
    def at(n):
        s=t=P*10**10//n; k=1; g=-1
        while t: t//=n*n; k+=2; s+=g*(t//k); g=-g
        return s
    return (16*at(5)-4*at(239))//10**10
PI=pi_()
def cos(phi):
    x=phi.numerator*PI//(180*phi.denominator); t=s=P; k=0
    while t: k+=2; t=-t*x//P*x//P//(k*(k-1)) if t else 0; s+=t; 
    return F(s,P)
# the floor divisions above err by a few units of 10^-90 at each of some 60 terms
EPS=F(1,10**80)
def place(lam,phi):
    if lam==0 or phi==0: c=F(1); ex=True
    elif abs(phi)==60: c=F(1,2); ex=True
    else: c=cos(phi); ex=False
    C=240*(180+lam*c)-F(1,2); return C,(None if ex else EPS),240*(90-phi)-F(1,2)
class No(Exception): pass
def ask(l):
    try: return _ask(l)
    except No: return [2]
def _ask(l):
    p=0
    def one(m=False):
        nonlocal p
        if p>=len(l): raise No
        v=l[p]; p+=1
        if v is None and not m: raise No
        return v
    way=one(); w=[one() for _ in range(5)]
    if way not in(0,1,2,3) or (way==3 and w[4] not in(0,1,2)) or any(w[{0:2,1:3,2:1,3:5}[way]:]): raise No
    form=one()
    if form==0: pos=[one() for _ in range(3)]
    elif form==1: pos=[one() for _ in range(6)]
    else: raise No
    k0,r0,W,H,lo,hi,sh,by,wh,least,a,b,n=[one() for _ in range(13)]
    if any(x not in(0,1) for x in(sh,by,wh)) or n<0: raise No
    cells_=max(W,0)*max(H,0)   # a block without a width or a height has no numbers, and is refused as Block
    im=[]
    for _ in range(n): d,s=one(),one(); im.append((d,s,[one(True) for _ in range(cells_)]))
    if p!=len(l): raise No
    ws=windows(way,*w)
    if ws==11: return [11]
    if ws==13 or n>1000: return [13]
    E=10**18
    if form==0:
        x,y,u=pos
        if not 1<=u<=E: return [14]
        lam,phi=F(x,u),F(y,u)
    else:
        we,no,sz,u,co,ro=pos
        if not(1<=u<=E and 1<=sz<=E and 0<=co<=10**7 and 0<=ro<=10**7): return [14]
        lam,phi=F(2*we+(2*co+1)*sz,2*u),F(2*no-(2*ro+1)*sz,2*u)
    if abs(lam)>180 or abs(phi)>60: return [14]
    if not(1<=W<=400 and 1<=H<=400 and k0>=0 and r0>=0 and k0+W<=86400 and r0+H<=43200): return [15]
    e=-1
    for d,s,_ in im:
        if not(0<=d<=84005 and 1<=s<=8) or d<e: return [16]
        e=d+s
    if any(v is not None and abs(v)>10**6 for *_,z in im for v in z) or abs(lo)>10**9 or abs(hi)>10**9 or lo>hi: return [17]
    if not 1<=least<=366: return [18]
    if not(1<=a<=10**9 and 1<=b<=10**9): return [19]
    C,eps,L=place(lam,phi); r=L.numerator//L.denominator; dn=L-r; k=C.numerator//C.denominator
    if eps and (C-eps).__floor__()!=(C+eps).__floor__(): raise RuntimeError('open')
    R=C-k
    cells=[]
    for dx,wx in ((0,(F(1),F(-1))),(1,(F(0),F(1)))):
        for dy,wy in ((0,1-dn),(1,dn)):
            if wy==0 or (dx==1 and R==0): continue
            cells.append((k+dx,r+dy,wx[0]*wy,wx[1]*wy))
    if any(not(k0<=x<k0+W and r0<=y<r0+H) for x,y,*_ in cells): return [20]
    vals=[]
    for d,s,z in im:
        g=[(v,A,B) for x,y,A,B in cells for v in [z[(y-r0)*W+x-k0]] if v is not None and lo<=v<=hi]
        if not g or (sh==0 and len(g)<len(cells)): vals.append(None); continue
        na,nb,da,db=(sum((v*A for v,A,B in g),F(0)),sum((v*B for v,A,B in g),F(0)),sum((A for _,A,B in g),F(0)),sum((B for _,A,B in g),F(0)))
        vals.append((na,nb,da,db))
    out=[0,k,r]
    for f,t in ws:
        got=[]
        for (d,s,_),v in zip(im,vals):
            c=(s if f<=d<t else 0) if by==0 else max(0,min(d+s,t)-max(d,f))
            if c: got.append((c,s,v))
        g=[x for x in got if x[2] is not None]
        if not got: out+=[None,1,0,0]; continue
        if not g: out+=[None,2,0,0]; continue
        days=sum(x[0] for x in g)
        if by and days<least: out+=[None,3,len(g),days]; continue
        A=B=F(0); rest=[F(0),F(0)]
        for c,s,(na,nb,da,db) in g:
            q=F(c,s) if by else F(1)
            if db==0: A+=q*na/da; B+=q*nb/da
            else:
                e_=[q*(na+nb*x)/(da+db*x) for x in ((R-eps,R+eps) if eps else (R,R))]; rest[0]+=min(e_); rest[1]+=max(e_)
        e_=[A+B*x for x in ((R-eps,R+eps) if eps else (R,R))]
        den=(F(days) if by else 8*len(g)) if wh else 1
        u=[near(x*a/(den*b)) for x in (min(e_)+rest[0],max(e_)+rest[1])]
        out+=[u[0] if u[0]==u[1] else '?',0,len(g),days]
    return out
