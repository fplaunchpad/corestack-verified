"""The reviewer's own reading of rule_10 section 2 (with rule 1 s.2, rule 8 s.3, rule 9 s.6). Written before model.py and reference/image_chains_2 were read."""
import datetime as D, random, re, subprocess, sys, math
from fractions import Fraction as F
NAMES='MSAVI NDMI NDVI NDWI SAVI NDBI NDIIB7 Albedo LST Rainf_tavg RootMoist_inst SoilMoi0_10cm_inst CanopInt_inst AvgSurfT_inst Qair_f_inst Wind_f_inst Psurf_f_inst SoilTMP0_10cm_inst Qsb_acc Swnet_tavg Lwnet_tavg Qg_tavg Qh_tavg Qle_tavg SWdown_f_tavg Tair_f_inst'.split()
H=3600*1000; DAY=24*H; E18=10**18; TOP=84005
class No(Exception): pass
def day(y,m):
    y+= (m-1)//12; m=(m-1)%12+1
    return (D.date(y,m,1)-D.date(1970,1,1)).days
def windows(w):
    k=w[0]; W=lambda ok: ok or bad(11)
    def bad(n): raise No(n)
    ok=lambda d:0<=d<=TOP
    if k==0:
        a,b=w[1:3]; W(ok(a) and ok(b) and a<=b); return [(a,b)]
    if k==1:
        y,m,n=w[1:4]; W(1<=m<=12 and 1970<=y<=2199)
        if n>0: # any window ending after the last day
            ym=y*12+m-1+n
            W(ym<=2199*12+11)   # last end is 1 Dec 2199
        if not 1<=n<=1000: bad(13)
        return [(day(y,m+i),day(y,m+i+1)) for i in range(n)]
    if k==2:
        y=w[1]; W(1970<=y<=2198); return [(day(y,7),day(y+1,7))]
    a,b,s,l,e=w[1:6]; W(ok(a) and ok(b) and a<=b and 1<=s<=366 and 1<=l<=366)
    out=[]; n=0; t=a
    while t<=b:
        n+=1; end=t+l
        if e==0: end=min(end,b)
        if e==2 and end>b: t+=s; continue
        W(end<=TOP); out.append((t,end)); t+=s
    if n>1000: bad(13)
    return out
def tree(t):
    """to a nested form: Fraction leaf, or (feature, limit, yes, no); None when bad"""
    if isinstance(t,str): return text(t)
    n=len(t)
    if not 1<=n<=100000: return None
    seen=[0]*n
    for i,x in enumerate(t):
        if len(x)==1:
            if abs(x[0])>10**9: return None
        else:
            f,l,a,b=x
            if not(0<=f<=25 and abs(l)<=E18 and i<a<n and i<b<n): return None
            seen[a]+=1; seen[b]+=1
    if seen[0] or any(c!=1 for c in seen[1:]): return None
    done={}
    for i in reversed(range(n)):
        x=t[i]; done[i]=F(x[0]) if len(x)==1 else (x[0],F(x[1],10**9),done[x[2]],done[x[3]])
    return done[0]
NUM=r'(?:\d+\.?\d*|\.\d+)'
def dec(s,k):
    m=re.fullmatch(r'(-?)(\d+)(?:\.(\d{1,%d}))?'%k,s)
    if not m: raise ValueError
    v=F(int(m[2]+(m[3] or '')),10**len(m[3] or '')); return -v if m[1] else v
def text(s):
    if not s.endswith('\n'): return None
    ls=s[:-1].split('\n'); pos=0
    try:
        m=re.fullmatch(rf'1\) root {NUM} {NUM} (-?{NUM}) \({NUM}\)( \*)?',ls[0],re.A)
        if not m: return None
        pos=1
        def kids(k,depth):
            nonlocal pos
            r=[]; q=[]
            for c,op in ((2*k,'<='),(2*k+1,'>')):
                m=re.fullmatch(rf'( *){c}\) (\w+) {op} (\S+) {NUM} {NUM} (-?{NUM})( \*)?',ls[pos],re.A)
                if not m or len(m[1])!=2*depth: raise ValueError
                q.append((m[2],m[3])); pos+=1
                r.append(leaf(m[4]) if m[5] else kids(c,depth+1))
            if q[0]!=q[1]: raise ValueError
            l=dec(q[0][1],9)
            if abs(l)>10**9: raise ValueError
            return (NAMES.index(q[0][0]),l,*r)
        def leaf(v):
            v=dec(v,6)*10**6
            if abs(v)>10**9: raise ValueError
            return v
        r=leaf(m[1]) if m[2] else kids(1,1)
        return r if pos==len(ls) else None
    except (ValueError,IndexError): return None
def frac(p,q): return F(0) if p+q==0 else F(p-q,p+q)
def go(t,at):
    while isinstance(t,tuple): t=t[2] if at(t[0],t[1]) else t[3]
    return t
def value(q,s,trees):
    t,*b=s
    if None in b: return None
    near=[w for w in q['weather'] if -12*H<=w[0]-t<12*H]
    if not near: return None
    n=q['side']**2; feats=[]
    r,u=F(q['right'],10**9),F(q['up'],10**9); wt=[(1-r)*(1-u),r*(1-u),(1-r)*u,r*u]
    for k in range(17):
        cs=[]
        for c in range(4):
            cell=[]
            for j in range(n):
                xs=[w[1][k][c][j] for w in near if w[1][k][c][j] is not None]
                if xs: cell.append(F(sum(xs),len(xs)))
            cs.append(sum(cell)/len(cell) if cell else None)
        use=[(w,c) for w,c in zip(wt,cs) if w]
        if q['short']==0 and any(c is None for _,c in use): return None
        use=[(w,c) for w,c in use if c is not None]
        if not use: return None
        feats.append(sum(w*c for w,c in use)/sum(w for w,_ in use)/10**9)
    B1,B2,B3,B4,B5,B6,B7,T=b
    f=[None,frac(B5,B6),frac(B5,B4),frac(B3,B5),F(3,2)*(B5-B4)/(B5+B4+F(1,2)),frac(B6,B5),frac(B5,B7),
       (F(356*B1+130*B2+373*B3+85*B4+72*B5-18,1000))/F(1016,1000), F(341802,10**8)*T+149]+feats
    disc=(2*B5+1)**2-8*(B5-B4)
    def at(i,l):
        if i: return f[i]<=l
        z=2*B5+1-2*l         # (z' - sqrt(disc))/2 <= l  iff sqrt(disc) >= z
        return z<=0 or disc>=z*z
    return sum(go(t,at) for t in trees)/len(trees)
def answer(q):
    try:
        ws=windows(q['w'])
        def need(c,n):
            if not c: raise No(n)
        need(len(q['scenes'])<=100 and len(q['weather'])<=1000 and 1<=q['side']<=4,13)
        need(all(v is None or 0<=v<=65535 for s in q['scenes'] for v in s[1:]),14)
        T=lambda t:0<=t<=10**13
        wt=[w[0] for w in q['weather']]
        need(all(T(s[0]) for s in q['scenes']) and all(map(T,wt)) and all(a<b for a,b in zip(wt,wt[1:])),15)
        need(all(v is None or abs(v)<=E18 for w in q['weather'] for k in w[1] for c in k for v in c),16)
        need(0<=q['right']<=10**9 and 0<=q['up']<=10**9,17)
        trees=[tree(t) for t in q['trees']]
        need(1<=len(trees)<=1000 and None not in trees,18)
        need(1<=q['a']<=10**9 and 1<=q['b']<=10**9,19)
        out=[0]; vals=[(s[0],value(q,s,trees)) for s in q['scenes']]
        for a,b in ws:
            i=[v for t,v in vals if a*DAY<=t<b*DAY]; j=[v for v in i if v is not None]
            out+= [None,1,0,0] if not i else [None,2,len(i),0] if not j else [math.floor(sum(j)/len(j)*q['a']/q['b']+F(1,2)),0,len(i),len(j)]
        return out
    except No as e: return [e.args[0]]
def line(q):
    o=[*q['w'],q['right'],q['up'],q['short'],q['a'],q['b'],q['side'],len(q['scenes'])]
    for s in q['scenes']: o+=s
    o.append(len(q['weather']))
    for t,k in q['weather']: o+=[t]+[k[i][c][j] for j in range(q['side']**2) for i in range(17) for c in range(4)]
    o.append(len(q['trees']))
    for t in q['trees']:
        if isinstance(t,str): o+=[-1,len(t),*map(ord,t)]
        else:
            o.append(len(t))
            for x in t: o+=[0,*x] if len(x)==1 else [1,*x]
    return show(o)
def show(o): return ' '.join('M' if x is None else str(x) for x in o)
def run(prog,qs,tmp):
    open(tmp+'/in','w').write(''.join(line(q)+'\n' for q in qs)); r=subprocess.run([prog,tmp+'/in',tmp+'/out'],capture_output=True); assert r.returncode==0,r
    return open(tmp+'/out').read().split('\n')[:-1]
