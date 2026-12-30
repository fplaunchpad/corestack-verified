"""Second reviewer's own reading of rule_9 (sections 2-6, 3), written from the rule and the README's format alone.
   python3 -I own.py BINDIR SEED COUNT TMP"""
import sys, random, subprocess, struct, datetime
from fractions import Fraction as F
from decimal import Decimal as D, getcontext, localcontext
getcontext().prec=140; getcontext().Emin=-10**9; getcontext().Emax=10**9
M=None; DAY=86400000; LAST=84005
E0=datetime.date(1970,1,1).toordinal()
def near(v): return (2*v.numerator+v.denominator)//(2*v.denominator) if isinstance(v,F) else v
def dayof(y,m,d=1):
    y+=(m-1)//12; m=(m-1)%12+1
    return datetime.date(y,m,d).toordinal()-E0
def yearof(d): return datetime.date.fromordinal(d+E0).year
class Ref(Exception): pass
def need(c,n):
    if not c: raise Ref(n)
def windows(w):
    k,a,b,c,d,e=w
    if k==0:
        need(0<=a<=LAST and 0<=b<=LAST and a<=b,'Window'); return [(a,b)],True
    if k==1:
        need(1970<=a<=2199 and 1<=b<=12,'Window')
        # any window ends after the last day
        tot=(a-1970)*12+b-1
        need(c<=0 or tot+c<=(2199-1970)*12+11,'Window')
        return [(dayof(a,b+i),dayof(a,b+i+1)) for i in range(max(0,c))], 1<=c<=1000
    if k==2:
        need(1970<=a<=2198,'Window'); return [(dayof(a,7),dayof(a+1,7))],True
    need(0<=a<=LAST and 0<=b<=LAST and a<=b and 1<=c<=366 and 1<=d<=366,'Window')
    n=(b-a)//c+1; r=[]
    for i in range(n):
        s=a+i*c; t=s+d
        if e==0: t=min(t,b)
        if e==2 and t>b: continue
        need(t<=LAST,'Window'); r.append((s,t))
    return r, n<=1000
def lin(x,ls):
    for (k,m,c,d) in ls: x= (m*x+c)/F(d) if k==0 else (d*x-c)/F(m)
    return x
def dec(nn,e): return M if nn is M else F(nn,2**e)
def ok(v,lo,hi): return lo<=v<=hi
def tanhD(q):
    if q==0: return D(0)
    x=D(q.numerator)/D(q.denominator)
    if x>400: return D(1)
    ex=(-2*x).exp()
    if x<D('1e-20'): return x-x*x*x/3
    return (1-ex)/(1+ex)
def values(q):
    """returns list of words; for kernel 'close' positions are given"""
    what,w,zone,below,zero,a,b,sensors,images=q
    try:
        ws,sz=windows(w); need(ok(zone,-720,840),'Zone'); need(sz,'Size')
        need(1<=len(sensors)<=8 and len(images)<=10000 and all(len(s[0])<=4 and len(s[1])<=3 and len(s[2])<=3 for s in sensors),'Size')
        for ms,lp,lq,lim in sensors:
            need(all(ok(x,0,65535) for x in ms),'Sensor')
            for l in lp+lq: need(ok(l[1],1,10**9) and ok(l[2],-10**12,10**12) and ok(l[3],1,10**9),'Sensor')
            if lim: need(ok(lim[0],-10**12,10**12) and ok(lim[1],-10**12,10**12) and lim[0]<=lim[1] and ok(lim[2],1,10**9),'Sensor')
        need(all(ok(i[1],1,len(sensors)) for i in images),'Sensor')
        need(all(ok(i[0],0,10**13) for i in images),'Time')
        need(all(x is M or ok(x,0,65535) for i in images for x in i[2]),'Quality')
        for i in images:
            for (n,e) in i[3:5]: need(ok(e,0,149) and (n is M or ok(n,-10**16,10**16)),'Value')
        need(ok(a,1,10**9) and ok(b,1,10**9),'Scale')
    except Ref as r:
        return [dict(Window=11,Zone=12,Size=13,Sensor=14,Time=15,Quality=16,Value=17,Scale=18)[r.args[0]]],set()
    vals=[]
    for t,s,qs,p,qq in images:
        ms,lp,lq,lim=sensors[s-1]
        cl=all(x is not M and (x&m)==0 for x,m in zip(qs,ms))
        r=[]
        for x,ls in((p,lp),(qq,lq)):
            v=dec(*x) if cl else M
            if v is not M:
                v=lin(v,ls)
                if lim and (v<F(lim[0],lim[2]) or v>F(lim[1],lim[2])): v=M
            r.append(v)
        p1,q1=r
        if p1 is M or q1 is M: ix=M
        elif below==0 and (p1<0 or q1<0): ix=M
        elif p1+q1==0: ix= F(0) if zero else M
        else: ix=(p1-q1)/(p1+q1)
        vals.append((t,p1,q1,ix))
    out=[0]; close=set()
    for (f,to) in ws:
        ins=[v for v in vals if f*DAY-zone*60000<=v[0]<to*DAY-zone*60000]; n=len(ins)
        if what==1:
            P=[v[1] for v in ins if v[1] is not M]; Q=[v[2] for v in ins if v[2] is not M]
            tail=[n,len(P),len(Q)]
            if n==0: h=[M,1]
            elif not P or not Q: h=[M,2]
            else:
                p1=sum(P)/len(P); q1=sum(Q)/len(Q)
                if below==0 and (p1<0 or q1<0): h=[M,3]
                elif p1+q1==0: h=[0 if zero else M,4]
                else: h=[near(F((p1-q1)/(p1+q1)*a/b)),0]
            out+=h+tail; continue
        ks=[v[3] for v in ins if v[3] is not M]; k=len(ks)
        if n==0: h=[M,1]
        elif k==0: h=[M,2]
        elif what==2:
            ks.sort(); h=[near(F((ks[(k-1)//2]+ks[k//2])/2*a/b)),0]
        elif what==3: h=[near(F(sum(ks)/k*a/b)),0]
        else:
            ks=sorted(x*x for x in ks); s,t=ks[(k-1)//2],ks[k//2]
            if t==0: h=[0,0]
            else:
                x=(tanhD(s)+tanhD(t))/2*D(a)/D(b)+D('0.5')
                g=int(x.to_integral_value(rounding='ROUND_FLOOR'))
                if x==g and False: pass
                dist=min(abs(x-g),abs(x-g-1))
                if dist<D('1e-60'):   # only possible from below: tanh < 1
                    g=int((x-D('1e-60')*2).to_integral_value(rounding='ROUND_FLOOR'))
                h=[g,0]
                if dist*D(b)/D(b)<=D('1.0000001e-30'): close.add(len(out))
        out+=h+[n,k]
    return out,close
def cells(q):
    w,right,up,lo,hi,short,by,what,least,a,b,images=q
    try:
        ws,sz=windows(w); need(sz and len(images)<=1000,'Size')
        need(ok(right,0,10**9) and ok(up,0,10**9),'Place')
        p=None
        for i in images:
            need(ok(i[0],0,LAST) and ok(i[1],1,8),'Image')
        for i,j in zip(images,images[1:]): need(i[0]+i[1]<=j[0],'Image')
        need(all(x is M or ok(x,-10**6,10**6) for i in images for x in i[2]) and ok(lo,-10**9,10**9) and ok(hi,-10**9,10**9) and lo<=hi,'Value')
        need(ok(least,1,366),'Least'); need(ok(a,1,10**9) and ok(b,1,10**9),'Scale')
    except Ref as r: return [dict(Window=11,Size=13,Place=14,Image=15,Value=16,Least=17,Scale=18)[r.args[0]]],set()
    u=F(right,10**9); v=F(up,10**9); wt=[(1-u)*(1-v),u*(1-v),(1-u)*v,u*v]
    vs=[]
    for d,s,xs in images:
        xs=[M if x is M or x<lo or x>hi else x for x in xs]
        use=[(g,x) for g,x in zip(wt,xs) if g!=0]
        if short==0 and any(x is M for g,x in use): val=M
        else:
            use=[(g,x) for g,x in use if x is not M]
            val=sum(g*x for g,x in use)/sum(g for g,x in use) if use else M
        vs.append((d,s,val))
    out=[0]
    for f,t in ws:
        L=[]
        for d,s,val in vs:
            c=s if f<=d<t else 0
            if by==1: c=max(0,min(t,d+s)-max(f,d))
            if c>0: L.append((val,c,s))
        K=[x for x in L if x[0] is not M]; C=sum(x[1] for x in K)
        if not L: out+=[M,1,0,0]
        elif not K: out+=[M,2,0,0]
        elif by==1 and C<least: out+=[M,3,len(K),C]
        else:
            tot=sum(F(x[0]*x[1])/x[2] for x in K)
            if what==1: tot= tot/C if by==1 else tot/(8*len(K))
            out+=[near(F(tot*a/b)),0,len(K),C]
    return out,set()
def dates(q):
    A,length,ap,bp,lo,hi,least,a,b,groups,ws,maps,ims,years,days=q
    n=len(ws);C=len(maps);T=len(ims)
    try:
        need(1<=C<=1000 and 1<=len(groups)<=300 and T<=1000 and all(g=='all' or 1<=len(g)<=256 for g in groups),'Size')
        need(all(ok(w,1,10**12) for w in ws),'Weight')
        need(all(c is M or ok(c,0,255) for m in maps for c in m) and all(g=='all' or all(ok(c,0,255) for c in g) for g in groups),'Class')
        need(ok(lo,-10**13,10**13) and ok(hi,-10**13,10**13) and lo<=hi,'Limits')
        need(all(x is M or ok(x,-10**13,10**13) for i in ims for x in i),'Value')
        need(ok(least,0,10**6),'Least'); need(ok(a,1,10**9) and ok(b,1,10**12),'Scale')
        need(ok(ap,1,10**9) and ok(bp,1,10**12),'Unit')
        need(ok(A,0,LAST) and all(ok(d,0,LAST) and d>=A for d in days) and ok(length,1,366) and all(ok(y,1970,2199) for y in years) and len(set(years))==C,'Date')
        ys=[]
        for d in days:
            j=0
            while d>A+length*(j+1): j+=1
            ys.append(yearof(A+length*j))
        need(all(y in years for y in ys),'Map')
    except Ref as r: return [dict(Size=11,Weight=12,Class=13,Limits=14,Value=15,Least=16,Scale=17,Map=18,Unit=19,Date=20)[r.args[0]]],set()
    W=sum(ws); out=[0]+ys+[n,W]
    def mem(g,m): return [i for i in range(n) if g=='all' or (m[i] is not M and m[i] in g)]
    for m in maps:
        out.append(sum(w for w,c in zip(ws,m) if c is M))
        for g in groups:
            I=mem(g,m); S=sum(ws[i] for i in I); out+=[len(I),S,M if n==0 else near(F(10**6*S,W)),near(F(S*ap,bp))]
    for im,y in zip(ims,ys):
        m=maps[years.index(y)]
        for g in groups:
            I=mem(g,m); S=sum(ws[i] for i in I); K=[i for i in I if im[i] is not M and lo<=im[i]<=hi]; KK=sum(ws[i] for i in K)
            r=1 if n==0 else 2 if not I else 3 if not K else 4 if KK*10**6<least*S else 0
            out+=[near(F(sum(ws[i]*im[i] for i in K)*a,KK*b)) if r==0 else M,r,len(K),KK,near(F(10**6*KK,S)) if I else M]
    return out,set()
def wr(x): return 'M' if x is M else str(x)
def fv(q):
    what,w,zone,below,zero,a,b,S,I=q; o=[what,*w,zone,below,zero,a,b,len(S)]
    for ms,lp,lq,lim in S:
        o+=[len(ms),*ms,len(lp)]+[x for l in lp for x in l]+[len(lq)]+[x for l in lq for x in l]+([1,*lim] if lim else [0])
    o.append(len(I))
    for t,s,qs,p,qq in I: o+=[t,s,len(qs),*qs,*p,*qq]
    return ' '.join(map(wr,o))
def fc(q):
    w,*r,I=q; o=[*w,*r,len(I)]
    for d,s,x in I: o+=[d,s,*x]
    return ' '.join(map(wr,o))
def fd(q):
    A,length,ap,bp,lo,hi,least,a,b,G,ws,maps,ims,years,days=q
    o=[5,A,length,3,len(maps),ap,bp,1,len(ws),len(G),len(ims),lo,hi,least,a,b]+[-1 if g=='all' else len(g) for g in G]+[c for g in G if g!='all' for c in g]+ws+[c for m in maps for c in m]+[x for i in ims for x in i]+years+days
    return struct.pack('<%dq'%len(o),*[-10**18 if x is M else x for x in o])
R=random.Random()
def pick(*l): return R.choice(l)
def around(*l): return R.choice(l)+R.choice((-1,0,0,0,1))
def rwin(bad):
    k=R.randrange(4)
    if R.random()<bad: x=lambda:pick(-1,0,1,12,13,1969,1970,2198,2199,2200,84004,84005,84006,366,367,1000,1001,17000)
    else: x=None
    if x: return [k]+([x(),x(),0,0,0] if k==0 else [x(),x(),x(),0,0] if k==1 else [x(),0,0,0,0] if k==2 else [x(),x(),x(),x(),R.randrange(3)])
    if k==0: a=pick(0,17000,84000,R.randrange(84000)); return [0,a,a+pick(0,1,5,5),0,0,0]
    if k==1: return [1,pick(1970,1999,2000,2023,2024,2100,2199),R.randint(1,11),pick(1,1,2,14),0,0]
    if k==2: return [2,pick(1970,2023,2024,2099,2198),0,0,0,0]
    a=pick(0,17000,83000); return [3,a,a+pick(0,1,14,16,32,364),pick(1,14,16,366),pick(1,14,16,366),R.randrange(3)]
def base(w): 
    try: L=windows(w)[0]
    except Ref: L=[]
    return L or [(17000,17010)]
def gv(bad):
    w=rwin(bad*.3); L=base(w); zone=pick(0,0,330,-720,840)
    ns=pick(1,1,2,3,8); S=[]
    def line(): return (R.randrange(2),pick(1,275,114061,10**9),pick(0,-2000000,-1630,10**12,-10**12),pick(1,10000,10**7,100000))
    for _ in range(ns):
        S.append([[pick(0,16,24,63,3072,2072,65535,31) for _ in range(pick(0,0,1,2,4))],[line() for _ in range(pick(0,0,1,2,3))],[line() for _ in range(pick(0,0,1,2,3))],pick(None,None,(0,1,1),(-1,3,2),(-10**12,10**12,1))])
        if R.random()<.5: S[-1][2]=list(S[-1][1])
    I=[]
    for _ in range(pick(0,1,2,3,4,5,6,7,12,R.randrange(40),pick(1,1,1,150))):
        s=R.randint(1,ns); f,t=pick(*L); t0=pick(f*DAY-zone*60000,t*DAY-zone*60000,t*DAY-zone*60000-1,f*DAY-zone*60000-1,(f*DAY+R.randrange((t-f)*DAY+1))-zone*60000)
        t0=min(max(t0,0),10**13)
        def v():
            z=R.randrange(9)
            if z==0: return (M,pick(0,149))
            if z==1: return (R.randint(-10**16,10**16),pick(0,30,53,149))
            if z==2: return (R.randint(0,2**24),25)
            if z==3: return (R.randint(7270,43640),0)
            return (R.randint(-1,4),pick(0,0,0,1))
        I.append([t0,s,[pick(0,0,0,0,8,16,64,M,1024,65535) if R.random()<.5 else 0 for _ in S[s-1][0]],v(),v()])
    q=[R.randint(1,4),w,zone,R.randrange(2),R.randrange(2),pick(1,10,1000,10**6,10**9),pick(1,1,1,2,3,10**9),S,I]
    for _ in range(2):
        if R.random()<bad:
            z=R.randrange(13)
            if z==0: q[2]=pick(-721,841)
            if z==1: q[5]=pick(0,10**9+1,-1)
            if z==2: q[6]=pick(0,10**9+1)
            if z==3: S[-1][0]=[pick(65536,-1)] if not I else S[-1][0]
            if z==4 and S[-1][1]: l=list(S[-1][1][-1]); i=R.randint(1,3); l[i]=[0,pick(0,10**9+1),pick(10**12+1,-10**12-1),pick(0,10**9+1)][i]; S[-1][1][-1]=tuple(l)
            if z==5: S[-1][3]=pick((1,0,1),(0,1,0),(0,10**12+1,1),(-10**12-1,1,1),(0,1,10**9+1),(5,5,10**9))
            if z==6 and I: I[-1][1]=pick(0,ns+1)
            if z==7 and I: I[-1][0]=pick(-1,10**13+1,10**13)
            if z==8 and I and I[0][2]: I[0][2][-1]=pick(65536,-1)
            if z==9 and I: I[-1][3]=pick((M,150),(1,150),(M,-1),(10**16+1,0))
            if z==10 and I: I[0][4]=pick((M,150),(1,-1),(-10**16-1,0),(10**16,149))
            if z==11: S+= [[[],[],[],None]]*(9-len(S))
            if z==12: S[0][1]=[(0,1,0,1)]*4
    return q
def gc(bad):
    w=rwin(bad*.3); L=base(w); f,t=pick(*L); I=[]; d=max(0,f-pick(0,3,8,9,20))
    for _ in range(pick(0,1,2,3,5,9,20)):
        s=pick(8,8,8,5,6,1,7)
        if d+s>LAST+8 or d>LAST: break
        z=R.randrange(4)
        I.append([d,s,[M if R.random()<.25 else pick(0,1,10,32700,32701,-1,R.randint(0,400),R.randint(-10**6,10**6)) for _ in range(4)] if z else [R.randint(0,30000)]*4]); d+=s+pick(0,0,0,1,8)
    q=[w,pick(0,0,10**9,1,10**9-1,5*10**8,R.randrange(10**9)),pick(0,0,10**9,1,10**9-1,5*10**8,R.randrange(10**9)),0,32700,R.randrange(2),R.randrange(2),R.randrange(2),pick(1,1,5,8,16,31,366),pick(1,8,100,10**9),pick(1,1,3,10**9),I]
    if R.random()<.2: q[3],q[4]=pick((-10**9,10**9),(0,0),(10,10),(1,32699))
    for _ in range(2):
        if R.random()<bad:
            z=R.randrange(9)
            if z==0: q[1]=pick(-1,10**9+1)
            if z==1: q[2]=pick(-1,10**9+1)
            if z==2: q[3],q[4]=pick((1,0),(-10**9-1,0),(0,10**9+1))
            if z==3: q[8]=pick(0,367,-1)
            if z==4: q[9]=pick(0,10**9+1)
            if z==5: q[10]=pick(0,10**9+1)
            if z==6 and I: I[-1][1]=pick(0,9)
            if z==7 and I: I[0][2]=[pick(10**6+1,-10**6-1,10**6,-10**6)]*4
            if z==8 and I: I[-1][0]=pick(-1,LAST+1,LAST,I[0][0])
    return q
def gd(bad):
    A=pick(17348,17347,0,dayof(R.randint(1971,2150),pick(1,7,7,12),1)); ln=pick(364,364,365,366,1,14,100); T=pick(0,1,2,3,5,12); n=pick(0,1,2,3,4,9)
    days=[]
    for _ in range(T):
        j=R.randint(0,5); s=A+ln*j; days.append(pick(s,s+1,s+ln,s+R.randint(0,ln),max(A,dayof(yearof(A)+R.randint(0,2),1,1))))
    ys=[]
    for d in days:
        j=0
        while d>A+ln*(j+1): j+=1
        ys.append(yearof(A+ln*j))
    ys=sorted(set(ys)|{y for y in (yearof(A),yearof(A)+3,1970,2199) if R.random()<.4}) or [2000]
    R.shuffle(ys); 
    cl=lambda:pick(M,0,6,8,9,10,11,12,13,255)
    q=[A,ln,pick(1,3,10**9),pick(1,2,10**5,10**12),pick(-10**13,0,-10),pick(10**13,20,10),pick(0,0,500000,250001,10**6),pick(1,10,10**9),pick(1,2,7,10**12),[pick('all',[8,9,10,11],[6,13],[12],[8,8,0,255],[7]) for _ in range(pick(1,1,3))],[pick(1,1,3,7,10**12) for _ in range(n)],[[cl() for _ in range(n)] for _ in ys],[[pick(M,5,4,10,20,21,-10,-11,10**13,R.randint(-10**9,10**9)) for _ in range(n)] for _ in range(T)],ys,days]
    for _ in range(2):
        if R.random()<bad:
            z=R.randrange(16)
            if z==0: q[0]=pick(-1,84006)
            if z==1: q[1]=pick(0,367)
            if z==2: q[2]=pick(0,10**9+1)
            if z==3: q[3]=pick(0,10**12+1)
            if z==4: q[4],q[5]=pick((1,0),(-10**13-1,0),(0,10**13+1))
            if z==5: q[6]=pick(-1,10**6+1)
            if z==6: q[7]=pick(0,10**9+1)
            if z==7: q[8]=pick(0,10**12+1)
            if z==8: q[9][-1]=pick([256],[-1],[])
            if z==9 and n: q[10][-1]=pick(0,10**12+1)
            if z==10 and n: q[11][-1][-1]=pick(256,-1)
            if z==11 and n and T: q[12][-1][-1]=pick(10**13+1,-10**13-1)
            if z==12: q[13][-1]=pick(1969,2200,q[13][0],q[13][-1]+1)
            if z==13 and T: q[14][-1]=pick(A-1,-1,84006,84005)
            if z==14 and len(q[13])>1: q[13].pop();q[11].pop()
    return q
def same(got,exp,close):
    if len(got)!=len(exp): return False
    i=0
    while i<len(exp):
        if i in close and got[i]=='M' and got[i+1]=='5': i+=2; continue
        if got[i]!=wr(exp[i]): return False
        i+=1
    return True
def main():
    b,seed,count,tmp=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; R.seed(seed)
    from collections import Counter
    for name,g,s,f in(('values',gv,values,fv),('cells',gc,cells,fc)):
        qs=[g(.35 if i%3==0 else 0) for i in range(count)]
        open(tmp+'/in','w').write(''.join(f(q)+'\n' for q in qs))
        subprocess.run([f'{b}/image_chains_{name}',tmp+'/in',tmp+'/out'],check=True,timeout=300,stdout=subprocess.DEVNULL)
        o=open(tmp+'/out').read().splitlines(); assert len(o)==count
        st=Counter(); wrong=[]; five=0
        for q,l in zip(qs,o):
            e,c=s(q); st[e[0]]+=1; l=l.split(); five+=bool(c)
            if not same(l,e,c): wrong.append((f(q),l[:12],e[:12]))
        print(name,count,'wrong',len(wrong),dict(st),'near a half',five)
        for x in wrong[:3]: print(str(x)[:900])
    st=Counter();wrong=[]
    for i in range(count//4):
        q=gd(.5 if i%3==0 else 0); open(tmp+'/in','wb').write(fd(q))
        subprocess.run([f'{b}/image_chains_dates',tmp+'/in',tmp+'/out'],check=True,timeout=60,stdout=subprocess.DEVNULL)
        l=['M' if x=='-' else x for x in open(tmp+'/out').read().split()]; e,_=dates(q); st[e[0]]+=1
        if not same(l,e,()): wrong.append((q,l[:20],e[:20]))
    print('dates',count//4,'wrong',len(wrong),dict(st))
    for x in wrong[:3]: print(str(x)[:900])
if __name__=='__main__': main()
