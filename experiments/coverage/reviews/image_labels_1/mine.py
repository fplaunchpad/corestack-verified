"""The reviewer's own reading of rule_4.md: refusals and answers of the questions 1 to 9, and a grid of them."""
import itertools, subprocess, sys, random, datetime as dt
from fractions import Fraction as F
M=None; B=10**12; G=10**9
def bad(v,a,b): return v is not M and (v<a or v>b)
def cnt(votes,needs,gap):
    y=sum(v==1 for v in votes if v is not M); n=sum(v==0 for v in votes if v is not M); m=len(votes)-y-n
    c=y+n if gap==1 else len(votes)
    if c==0: return [M,1 if not votes else 2,y,n,m,M]
    k=needs[c-1]
    if gap==3 and m: return [M,3,y,n,m,k]
    if gap==2 and y<k<=y+m: return [M,4,y,n,m,k]
    return [int(y>=k),0,y,n,m,k]
def steps(lab,figs,ss):
    last=0;o=[]
    for i,(am,f,t,l,to,g) in enumerate(ss):
        v=figs[f-1]
        if lab is M: o+=[5,M];continue
        if lab not in am: o+=[0,M];continue
        if v is M:
            if g: lab=M;last=i+1;o+=[4,M]
            else: o+=[3,M]
            continue
        hit=[v<l,v<=l,v>l,v>=l,v==l][t]
        o+=[2 if hit else 1,v-l]
        if hit: lab=to;last=i+1
    return [lab,last]+o
def stepbad(s,n): am,f,t,l,to,g=s; return not 1<=len(am)<=256 or any(bad(a,0,255) for a in am) or bad(to,0,255) or not 1<=f<=n or bad(l,-B,B)
def flat(l): return [x for a in l for x in a]
def enc(ss): return flat([len(s[0]),*s[0],*s[1:]] for s in ss)
def q3(start,figs,ss):
    w=[3,start,len(figs),len(ss),*figs,*enc(ss)]
    if len(figs)>100 or len(ss)>100: r=13
    elif bad(start,0,255): r=27
    elif any(bad(f,-B,B) for f in figs): r=28
    elif any(stepbad(s,len(figs)) for s in ss): r=29
    else: return w,[0]+steps(start,figs,ss)
    return w,[r]
def q2(gap,votes,needs):
    w=[2,gap,len(votes),len(needs),*votes,*needs]
    if len(votes)>100 or len(votes)!=len(needs): return w,[13]
    if any(bad(k,1,100) for k in needs): return w,[25]
    if any(bad(v,0,1) for v in votes): return w,[26]
    return w,[0]+cnt(votes,needs,gap)
def q1(v,rs):
    w=[1,v,len(rs),*flat(rs)]
    if not 1<=len(rs)<=20: return w,[13]
    if any(bad(a,-B,B) or bad(b,-B,B) or a>b for a,b in rs): return w,[24]
    if bad(v,-B,B): return w,[15]
    return w,[0,M if v is M else int(any(a<=v<=b for a,b in rs))]
def near(series,cs,ds):
    best=M
    for i,(c,l) in enumerate(cs):
        if any(l[d] is M for d in ds): continue
        D=sum((series[d]-l[d])**2 for d in ds)
        if best is M or D<best[2]: best=(c,i+1,D)
    return best
def q4(series,leave,least,cs):
    n=len(series); w=[4,n,len(cs),len(leave),least,*series,*leave,*flat([c,*l] for c,l in cs)]
    if not 1<=n<=1000 or len(cs)>1000 or len(leave)>256: return w,[13]
    if any(bad(c,0,255) for c in [*leave,*(c for c,_ in cs)]): return w,[18]
    if any(bad(v,-10**6,10**6) for v in [*series,*flat(l for _,l in cs)]): return w,[15]
    if not 1<=least<=n: return w,[20]
    ds=[i for i in range(n) if series[i] is not M]; k=len(ds)
    if k<least: return w,[0,M,1,M,M,M,M,k]
    hole=[M]*n
    b=near(series,[(c,hole if c in leave else l) for c,l in cs],ds) if k else M
    if b is M: return w,[0,M,2,M,M,M,M,k]
    x=near(series,[(c,hole if c in leave or c==b[0] else l) for c,l in cs],ds)
    return w,[0,b[0],0,b[1],b[2],*((x[0],x[2]) if x else (M,M)),k]
def wat(gap,dry,idx,v):
    s=[cnt(v[0:4],[3]*4,gap)[0],cnt(v[4:8],[2]*4,gap)[0],cnt(v[8:],[2]*4,gap)[0]]
    return s+steps(0,s+[idx],[((0,),1,4,1,2,dry),((0,2),2,4,1,3,0),((0,2,3),3,4,1,4,0),((2,3,4),4,0,150000,0,0)])
def q5(gap,dry,idx,v):
    w=[5,gap,dry,idx,*v]
    if any(bad(x,0,1) for x in v): return w,[26]
    if bad(idx,-B,B): return w,[28]
    return w,[0]+wat(gap,dry,idx,v)
def isin(v,*c): return M if v is M else int(v in c)
def tre(y,a,b,s,la,fw,fs,n,bands,gap,wd):
    g=([isin(a,*range(51,93))] if y<=la else [])+([isin(b,*range(51,93))] if y<la else [])
    p=[cnt(g,[1,1],bands)[0] if g else 2, 2 if y<fw else isin(wd,1), 2 if y<fs else isin(s,6,13)]
    return p+cnt([x for x in p if x!=2],n,gap)
def trbad(y,a,b,s,la,fw,fs,n,wd=M):
    if bad(y,2000,2199) or any(bad(x,2000,2200) for x in (la,fw,fs)): return 30
    if any(bad(x,0,255) for x in (a,b,s,wd)): return 18
    if any(bad(x,1,3) for x in n): return 25
def q6(y,a,b,s,la,fw,fs,n,bands,gap,wd):
    w=[6,y,a,b,s,la,fw,fs,*n,bands,gap,wd]; r=trbad(y,a,b,s,la,fw,fs,n,wd)
    return w,[r] if r else [0]+tre(y,a,b,s,la,fw,fs,n,bands,gap,wd)
E0=dt.datetime(1970,1,1)
def ms(d): return (d-E0)//dt.timedelta(milliseconds=1)
def day(y,m,d=1): return ms(dt.datetime(y+(m-1)//12,(m-1)%12+1,d))
D=86400000
def cut(l,z,a,b): return [x for x in l if a<=x[0]+z*60000<b]
def mode(c):
    c=[x for x in c if x is not M]
    return M if not c else sorted(set(c),key=lambda k:(-c.count(k),k))[0]
def top(l,p,q):
    b=M
    for x in l:
        u,v=x[p],x[q]
        if u is M or v is M or u<0 or v<0: continue
        r=F(0) if u+v==0 else F(10**6*(u-v),u+v)
        r=(r+F(1,2)).__floor__()
        b=r if b is M or r>b else b
    return b
def imbad(y,z,ra,sc,cl):
    if bad(y,1970,2199): return 30
    if bad(z,-720,840): return 12
    if len(ra)>10**5 or len(cl)>10**5 or len(sc)>10**4: return 13
    if any(bad(x[0],0,10**13) for x in ra+sc+cl): return 14
    if any(bad(x[1],-B,B) for x in ra) or any(bad(v,-G,G) for x in sc for v in x[1:]): return 15
    if any(bad(x[1],0,255) for x in cl): return 18
def q7(y,z,start,given,ss,sc,cl):
    w=[7,y,z,len(given),len(ss),len(sc),len(cl),start,*given,*enc(ss),*flat(sc),*flat(cl)]; n=len(given)+3
    if n>100 or len(ss)>100: r=13
    elif bad(start,0,255): r=27
    elif any(bad(f,-B,B) for f in given): r=28
    elif any(stepbad(s,n) for s in ss): r=29
    else: r=imbad(y,z,[],sc,cl)
    if r: return w,[r]
    a,b=day(y,7),day(y+1,7)-D; s=cut(sc,z,a,b); f=[mode([x[1] for x in cut(cl,z,a,b)]),top(s,1,3),top(s,3,2)]
    return w,[0]+f+steps(start,f+given,ss)
def q8(gap,dry,y,z,ra,sc,cl):
    w=[8,gap,dry,y,z,len(ra),len(sc),len(cl),*flat(ra),*flat(sc),*flat(cl)]; r=imbad(y,z,ra,sc,cl)
    if r: return w,[r]
    v=[]
    for m in range(7,19):
        a,b=day(y,m),day(y,m+1)-D
        if m<11: v.append(mode([M if x[1] is M else int(x[1]<-16*10**6) for x in cut(ra,z,a,b)]))
        else:
            l=cut(cl,z,a,b); c=mode([x[1] for x in l]); v.append(0 if not l else M if c is M else int(c==0))
    i=top(cut(sc,z,day(y,7),day(y+1,7)-D),1,3)
    return w,[0]+v+[i]+wat(gap,dry,i,v)
def q9(y,a,b,s,la,fw,fs,n,bands,gap,z,cl):
    w=[9,y,a,b,s,la,fw,fs,*n,bands,gap,z,len(cl),*flat(cl)]; r=trbad(y,a,b,s,la,fw,fs,n) or imbad(y,z,[],[],cl)
    if r: return w,[r]
    c=mode([x[1] for x in cut(cl,z,day(y,7),day(y+1,7))])
    return w,[0,c]+tre(y,a,b,s,la,fw,fs,n,bands,gap,c)
P=itertools.product
def grid():
    for v,rs in P((M,0,B,-B,B+1,-B-1),([],[(0,0)],[(-B,B)],[(1,0)],[(-B-1,0)],[(0,B+1)],[(0,0)]*20,[(0,0)]*21,[(1,0)]*21,[(0,0),(1,0)])): yield q1(v,rs)
    for g,vs in P(range(4),flat([list(P((0,1,M,2,-1),repeat=k)) for k in range(4)])):
        for ns in {tuple(x) for x in [[1]*len(vs),[len(vs)+1]*len(vs),[100]*len(vs),[101]*len(vs),[0]*len(vs),[1]*(len(vs)+1),[0]*(len(vs)+1),list(range(1,len(vs)+1))]}: yield q2(g,list(vs),list(ns))
    for g,v,k in P(range(4),(0,1,M,2),(99,100,101)):
        for n in (0,1,100,101): yield q2(g,[v]*k,[n]*k)
    S=[((),1,0,0,0,0),((0,)*256,1,1,0,1,1),((0,)*257,1,1,0,1,1)]+[((a,),f,t,l,to,g) for a,f,t,l,to,g in P((0,5,-1,255,256),(0,1,2,3),(0,4),(0,B,-B,B+1,-B-1),(0,255,256,-1),(0,1))]
    for st,s,fg in P((M,0,5,255,256,-1),S,([],[0],[M,B],[B+1],[0,-B-1])): yield q3(st,fg,[s])
    ok=((0,),1,2,0,5,0); no=((0,),1,2,0,256,0)
    for st,n,m,s,v in P((M,0,256),(0,1,100,101),(0,1,100,101),(ok,no),(0,M,B+1)): yield q3(st,[v]*n,[s]*m)
    X=10**6
    for se,le,l,cs in P([[0],[M],[X],[X+1],[-X-1],[0,M],[M,M],[1,2],[]],[[],[5],[255],[256],[-1],[5]*256,[5]*257,[256]*257],(-1,0,1,2,3),range(9)):
        n=len(se); C=[[],[(5,[0]*n)],[(5,[M]*n)],[(256,[0]*n)],[(5,[X+1]*n)],[(-1,[-X-1]*n)],[(5,[1]*n),(6,[-1]*n),(5,[0]*n)],[(7,[2]*n)]*1000,[(7,[2]*n)]*1001][cs]; yield q4(se,le,l,C)
    for g,d,i,v in P(range(4),(0,1),(M,149999,150000,B,-B,B+1,-B-1),P((0,1,M),repeat=3)):
        for t in ([*v,1]*3,[*v,M]*3,[1,1,1,0,*v,1,0,0,*v[:2]],[*v,0,*v,0,2,*v],[*v,0,*v,0,-1,*v]): yield q5(g,d,i,t)
    for y,yy,c,n,b,g in P((1999,2000,2014,2015,2017,2022,2023,2199,2200),((2022,2015,2017),(2000,2000,2000),(2200,2200,2200),(1999,2015,2017),(2022,2201,2017),(2022,2015,1999)),((60,M,M,M),(M,60,6,1),(51,92,13,0),(50,93,7,M),(256,0,0,0),(0,256,0,0),(0,0,-1,0),(0,0,0,256),(M,M,M,M),(M,10,M,M)),((1,2,2),(0,2,2),(1,1,4),(3,3,3)),range(4),range(4)):
        yield q6(y,c[0],c[1],c[2],*yy,list(n),b,g,c[3])
        yy_=min(max(y,1970),2199); w=c[3]
        for z,cl in ((0,[(day(yy_,8),w)] if w is not M else []),(0,[(0,w)]),(841,[(0,w)])) if (b+g)%2 else ((-720,[(day(yy_,7)+720*60000,w),(day(yy_,7)+720*60000-1,3)]),(-721,[(-1,w)]),(840,[(-1,w)])): yield q9(y,c[0],c[1],c[2],*yy,list(n),b,g,z,cl)
    U=((0,),1,4,6,1,1),((1,),2,2,250000,0,0),((1,),3,2,500000,0,0)
    t=day(2022,8); out=(0,day(2022,7)-1,day(2023,6,30),10**13)
    scs=[[]]+[[(a,*b)] for a in (t,-1,10**13+1,*out) for b in ((1,1,3),(M,M,M),(G,-G,G),(G+1,0,0),(0,-G-1,0),(0,0,G+1))]
    cls=[[]]+[[(a,b)] for a in (t,-1,10**13+1,*out) for b in (M,6,0,255,256,-1)]
    for y,z,st in P((1969,1970,2022,2199,2200),(-721,-720,0,840,841),(M,0,255,256)):
        for sc,cl in P(scs[::5],cls[::4]): yield q7(y,z,st,[],U,sc,cl)
    for sc,cl in P(scs,cls):
        for z in (0,840,841): yield q7(2022,z,0,[],U,sc,cl)
        for g,d in ((1,1),(2,0)): yield q8(g,d,2022,0,[(x[0],x[1]) for x in sc],[],cl); yield q8(g,d,2022,0,[],sc,cl)
    for g,d,y,z,r in P(range(4),(0,1),(1969,1970,2022,2199,2200),(-721,-720,840,841),[[]]+[[(a,b)] for a in (t,*out,-1,10**13+1) for b in (M,B,-B,B+1,-B-1,-16*10**6,-16*10**6-1)]): yield q8(g,d,y,z,r,[],[])
    for k,ss,st in P((0,97,98),(0,100,101),(M,0,256)):
        for gv in (0,B+1): yield q7(1969,900,st,[gv]*k,[U[0]]*ss,[],[])
    for k in (3,4,0): yield q7(2022,0,0,[],[((0,),k,4,6,1,1)],[],[]); yield q7(2022,0,0,[7],[((0,),k,4,6,1,1)],[],[])
    for n,a in P((10000,10001),(t,0,-1)): yield q7(2022,0,0,[],U,[(a,1,1,M)]*n,[]); yield q8(1,1,2022,0,[],[(a,1,1,M)]*n,[])
    for n,a in P((100000,100001),(t,-1)): yield q7(2022,0,0,[],U,[],[(a,M)]*n); yield q8(1,1,2022,0,[(a,M)]*n,[],[]); yield q8(1,1,2022,0,[],[],[(a,M)]*n); yield q9(2022,M,M,M,2022,2015,2017,[1,2,2],3,0,0,[(a,300)]*n)
def rnd(n,seed):
    r=random.Random(seed)
    for _ in range(n):
        y=r.choice((1970,1971,1999,2000,2015,2023,2099,2100,2198,2199)); z=r.choice((0,330,-720,840,r.randint(-720,840)))
        # near the first and last moment of each month, by the clock of the zone
        def t():
            m=r.randint(7,19); d=r.choice((-2*D,-D,0)); return min(10**13,max(0,day(y,m)+d+r.choice((-1,0,1,D//2))-z*60000))
        den=r.choice((3,128,640,2560,10240,12800))
        def b(): a=r.randint(0,den); return [r.choice((a,a,M,-1)),r.choice((den-a,den-a,M,0)),r.choice((den-a,den-a,a,M))]
        sc=[(t(),*b()) for _ in range(r.randint(0,3))]; cl=[(t(),r.choice((M,0,0,1,6,7,5))) for _ in range(r.randint(0,25))]; ra=[(t(),r.choice((M,-16*10**6,-16*10**6-1,0,-B))) for _ in range(r.randint(0,12))]
        k=r.randrange(3)
        if k==0: yield q7(y,z,r.choice((0,8,M)),[],r.choice(([((0,),1,4,6,1,1),((1,),2,2,250000,0,0),((1,),3,2,500000,0,0)],[((0,),1,4,7,7,1)],[((8,),1,4,5,12,0)])),sc,cl)
        elif k==1: yield q8(r.randrange(4),r.randrange(2),y,z,ra,sc,cl)
        else: yield q9(max(2000,y),*(r.choice((M,60,10,51,92)) for _ in '12'),r.choice((M,6,13,8)),r.choice((2022,2015,2100)),2015,2017,[r.randint(1,3) for _ in '123'],r.randrange(4),r.randrange(4),z,cl if y>=2000 else [])
def ask(prog,qs,d):
    from collections import Counter
    c=Counter(); wrong=[]; it=iter(qs)
    while True:
        part=list(itertools.islice(it,100000))
        if not part: break
        open(d+'/i','w').write(''.join(' '.join('M' if v is M else str(v) for v in w)+'\n' for w,_ in part)); subprocess.run([prog,d+'/i',d+'/o'],check=True,capture_output=True)
        got=open(d+'/o').read().split('\n')[:-1]; assert len(got)==len(part)
        for (w,a),g in zip(part,got):
            c[w[0],a[0]]+=1; a=' '.join('M' if v is M else str(v) for v in a)
            if a!=g: wrong.append((w[:40],a,g))
    return c,wrong
if __name__=='__main__':
    c,w=ask(sys.argv[1],itertools.chain(grid(),rnd(int(sys.argv[2]),int(sys.argv[3]))),sys.argv[4]); print(sum(c.values()),'asked',len(w),'differ'); print(sorted(c.items()))
    for x in w[:6]: print(x)
