#!/opt/homebrew/bin/python3 -I
"""Reviewer's own program from the words of the rules. MUT=name=value,... changes constants."""
import os, sys, math, datetime
from fractions import Fraction as F
C=dict(day_lo=0,day_hi=84005,time_lo=0,time_hi=10**13,zone_lo=-720,zone_hi=840,fac_lo=1,fac_hi=100000,y_lo=1970,y_hi=2199,m_lo=1,m_hi=12,
 sl_lo=1,s_hi=366,l_hi=366,nw_lo=1,nw_hi=1000,sn_hi=1000,img_hi=100000,cimg_hi=100000,fig_hi=10000,val_lo=-10**9,val_hi=10**9,lim_lo=-2*10**9,lim_hi=2*10**9,p_lo=0,p_hi=100,
 cls_lo=0,cls_hi=255,mimg_hi=1000,mv_lo=-10**6,mv_hi=10**6,span_lo=1,span_hi=8,least_lo=1,least_hi=366,
 d_lo=-10**9,d_hi=10**9,sp_lo=-5*10**8,sp_hi=5*10**8,v_lo=-10**9,v_hi=10**9,gn_lo=1,gn_hi=1000,gv_lo=-10**9,gv_hi=10**9,mk_lo=0,mk_hi=10,ls_lo=0,ls_hi=10,rb_lo=0,rb_hi=400,ra_lo=0,ra_hi=400,rl_lo=0,rl_hi=400,
 gd_lo=0,gd_hi=84005,md_lo=0,md_hi=84005,why_hi=3,whyg_lo=1,eight=8,mil=10**6,dayms=86400000,minms=60000,whole_hi=84005,mon_hi=84005,yr_hi=84005)
M=set()
for kv in filter(None,os.environ.get('MUT','').split(',')):
    if '=' in kv: k,v=kv.split('='); assert k in C; C[k]=int(v)
    else: M.add(kv)
globals().update(C)
class R(Exception): pass
def need(c,code=2):
    if not c: raise R(code)
def near(x): return math.floor(x+F(1,2))
E0=datetime.date(1970,1,1)
def ms(y,m):  # first of month
    y,m=y+(m-1)//12,(m-1)%12+1
    if y>9000: return 10**9
    return (datetime.date(y,m,1)-E0).days
def tok(w):
    if w=='M': return None
    d=w[1:] if w[:1]=='-' else w
    return int(w) if d and all(c in '0123456789' for c in d) else 'odd'
def num(*l): need(all(isinstance(x,int) for x in l))
def r_(lo,v,hi): return lo<=v<=hi
def win(a,b): need(r_(day_lo,a,day_hi) and r_(day_lo,b,day_hi) and a<=b,11)
def inside(t,a,b,z): return a*dayms-z*minms<=t<b*dayms-z*minms
def fac(a,b): need(r_(fac_lo,a,fac_hi) and r_(fac_lo,b,fac_hi),17)
def q1(w):
    need(len(w)==7); num(*w); way,p,q,r,s,how,z=w
    if way==0:
        need(r==s==how==0); win(p,q); need(r_(zone_lo,z,zone_hi),12); L=[(p,q)]
    elif way==1:
        need(s==how==0); need(r_(y_lo,p,y_hi) and r_(m_lo,q,m_hi),11); need(r<1 or ms(p,q+r)<=mon_hi if r<10**5 else False,11)
        need(r_(zone_lo,z,zone_hi),12); need(r_(nw_lo,r,nw_hi),13); L=[(ms(p,q+k),ms(p,q+k+1)) for k in range(r)]
    elif way==2:
        need(q==r==s==how==0); need(r_(y_lo,p,y_hi) and ms(p+1,7)<=yr_hi,11); need(r_(zone_lo,z,zone_hi),12); L=[(ms(p,7),ms(p+1,7))]
    elif way==3:
        need(how in(0,1,2)); win(p,q); need(r_(sl_lo,r,s_hi) and r_(sl_lo,s,l_hi),11); n=(q-p)//r+1
        if how==1: need(p+(n-1)*r+s<=whole_hi,11)
        need(r_(zone_lo,z,zone_hi),12); need(n<=sn_hi,13)
        L=[(p+k*r,min(p+k*r+s,q) if how==0 else p+k*r+s) for k in range(n)]
        if how==2: L=[x for x in L if x[1]<=q]
    else: need(0)
    return [0,len(L)]+[v for x in L for v in x]
def pairs(w,k):
    need(len(w)%k==0); l=[w[i:i+k] for i in range(0,len(w),k)]
    for x in l: need('odd' not in x and x[0] is not None and (k<3 or x[2] is not None))
    return l
def q2(w):
    need(len(w)>=4); num(*w[:4]); a,b,z,n=w[:4]; l=pairs(w[4:],2); need(len(l)==n); win(a,b); need(r_(zone_lo,z,zone_hi),12); need(n<=img_hi,13); need(all(r_(time_lo,t,time_hi) for t,_ in l),14)
    f=[x for x in l if inside(x[0],a,b,z)]; return [0,len(f)]+[v for x in f for v in x]
def q3(w):
    need(len(w)>=11); what,p,how,lim,why,ni,nv,nk,a,b,n=w[:11]; num(what,p,how,why,ni,nv,nk,a,b,n); need(lim!='odd'); need(what in range(5) and {ni,nv,nk}<={0,1}); v=w[11:]; need('odd' not in v and len(v)==n)
    need((how==0 and lim==0 and why==0) or (how==1 and lim is not None and why==0) or (how==2 and (r_(whyg_lo,why,why_hi) if lim is None else r_(0,why,why_hi))))
    need(n<=fig_hi,13); kn=[x for x in v if x is not None]; need(all(r_(val_lo,x,val_hi) for x in kn) and (lim is None or r_(lim_lo,lim,lim_hi)),15); need(what!=4 or r_(p_lo,p,p_hi),16); fac(a,b)
    if lim is None: return [0,None,why,None,None,None]
    k=sorted(x for x in kn if how==0 or 2*x>lim); reason=1 if not v else 2 if not kn else 3 if not k else 0
    if reason: r=0 if (ni,nv,nk)[reason-1] else None
    else:
        m=len(k)
        if what==0:f=F(sum(k))
        elif what==1:f=F(m)
        elif what==2:f=F(sum(k),m)
        elif what==3:f=F(k[-1])
        else:
            q,e=divmod(m*p,100)
            f=F(k[q]) if e else F(k[0]) if p==0 else F(k[-1]) if p==100 else F(k[q-1]+k[q],2)
        r=near(f*a/b)
    return [0,r,reason,len(v),len(kn),len(k)]
def q4(w):
    need(len(w)>=5); num(*w[:5]); a,b,z,tie,n=w[:5]; need(tie in(0,1,2)); l=pairs(w[5:],2); need(len(l)==n); win(a,b); need(r_(zone_lo,z,zone_hi),12); need(n<=cimg_hi,13)
    need(all(r_(time_lo,t,time_hi) for t,_ in l),14); need(all(c is None or r_(cls_lo,c,cls_hi) for _,c in l),18)
    f=[x for x in l if inside(x[0],a,b,z)]; k=[x for x in f if x[1] is not None]
    if not k: return [0,None,2 if f else 1,0,0,0]
    cnt={}
    for _,c in k: cnt[c]=cnt.get(c,0)+1
    m=max(cnt.values()); L=[c for c in cnt if cnt[c]==m]
    if len(L)==1 or tie==0: c=min(L)
    elif tie==1: t=max(t for t,c in k if c in L); c=min(c for u,c in k if u==t and c in L)
    else: c=None
    return [0,c,3 if c is None else 0,m,len(k),len(L)]
def q5(w):
    need(len(w)>=9); num(*w[:9]); way,p,q,by,what,least,a,b,n=w[:9]; need({way,by,what}<={0,1}); l=pairs(w[9:],3); need(len(l)==n)
    if way==0: win(p,q); A,B=p,q
    else: need(r_(y_lo,p,y_hi) and r_(m_lo,q,m_hi),11); A,B=ms(p,q),ms(p,q+1); need(B<=mon_hi,11)
    need(n<=mimg_hi,13); need(all(r_(md_lo,d,md_hi) and r_(span_lo,s,span_hi) for d,_,s in l) and all(x[0]+x[2]<=y[0] for x,y in zip(l,l[1:])),19)
    need(all(v is None or r_(mv_lo,v,mv_hi) for _,v,_ in l),15); need(r_(least_lo,least,least_hi),20); fac(a,b)
    g=[]
    for d,v,s in l:
        c=(s if A<=d<B else 0) if by==0 else sum(A<=e<B for e in range(d,d+s))
        if c: g.append((v,c,s))
    if not g: return [0,None,1,0,0]
    g=[x for x in g if x[0] is not None]
    if not g: return [0,None,2,0,0]
    n=len(g); D=sum(c for _,c,_ in g)
    if by and D<least: return [0,None,3,n,D]
    f=sum(F(v*c,s) for v,c,s in g)
    if what: f=f/D if by else f/(eight*n)
    return [0,near(f*a/b),0,n,D]
def q6(w):
    need(len(w)==3 and 'odd' not in w); both,p,q=w; need(both in(0,1)); need(all(v is None or r_(d_lo,v,d_hi) for v in(p,q)),15)
    if p is None or q is None or p<0 or q<0: return [0,None]
    if p+q==0: return [0,0 if both else None]
    return [0,near(F(mil*(p-q),p+q))]
def q7(w):
    need(len(w)==2 and 'odd' not in w); need(all(v is None or r_(sp_lo,v,sp_hi) for v in w),15)
    if None in w: return [0,None]
    s=w[0]**2+w[1]**2; r=math.isqrt(s); return [0,r+(r*r<s)]
def q8(w):
    need(len(w)==3 and 'odd' not in w); lo,hi,v=w; num(lo,hi); need(r_(v_lo,lo,v_hi) and r_(v_lo,hi,v_hi) and lo<=hi and (v is None or r_(v_lo,v,v_hi)),15)
    return [0,v if v is not None and lo<=v<=hi else None]
def q9(w):
    need(len(w)>=8); num(*w[:8]); me,x,y,mk,least,a,b,n=w[:8]; l=pairs(w[8:],3); need(len(l)==n and me in(0,1) and mk in(0,1) and (me==0 or y in(0,1)) and (mk or (least==0 and all(m==0 for *_,m in l))))
    need(r_(gn_lo,n,gn_hi),13); need(all(r_(gd_lo,d,gd_hi) for d,*_ in l) and all(p[0]<q[0] for p,q in zip(l,l[1:])),21); need(all(v is None or r_(gv_lo,v,gv_hi) for _,v,_ in l),15)
    need(not mk or (all(r_(mk_lo,m,mk_hi) for *_,m in l) and r_(ls_lo,least,ls_hi)),22); need(r_(rl_lo,x,rl_hi) if me else r_(rb_lo,x,rb_hi) and r_(ra_lo,y,ra_hi),23); fac(a,b)
    K=[(d,v) for d,v,m in l if v is not None and not(mk and m<least)]; kd=dict(K); o=[0]
    for t,_,_ in l:
        if t in kd: r=(F(kd[t]),0,0)
        elif me==0:
            u=[v for d,v in K if t-x<=d<t+y]; r=(F(sum(u),len(u)),1,len(u)) if u else (None,4,0)
        else:
            i=[k for k in K if t-x<=k[0]<t]; j=[k for k in K if t<k[0]<=t+x]
            if i and j: (t1,v1),(t2,v2)=i[-1],j[0]; r=(v1+F((v2-v1)*(t-t1),t2-t1),1,t2-t1)
            elif i: r=(F(i[-1][1]),2,t-i[-1][0])
            elif j: r=(F(j[0][1]),3,j[0][0]-t)
            else: r=(None,4,0)
            if (i or j) and not(i and j) and y: r=(None,5,0)
        o+=[None if r[0] is None else near(r[0]*a/b),r[1],r[2]]
    return o
Q={1:q1,2:q2,3:q3,4:q4,5:q5,6:q6,7:q7,8:q8,9:q9}
def ans(line):
    w=[tok(x) for x in line.replace('\t',' ').replace('\r',' ').split(' ') if x]
    try:
        need(w and isinstance(w[0],int) and w[0] in Q); r=Q[w[0]](w[1:])
    except R as e: r=[e.args[0]]
    return ' '.join('M' if v is None else str(v) for v in r)
if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    s=open(sys.argv[1],'rb').read().decode('latin1'); L=s.split('\n')
    if L[-1]=='': L.pop()
    open(sys.argv[2],'w').write(''.join(ans(x)+'\n' for x in L)); print('done')
