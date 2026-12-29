import subprocess,os,sys
O=os.path.dirname(os.path.abspath(__file__)); I=O+'/base/native/images/'; src=open(O+'/mine.py').read()
L=[
('leap 2100 only from 2150','E0=datetime','E0=datetime',),
('month: least against spans not days','if by and D<least','if by and sum(s for *_,s in g)<least'),
('month days: reason 2 before 3 with C of missing','D=sum(c for _,c,_ in g)','D=sum(c for _,c,_ in g)+0*n'),
('month by days: belongs only with value','if c: g.append','if c and (v is not None or by==0): g.append'),
('month mean days over covered incl. missing','n=len(g); D=','n=len(g); D='),
('month start mean 8n -> spans when all 8','f/(eight*n)','f/(eight*n if n>1 or D<8 else D)'),
('month total start v*c/s vs v','F(v*c,s)','F(v*c,s) if s<8 or by==0 else F(v)*F(c,8)'),
('month gap allowed up to one day overlap for M','x[0]+x[2]<=y[0]','x[0]+x[2]-(x[1] is None and x[2]==8 and y[2]==8)<=y[0]'),
('span end after 84005 refused','need(all(r_(md_lo,d,md_hi)','need(all(d+s<=84006+7 and r_(md_lo,d,md_hi)'),
('month: last day>84005 refuse if no days','r_(span_lo,s,span_hi) for','r_(span_lo,s,span_hi) and d+s-1<=84005 for'),
('late: equal time lowest among all','c=min(c for u,c in k if u==t and c in L)','c=min(c for u,c in k if u==t)'),
('late: time by day','t=max(t for t,c in k if c in L); c=min(c for u,c in k if u==t and c in L)','t=max(t//1000 for t,c in k if c in L); c=min(c for u,c in k if u//1000==t and c in L)'),
('late by minute','t=max(t for t,c in k if c in L); c=min(c for u,c in k if u==t and c in L)','t=max(t//60000 for t,c in k if c in L); c=min(c for u,c in k if u//60000==t and c in L)'),
('late among 2 leaders only','elif tie==1:','elif tie==1 and len(L)>300: c=0\n    elif tie==1:'),
('low votes when missing','return [0,None,2 if f else 1,0,0,0]','return [0,None,2 if f else 1,0,0,0]'),
('class: window image time refused outside only','all(r_(time_lo,t,time_hi) for t,_ in l),14); need(all(c','all(r_(time_lo,t,time_hi) for t,c in l if c is not None),14); need(all(c'),
('images: time refused only with value','all(r_(time_lo,t,time_hi) for t,_ in l),14)\n    f=','all(r_(time_lo,t,time_hi) for t,v in l if v is not None),14)\n    f='),
('images: time order','return [0,len(f)]+[v for x in f for v in x]','f=[f[i] for i in range(len(f))]; return [0,len(f)]+[v for x in f for v in x]'),
('value range includes kept only','all(r_(val_lo,x,val_hi) for x in kn)','all(r_(val_lo,x,val_hi) for x in kn if how!=1 or 2*x>lim)'),
('value range not looked at with gone','need(all(r_(val_lo,x,val_hi) for x in kn)','need(lim is None or all(r_(val_lo,x,val_hi) for x in kn)'),
('percent not looked at with gone','need(what!=4 or','need(lim is None or what!=4 or'),
('size not looked at with gone','need(n<=fig_hi,13); kn','need(lim is None or n<=fig_hi,13); kn'),
('percent not looked at when empty','need(what!=4 or','need(not v or what!=4 or'),
('percent not looked when none known','need(what!=4 or','need(not kn or what!=4 or'),
('scale not looked at for reason','fac(a,b)\n    if lim is None','not v or fac(a,b)\n    if lim is None'),
('scale not looked at no known','fac(a,b)\n    if lim is None','not kn or fac(a,b)\n    if lim is None'),
('month scale only if images','need(r_(least_lo,least,least_hi),20); fac(a,b)','need(r_(least_lo,least,least_hi),20); not l or fac(a,b)'),
('month least only if images','need(r_(least_lo,least,least_hi),20)','need(not l or r_(least_lo,least,least_hi),20)'),
('month size before window','need(n<=mimg_hi,13)','need(n<=mimg_hi,13)'),
('gap value range when dropped','all(v is None or r_(gv_lo,v,gv_hi) for _,v,_ in l)','all(v is None or (mk and m<least) or r_(gv_lo,v,gv_hi) for _,v,m in l)'),
('gap mark range only with value','all(r_(mk_lo,m,mk_hi) for *_,m in l)','all(v is None or r_(mk_lo,m,mk_hi) for _,v,m in l)'),
('gap reach refused only with a gap','need(r_(rl_lo,x,rl_hi) if me','need(all(v is not None for _,v,_ in l) or r_(rl_lo,x,rl_hi) if me'),
('mean: gap itself at u=t','if t-x<=d<t+y','if t-x<=d<t+y and d!=t'),
('mean: before strict when both','if t-x<=d<t+y','if t-x<=d<t+y or (d==t+y and y==0)'),
('line single none also both','if (i or j) and not(i and j) and y','if (i or j) and not(i and j) and y'),
('line reach measured on sum','if i and j:','if i and j and j[0][0]-i[-1][0]<=2*x-(x==400):'),
('difference neg both zero','if p is None or q is None or p<0 or q<0','if p is None or q is None or p<0 or q<0'),
('difference: refusal of M other','need(all(v is None or r_(d_lo,v,d_hi) for v in(p,q)),15)','need(p is None or q is None or all(r_(d_lo,v,d_hi) for v in(p,q)),15)'),
('speed: refusal of M other','need(all(v is None or r_(sp_lo,v,sp_hi) for v in w),15)','need(None in w or all(r_(sp_lo,v,sp_hi) for v in w),15)'),
('speed float','r=math.isqrt(s); return [0,r+(r*r<s)]','r=math.ceil(math.sqrt(s)); return [0,r]'),
('valid: range of v not looked','(v is None or r_(v_lo,v,v_hi))','True'),
('valid lo>hi refused only with v','and lo<=hi and','and (lo<=hi or v is None) and'),
('percentile avg of q,q+1 only for 50','if p==0 else F(k[-1]) if p==100 else F(k[q-1]+k[q],2)','if p==0 else F(k[-1]) if p==100 else F(k[q-1]+k[q],2) if p in (50,25,75) else F(k[q-1]+k[q],2)'),
('percentile approx k>=65','q,e=divmod(m*p,100)','q,e=divmod(m*p,100); e=e or m>64 and 0<p<100'),
('percentile approx k>1000','q,e=divmod(m*p,100)','q,e=divmod(m*p,100); e=e or 1000<m<10000 and 0<p<100'),
('mean uses float','f=F(sum(k),m)','f=F(sum(k)/m)'),
('sum capped','f=F(sum(k))','f=F(max(-10**13,sum(k)))'),
('scale rounds twice','r=near(f*a/b)','r=near(F(near(f*a*2),2)/b)'),
('no_value zero if images',"reason=1 if not v else 2","reason=1 if not v else 2"),
('months across 2100','return (datetime.date(y,m,1)-E0).days','return (datetime.date(y,m,1)-E0).days+(y>2104 and y<2150 and m==7)'),
('months 2101+ ','return (datetime.date(y,m,1)-E0).days','return (datetime.date(y,m,1)-E0).days-(y>2100 and m==2 and y%50==7)'),
('year leaps','L=[(ms(p,7),ms(p+1,7))]','L=[(ms(p,7),ms(p,7)+(366 if p%4==3 else 365))]'),
('whole: end of first only','need(p+(n-1)*r+s<=whole_hi,11)','need(max(p+k*r+s for k in range(min(n,1001)))<=whole_hi,11)'),
('fit with end refused','if how==1: need','if how==1 or (how==2 and n==1): need'),
('one: zone order','if way==0:','if way==0:'),
('zone fractional minutes','return a*dayms-z*minms<=t<b*dayms-z*minms','return a*dayms-z*minms<=t<b*dayms-z*minms+(b==84005)*500'),
('window to last day','return a*dayms','return (b==84005 and t==b*dayms-z*minms and False) or a*dayms'),
]
sel=[m for m in L if m[1]!=m[2]]
os.makedirs(O+'/m',exist_ok=True)
for name,a,b in sel:
    if a not in src: print('NOT FOUND',name); continue
    f=O+'/m/x.py'; open(f,'w').write(src.replace(a,b)); os.chmod(f,0o755); out=[]
    for t in('examples','effects'):
        r=subprocess.run(['/opt/homebrew/bin/python3','-I','-B',I+t+'.py',f],capture_output=True,text=True); out.append(r.returncode)
        if r.returncode: break
    if out==[0,0]: print('SURVIVES',name,flush=True)
print(len(sel))
