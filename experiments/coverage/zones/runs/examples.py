from rule import *; from datetime import date
f=lambda x:format(float(x),'.9f')
print('scale',[(l,scale(l)) for l in (0,13.5,-13.5,28.6,45,60)])
big=6*10**5
g=dict(x0='78',y0='13.5',dx='0.0001',dy='0.0001'); 
def show(n,b): print(n,[(x['n'],x['area'],f(x['centre'][0]),f(x['centre'][1]),x['pixels']) for x in b])
m1=[[2,0,0,8],[0,3,0,0],[0,0,0,4]]; m1=[[x or 6 for x in r] for r in m1]; I=[[1]*4]*3; ar=[1200000,1200001,1200002]
show('A',bodies([m1],I,ar,**g)); show('A4',bodies([m1],I,ar,join=4,**g)); show('A least 2',bodies([m1],I,ar,least=2,**g))
y1=[[2,6,6,6]];y2=[[6,6,6,6]];y3=[[6,6,6,4]]; show('last',bodies([y1,y2,y3],[[1]*4],ar,**g)); show('but',bodies([y1,y2,y3],[[1]*4],ar,years='but_last',**g))
show('gap',bodies([[[2,2]],[[0,6]]],[[1,1]],ar,**g)); show('gap strict',bodies([[[2,2]],[[0,6]]],[[1,1]],ar,gap='strict',**g))
show('cut',bodies([[[2,2,2]]],[[1,0,1]],ar,**g)); show('dry',bodies([[[1,5,6,13]]],[[1]*4],ar,**g))
sq=[(78,13),('78.002',13),('78.002','13.001'),(78,'13.001')]; hole=[('78.0002','13.0002'),('78.0006','13.0002'),('78.0006','13.0006'),('78.0002','13.0006')]
far=[('78.004',13),('78.005',13),('78.005','13.001'),('78.004','13.001')]
def sh(n,p):
    c=shape_centre(p); print(n,c and (f(nano(c[0])),f(nano(c[1])),shape_area(p)))
sh('square',[[sq]]); sh('reverse',[[sq[::-1]]]); sh('hole',[[sq,hole]]); sh('parts',[[sq],[far]]); sh('line',[[[(78,13),('78.001',13),('78.002',13)]]]); sh('bow',[[[(78,13),('78.001','13.001'),('78.001',13),(78,'13.001')]]]); sh('uneven bow',[[[(78,13),('78.002','13.001'),('78.002',13),(78,'13.0005')]]]); sh('triangle',[[[(78,13),('78.001',13),(78,'13.001')]]])
for t in ('0.5222651771','N/A','','0','-1','0.000000004','0.000000005','1e-3','inf'): print('stored',repr(t),stored(t))
for a in (1,970000,2*10**6,10**7,19317544,19340929,2*10**7,10**8,5*10**9,614*10**8,615*10**8,10**11,10**15):
    r=[radius(a,m) for m in ('none','second','whole')]; print('radius',a,a/1e8,r,[zone_area(x) for x in r],zone_area(r[0])*10**6<a)
c=(F('78.001'),F('13.0005')); kx,ky=scale(c[1]); print(kx,ky)
R=ky//1000; 
print('zone',R,in_zone(('78.001','13.0015'),c,R),in_zone(('78.001','13.0015'),c,R+1),in_zone(('78.0015','13.0005'),c,R)); 
print('exact border',ky*F('0.001'),in_zone(('78.001','14.0005'),c,ky),in_zone(('78.001','14.0005'),c,ky-1))
for a,b in ((date(2017,7,1),date(2018,6,30)),(date(2018,6,30),date(2018,7,1)),(date(2017,7,1),date(2017,7,1)),(date(2017,8,1),date(2020,6,29)),(date(2018,7,1),date(2018,6,30))): print('window',a,b,[window(a,b,p) for p in ('accept','whole','refuse')])
print('=== rule 2')
B=[[sq]]; c=shape_centre(B); o=(c[0],c[1]); kx,ky=scale(o[1]); print('centre',f(o[0]),f(o[1]),kx,ky)
def h(y,x0='77.99',x1='78.01'): return [[(x0,y),(x1,y)]]
for n,l in (('corner',[[('78.002','13.001'),('78.003','13.002')]]),('edge',h('13.001')),('near',h('13.001000001')),('inside',[[('78.0005','13.0005'),('78.0006','13.0005')]]),('point',[[('78.0005','13.0005')]])): q=dist2_line(B,l,o); print('touch',n,q==0,root(q))
Hh=[[sq,hole]]; oo=shape_centre(Hh); oo=(nano(oo[0]),nano(oo[1])); q=dist2_line(Hh,[[('78.0003','13.0003'),('78.0005','13.0005')]],oo); print('line in hole',q==0,root(q))
lim=F(500000,ky)+F('13.001'); print('500 m north is',f(lim)); 
L=lambda m,n:dict(line=h(F('13.001')+F(m*1000,ky)),name=n)
def at(mm): return F('13.001')+F(mm,ky)
for m in (500000,500001): print('kind at',m,kind(B,[dict(line=h(at(m)),name='P')],[]))
print(kind(B,[L(400,'P')],[L(50,'C')]),kind(B,[L(400,'far'),L(100,'near')],None),kind(B,[L(400,'far'),L(100,'near')],[],pick='first'),kind(B,[L(100,None),L(200,'P')],[]),kind(B,[L(100,None),L(200,'P')],[],unnamed='skip'),kind(B,[L(100,None)],[L(300,'C')],unnamed='skip'),kind(B,[L(100,'a'),L(100,'b')],[]),kind(B,[],[]),kind(B,None,None),kind(B,None,[L(600,'C')]))
Y=['17-18','18-19','19-20']
for a in (([10000,9000,10000],[5000,8000,8000],[0,100,0]),([10000,9000,10000],[5000,8000,8000],[0,0,0]),([0,0,0],)*3,([-1,3000,3000],[0,0,0],[0,0,0]),([10000,8000,7000],[2000,8000,7000],[1000,900,7000]),): print('wet',a,wettest(*a,Y),wettest(*a,Y,'sum'))
print('far',farthest(B),farthest([[sq],[far]]),farthest([[sq],[far]],'first'))
W=[[0]*5 for _ in range(5)]; import copy
def nw(cells,pt,**k): w=copy.deepcopy(W); [w[r].__setitem__(c,1) for r,c in cells]; r=nearest_water(pt,w,'78','13.5','0.0001','0.0001',**k); return (r[0],r[1] and (f(r[1][0]),f(r[1][1])))+r[2:]
mid=('78.00025','13.49975')
print('nw',nw([(2,2)],('78.00021','13.49979')),nw([(0,2),(2,0)],mid),nw([(1,2),(2,1),(2,3),(3,2)],mid),nw([(1,1),(2,4)],mid),nw([],mid),nw([(0,0)],mid,limit=30),nw([(0,0)],('78.0011','13.4989')),nw([(2,2)],('78.0003','13.4998')),nw([(2,3)],('78.0003','13.4998')))
print('scale',scale('13.49975'),scale('13.0005'))
wsh=[[sq]]; kx,ky=scale('13.0005')
for n,p in (('in',('78.001','13.0005')),('on',('78.002','13.0005'))): print('ws',n,root(dist2_point(p,wsh)))
for mm in (1500000,1500001): p=(F('78.002')+F(mm,kx),F('13.0005')); print('ws at',mm,dist2_point(p,wsh)<=1500000**2)
print('ws hole',root(dist2_point(('78.0004','13.0004'),Hh)))
