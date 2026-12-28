import sys,json; import pathlib; HERE=pathlib.Path(__file__).resolve().parent; ROOT=HERE.parents[3]; sys.path.insert(0,str(HERE))
from pull import pull
from decimal import *
import numpy as np, math
getcontext().prec=60
D=Decimal
c=pull('computing/zoi_layers/zoi_local.py',['compute_zoi_radius_m'],np=np)['compute_zoi_radius_m']
def f(A,mode):
    A=D(A); s=1/(1+(-50*(A-D('0.2'))).exp()); L=(A+D('0.05')).ln()
    sm=D('126.84')*L+D('383.57'); la=140*L+500
    if mode=='none': return (1-s)*sm+s*la
    if mode=='second': return (1-s)*sm+(s*la).to_integral_value(ROUND_HALF_EVEN)
    if mode=='whole': return ((1-s)*sm+s*la).to_integral_value(ROUND_HALF_UP)
if __name__=='__main__':
    for a in ['0','0.00000001','0.0097','0.02','0.05','0.1','0.15','0.2','0.25','0.3','0.5','1','2','5','10','50','100','500','600','620','650','1000','10000','100000']:
        n=f(a,'none'); s=f(a,'second'); eq=math.sqrt(float(a)*1e4/math.pi)
        print(a,f'{n:.4f}',f'{s:.4f}',float(c(float(a))),'eq r %.1f'%eq,'zone ha %.2f'%(math.pi*float(n)**2/1e4))
    # largest slope, m per ha
    g=np.linspace(0,3,300001); 
    ff=lambda A:(lambda s,L:(1-s)*(126.84*L+383.57)+s*(140*L+500))(1/(1+np.exp(-50*(A-.2))),np.log(A+.05))
    d=np.diff(ff(g))/np.diff(g); i=d.argmax(); print('max slope',d[i],g[i],'min',d.min()); 
    j=(g[:-1]>.08)&(g[:-1]<.4); i=d[j].argmax(); print('slope around 0.2: max',d[j].max(),g[:-1][j][i])
    y=c(g); dn=np.diff(y); print('falls of the rounded curve: steps falling',(dn<-1e-9).sum(),'range',g[:-1][dn<-1e-9].min(),g[:-1][dn<-1e-9].max())
    run=np.maximum.accumulate(y)-y; k=run.argmax(); print('largest fall below an earlier value',run[k],'at',g[k]); 
    lo=600;hi=700
    for _ in range(60):
        m=(lo+hi)/2
        if math.pi*ff(np.float64(m))**2/1e4>m: lo=m
        else: hi=m
    print('zone smaller than body from',lo,ff(np.float64(lo)))
    fs=json.load(open(str(ROOT)+'/native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json'))['features']
    A=np.array([x['properties']['area_ored'] for x in fs]); r=c(A); o=np.argsort(A,kind='stable')
    print('bodies',len(A),A.min(),A.max(),'r',r.min(),r.max()); rr=r[o]; m=np.maximum.accumulate(rr)-rr; print('bodies with smaller zone than a smaller body',(m>1e-9).sum(),m.max())
    k=int(np.argmax(m)); j=int(np.argmax(rr[:k+1])); print(A[o][j],rr[j],A[o][k],rr[k])
    e=max(abs(float(f(repr(float(a)),'second'))-float(b)) for a,b in zip(A,r)); print('float vs exact, max m',e)
    e=0
    rng=np.random.default_rng(1)
    for a in 10**rng.uniform(-8,7,20000): e=max(e,abs(float(f(repr(float(a)),'second'))-float(c(a))))
    print('20000 random, max m',e)
