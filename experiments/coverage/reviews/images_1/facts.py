import json,datetime as dt
from collections import Counter
from statistics import median
f=json.load(open('experiments/coverage/images/runs/1/found.json')); G=lambda k:f[k]['answer']; D=86400000
print('requests',sum(v['requests'] for v in f.values()))
o=dt.date(2000,7,1).toordinal(); pos=lambda y:dt.date(y,7,1).toordinal()-o
def pct(v,p):
    v=sorted(v);n=len(v);q,r=divmod(n*p,100);return v[q] if r else (v[q-1]+v[q])/2
E=G('p95 of the wet days')
for k in('dry west','Chintamani','Western Ghats'):
    r=[v for a in(2000,2009,2017) for v in G(f'rain {k} {a}')]; w=[v for v in r if v is not None and v>1]; L=pct(w,95)
    ys=[r[pos(y):pos(y+1)] for y in range(2004,2025)]
    h=[sum(v>L for v in x) for x in ys]; h2=[sum(v>E[k] for v in x) for x in ys]
    print(k,len(r),pos(2025),'None',r.count(None),'wet',len(w),'per yr',len(w)/25,'lim',round(L,3),'EE',round(E[k],3),round(E[k]-L,3),'heavy',sum(h),sum(h2),'share',sum(v>L for v in w)/len(w),'heavy per yr min/max',min(h),max(h),'change yrs',sum(a!=b for a,b in zip(h,h2)),'zero',h.count(0),'share of rain',sum(v for v in w if v>L)/sum(r), 'distinct vals', len(set(w)))
Y=G('images in each year from July')
for k,per in(('fire',1),('rain',1),('wind',24)): print(k,{2004+i:per*(pos(2005+i)-pos(2004+i))-n for i,n in enumerate(Y[k]) if per*(pos(2005+i)-pos(2004+i))!=n})
A=dt.date(2022,7,1).toordinal()-719163
tot=Counter()
for k in('dry west','Chintamani','Western Ghats','Bundelkhand','Bastar','Punjab'):
    g=[x[-2:] for x in G('land cover, '+k)]; c=Counter()
    for i in range(26):
        v=[(t,int(l)) for t,l in g if (A+14*i)*D<=t<(A+14*i+14)*D and l is not None]
        n=len(v); c['none']+=n==0;c['one']+=n==1
        if n:
            m=Counter(l for _,l in v); mx=max(m.values()); L=[x for x in m if m[x]==mx]
            if len(L)>1: c['tied']+=1; low=min(L); late=max((t,-l) for t,l in v if l in L); c['tie0']+=low==0; c['diff']+=low!=-late[1]; c['sizes '+str((n,mx,len(L)))]+=1
            for a in (0,): pass
            c['two looks same day']+=len({t//D for t,_ in v})<n
    print(k,dict(c)); tot+=c
print(dict(tot), 156)
def rows(n,k): return G(f'{n}, {k}')
z=Counter(); allv=[]; allo=[]
for k in('Chintamani','Punjab','Bastar'):
    s=[]
    for n in('HLS Landsat','HLS Sentinel'):
        for t,red,nir,q in rows(n,k): s.append((t,red is not None and nir is not None and red>=0 and nir>=0,q is not None and int(q)&14==0,red is not None and nir is not None,None if not (red is not None and nir is not None and red>=0 and nir>=0) or red+nir==0 else (nir-red)/(nir+red)))
    cc=[];vv=[]
    for i in range(27):
        a,b=A+14*i,min(A+14*i+16,A+364); w=[x for x in s if a*D<=x[0]<b*D]; vv.append(sum(x[1] for x in w)); cc.append(sum(x[1] and x[2] for x in w))
    print(k,'used',vv,'clear',cc,cc.count(0),cc.count(1)); z['0']+=cc.count(0); z['1']+=cc.count(1); z['emptywin']+=vv.count(0); z['n']+=27
    s16=[]
    for i in range(23):
        a,b=A+16*i,min(A+16*i+16,A+364); s16.append(sum(x[1] for x in s if a*D<=x[0]<b*D))
    print('   16/16 used',min(s16),max(s16))
print(dict(z))
for k in('Chintamani','Punjab','Bastar'):
    g=rows('fire',k); m=Counter(int(x[1]) for x in g if x[1] is not None); days={x[0]//D for x in g}
    print(k,len(g),dict(m),'missing',[str(dt.date.fromordinal(719163+d)) for d in range(A,A+365) if d not in days],'frp',sum(x[2] is not None for x in g))
