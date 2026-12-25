import json,glob,numpy as np,collections
C=json.load(open('clusters.json')); C=[c for c in C if c['class']!=12]   # the project leaves out class 12
B=[f'{i}_gapfilled_NDVI_lsc' for i in range(23)]; X=np.array([[c[b] for b in B] for c in C],float); cl=[c['class'] for c in C]
pub=json.load(open('s1.json'))['pub']
def fill(v):
    # same rule as interpolate_timeseries: nearest value before and after within 120 days, linear between them, else the one that exists
    v=[None if x is None else float(x) for x in v]; o=[]
    for i,x in enumerate(v):
        if x is not None: o.append(x); continue
        b=next((j for j in range(i,-1,-1) if v[j] is not None and 16*(i-j)<=120),None); a=next((j for j in range(i,23) if v[j] is not None and 16*(j-i)<=120),None)
        if b is None and a is None: return None
        o.append(v[b]+(v[a]-v[b])*(i-b)/(a-b) if None not in(a,b) else v[a if b is None else b])
    return np.array(o)
def load(k,y): return {p['k']:[p.get(b) for b in B] for f in glob.glob(f'ser_{k}_{y}_*.json') for p in json.load(open(f))}
name={8:'single kharif',9:'single non-kharif',10:'double',11:'triple'}
for y in (2020,2022):
    if not load('csp',y): continue
    P={v:dict(pub[f'{v}_{y}']) for v in('v2','v3')}; S={k:load(k,y) for k in('qa60','csp')}; R={}
    for k in S: R[k]={i:(None if (f:=fill(v)) is None else cl[int(((X-f)**2).sum(1).argmin())]) for i,v in S[k].items()}
    I=[i for i in R['qa60'] if R['qa60'][i] and R['csp'].get(i)]; n=len(I)
    same=lambda c,p: c==p or (c==8 and p==12)
    print(f'\n{y}-{y+1}: {n} points; rerun with the project mask equals published v2 at {sum(same(R["qa60"][i],P["v2"][i]) for i in I)}, v3 {sum(same(R["qa60"][i],P["v3"][i]) for i in I)}')
    d=[i for i in I if R['qa60'][i]!=R['csp'][i]]; p=len(d)/n; print(f' class changes with Cloud Score+: {len(d)} = {100*p:.1f}% (+-{196*(p*(1-p)/n)**.5:.1f})')
    a,b=(collections.Counter(R[k][i] for i in I) for k in('qa60','csp')); print(' share now -> with the other mask',{name[c]:f'{100*a[c]/n:.1f} -> {100*b[c]/n:.1f}' for c in name})
    ci={8:1,9:1,10:2,11:3}; print(' cropping intensity %.3f -> %.3f'%tuple(np.mean([ci[R[k][i]] for i in I]) for k in('qa60','csp')))
    print(' moves',collections.Counter((name[R['qa60'][i]],name[R['csp'][i]]) for i in d).most_common(6))
    D=np.array([[np.nan if None in(u,w) else w-u for u,w in zip(S['qa60'][i],S['csp'][i])] for i in I],float); print(' mean NDVI rise per 16 days',np.round(np.nanmean(D,0),2).tolist())
