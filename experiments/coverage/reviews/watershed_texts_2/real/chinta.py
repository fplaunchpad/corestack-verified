import json,math,collections,re,sys
from statistics import median
B=__import__('os').environ['REPO']+'/native/build/'
F=lambda p:json.load(open(B+p))['features']
P=lambda p:{f['properties']['uid']:f['properties'] for f in F(p)}
D=P('pipelines/B/drought.chik_ballapur_chintamani_drought.json');G=P('pipelines/B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json');cl=P('terrain-scout/published/cluster.json')
W=sorted(cl); Y=range(2017,2026)
dy={u:[y for y in Y if (D[u].get(f'number_of_weeks_in_moderate_drought_{y}') or 0)+(D[u].get(f'number_of_weeks_in_severe_drought_{y}') or 0)>=5] for u in W}
print('years in layer',[y for y in range(2015,2028) if f'number_of_weeks_in_moderate_drought_{y}' in D[W[0]]],'watersheds with drought',sum(map(bool,dy.values())),'only one',sum(len(v)==1 for v in dy.values()))
ys=[f'{y}_{y+1}' for y in range(2017,2025)]; dg={u:[json.loads(G[u][y])['DeltaG'] for y in ys] for u in W}; rn={u:[json.loads(G[u][y])['Precipitation'] for y in ys] for u in W}
pos=[u for u in W if sum(dg[u])>0]; print('sum above 0',len(pos),'last three a loss',sum(sum(dg[u][-3:])<0 for u in pos),'last three a loss in all',sum(sum(dg[u][-3:])<0 for u in W), 'last year alone',sum(dg[u][-1]<0 for u in pos))
def mk(v,n0=5):
    n=len(v); s=sum((v[j]>v[i])-(v[j]<v[i]) for i in range(n) for j in range(i+1,n)); var=n*(n-1)*(2*n+5)/18; z=(abs(s)-1)/math.sqrt(var) if s else 0; return 0 if z<=1.96 else (1 if s>0 else -1)
print('trend of the change',collections.Counter(mk(v) for v in dg.values())); cum={u:[sum(dg[u][:i+1]) for i in range(8)] for u in W}; print('trend of the running level',collections.Counter(mk(v) for v in cum.values()), 'positive sum and falling level',sum(mk(cum[u])<0 for u in pos))
less=n=0
for u in W:
    yy=[y for y in dy[u] if y<2025]; 
    if yy: a=[rn[u][y-2017] for y in yy]; b=[r for i,r in enumerate(rn[u]) if i+2017 not in yy]; n+=1; less+=sum(a)/len(a)>sum(b)/len(b)
print('drought years with more rain than others',less,'of',n)
K=['plain_area','ridge_area','slopy_area','valley_area','hill_slopes_area'];A={u:cl[u]['area_in_ha'] for u in W};T=sum(A.values());q=[sum(A[u]*cl[u][k] for u in W)/T for k in K]
H=lambda p:-sum(x*math.log(x) for x in p if x>0)
def div(p,q):
    p=[x/sum(p) for x in p];q=[x/sum(q) for x in q];return H([(a+b)/2 for a,b in zip(p,q)])-(H(p)+H(q))/2
d=[div([cl[u][k] for k in K],q) for u in W];print('distance',sum(x>.01 for x in d),'divergence',sum(x>.1 for x in d),'max',max(d))
sl=P('terrain-scout/published/lulc_slope.json');print('slopes',len(sl),100*sum(A[u] for u in sl)/T,100*sum(A[u]*cl[u]['slopy_area'] for u in sl)/sum(A[u]*cl[u]['slopy_area'] for u in W))
r=[cl[u]['valley_area']+cl[u]['ridge_area']+cl[u]['hill_slopes_area'] for u in W];print('rest',median(r),max(r))
C='change-data/published/';df,af,dgd,ci=(P(C+f'{n}.json') for n in('Deforestation','Afforestation','Degradation','CropIntensity'))
print({k:v for k,v in df[W[0]].items() if isinstance(v,(int,float))});print(list(af[W[0]]));print(list(ci[W[0]]),list(dgd[W[0]]))
hit=[u for u in W if df[u]['total_def']>=20];ta=[k for k in af[W[0]] if 'total' in k][0];print('trees alert',len(hit),'gained more',sum(af[u][ta]>df[u]['total_def'] for u in hit),'program > 50',sum(df[u]['total_def']>50 for u in W))
low=[u for u in W if dgd[u]['f_ba']+dgd[u]['f_sc']>30 and ci[u]['total_change']>30];print('low yield',len(low),'mostly more crops',sum(2*(ci[u]['do_tr']+ci[u]['si_do']+ci[u]['si_tr'])>ci[u]['total_change'] for u in low))
