# published classes and the cleaning thresholds at random points of the tehsil
from common import *
from concurrent.futures import ThreadPoolExecutor as T
A='projects/corestack-datasets/assets/datasets'; N=1600; o=[]
def pub(a):
    v,y,b=a; im=ee.Image(f'{A}/{"lulc_v2_river_basin" if v=="v2" else "LULC_v3_river_basin"}/pan_india_lulc_{v}_{y}_{y+1}').select([0],['c'])
    return f'{v}_{y}',[(f['properties']['k'],f['properties'].get('c')) for f in im.reduceRegions(fc(range(b,b+800)),ee.Reducer.first().setOutputs(['c']),10).getInfo()['features']]
def clean(a):
    kind,y,b=a
    m=O_SR if kind=='qa60' else (lambda im:O_SR(withcs(im)))
    S=ee.ImageCollection('COPERNICUS/S2_HARMONIZED').filterBounds(ROI).filterDate(f'{y}-07-01',f'{y+1}-06-30').filter(ee.Filter.lt('CLOUDY_PIXEL_PERCENTAGE',10)).map(m)
    im=S.map(lambda i:i.normalizedDifference(['B8','B4']).rename('v')).max().addBands(S.map(lambda i:i.normalizedDifference(['B3','B8']).rename('w')).max())
    q=[]
    with prof(q): r=im.reduceRegions(fc(range(b,b+400)),ee.Reducer.first(),10,tileScale=2).getInfo()['features']
    return f'{kind}_{y}',[(f['properties']['k'],f['properties'].get('v'),f['properties'].get('w')) for f in r],q[0]
with T(4) as t:
    P=t.map(pub,[(v,y,b) for v in('v2','v3') for y in (2020,2022) for b in (0,800)]); C=t.map(clean,[(k,y,b) for k in('qa60','csp') for y in(2020,2022) for b in range(0,N,400)])
    R={}
    for n,l in P: R.setdefault(n,[]).extend(l)
    K={};q=0
    for n,l,e in C: K.setdefault(n,[]).extend(l); q+=e
json.dump({'pub':R,'clean':K},open('s1.json','w'))
import collections
for n,l in R.items(): print(n,sorted(collections.Counter(c for _,c in l).items(),key=str))
print('cleaning EECU-h',round(q/3600,2))
for y in (2020,2022):
    a={k:(v,w) for k,v,w in K[f'qa60_{y}']}; b={k:(v,w) for k,v,w in K[f'csp_{y}']}
    ts=[('ndvi',0,.15),('ndvi',0,.3),('ndvi',0,.5),('ndwi',1,.15),('ndwi',1,.25)]
    print(y,'no value qa60/csp',sum(x[0] is None for x in a.values()),sum(x[0] is None for x in b.values()),{f'{n}{t}':sum(a[k][i] is not None and b[k][i] is not None and (a[k][i]>t)!=(b[k][i]>t) for k in a) for n,i,t in ts})
