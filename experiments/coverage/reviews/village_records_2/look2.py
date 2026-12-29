import os
import json,collections,warnings; warnings.filterwarnings('ignore')
from shapely.geometry import shape,Point
from shapely import STRtree
P=os.environ['REPO']+'/native/build/pipelines/'
d=json.load(open(P+'C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']
G=[shape(f['geometry']) for f in d]; V=[f['properties'] for f in d]
n=json.load(open(P+'C/nrega_assets.chik_ballapur_chintamani.json'))['features']; print('assets',len(n)); print(n[0]["properties"])
t=STRtree(G); c=collections.Counter(); ex=collections.defaultdict(list)
for a in n:
    q=a["properties"]; p=shape(a["geometry"]).centroid if a["geometry"] else Point(float(q["lon"]),float(q["lat"]))
    for i in t.query(p,predicate='intersects'): c[int(i)]+=1; ex[int(i)].append(a['properties'])
z=[i for i,v in enumerate(V) if v['vill_ID']==0]
print('shapes without number with an asset',sum(c[i]>0 for i in z),'of',len(z),'assets in them',sum(c[i] for i in z))
o=[i for i,v in enumerate(V) if v['vill_ID']]; print('with number: with an asset',sum(c[i]>0 for i in o),'of',len(o),'assets',sum(c[i] for i in o))
k=next(iter(ex)); 
for i in sorted(z,key=lambda i:-c[i])[:6]: print(V[i]['vill_name'],c[i],collections.Counter(str(p.get('Village') or p.get('village') or p.get('Panchayat')) for p in ex[i]).most_common(4))
print('all fields of the 68 are 0:',all(v==0 for i in z for k,v in V[i].items() if k not in('district','state','tehsil','vill_name')))
town=[v for v in V if v['vill_ID']==803231]; s=sorted((v['TOT_P'] for v in town),reverse=True); print('town',s[0],sum(s[1:]),len(s))
oth={v['vill_ID']:v for v in V if v['vill_ID'] not in(0,803231)}; print(len(oth),'zero in 15 cols',sum(all(v[f'{a}_{y}']==0 for a in('ADI','ASSET','BF','FC','MSW') for y in(2001,2011,2019)) for v in oth.values()),collections.Counter(v['ADI_2019'] for v in oth.values()))
print('people outside the town',sum(v['TOT_P'] for v in oth.values()),'in villages with ADI 0',sum(v['TOT_P'] for v in oth.values() if v['ADI_2019']==0))
b=json.load(open(P+'B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'))['features']; A=[f['properties'].get('area_in_ha') for f in b]; print('watersheds',len(A),'at most 400 ha',sum(a<=400 for a in A),'their area',sum(a for a in A if a<=400),'of',sum(A))
