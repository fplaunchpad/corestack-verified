import json,sys,collections,random,warnings; warnings.filterwarnings('ignore')
from fractions import Fraction as F
import geopandas as gpd; from shapely.geometry import shape,Point
from ask import run; U=10**15
fs=json.load(open(sys.argv[1]),parse_float=str,parse_int=str)['features']
print(len(fs), list(fs[0]['properties'])[:8])
def o(g):
    c=g['coordinates']; c=[c] if g['type']=='Polygon' else c
    return [[[tuple(int(F(v)*U) if (F(v)*U).denominator==1 else 1/0 for v in p[:2]) for p in r] for r in q] for q in c]
gs=json.load(open(sys.argv[1]))['features']
uid=[f['properties'].get('uid') for f in fs]; print('uids twice',[u for u,n in collections.Counter(uid).items() if n>1], 'sorted as text = sorted by position?', sorted(uid)[:4])
G=gpd.GeoDataFrame({'uid':uid},geometry=[shape(g['geometry']) for g in gs]); print('invalid',(~G.is_valid).sum())
big=[]; 
for i in range(len(G)):
    for j in G.sindex.query(G.geometry[i],predicate='intersects'):
        if j>i:
            a=G.geometry[i].intersection(G.geometry[j]).area/min(G.geometry[i].area,G.geometry[j].area)
            if a>0: big.append((a,uid[i],uid[j]))
print('overlapping pairs',len(big),sorted(big)[-3:])
L=[o(f['geometry']) for f in fs]
areas=[f['properties'].get('area_in_ha') for f in fs]; print('area_in_ha',areas[:2])
st=[None if a is None else int(F(a)*10**8+F(1,2)) for a in areas]
a=[run([(2,s,4*10**10,L,st)])[0].split() for s in (0,1,2)]
print('remain column/each/drawn',[x[1] for x in a]); 
Gc=G.set_crs(4326); code=(Gc.to_crs(6933).area/1e4>400); print('code drawn',int(code.sum()), 'same set', [i+1 for i in range(len(G)) if code[i]]==list(map(int,a[2][2:2+int(a[2][1])])))
if areas[0]: print('code column',sum(float(x)>400 for x in areas))
# section 3 against the DPR code
R=random.Random(5); W=[(i+1,l) for i,l in enumerate(L)]; x0,y0,x1,y1=G.total_bounds; worst=0;dif=0
from collections import Counter
for t in range(200):
    P=[(R.uniform(x0,x1),R.uniform(y0,y1)) for _ in range(6)]; q=[tuple(int(F(repr(float(v)))*U) for v in p) for p in P]
    r=run([(3,1,0,W,q[:3],q[3:])])[0].split(); hit=[]
    for k,p in enumerate(P[:3]):
        m=G[G.intersects(Point(*p))]; hit.append(m.index[0]+1 if len(m) else 0)
    dif+=[int(v) for v in r[2:7:2]]!=hit
    ch=sorted(set(hit)-{0}); w=[next((i for i in range(1,len(G)+1) if i in ch and Point(*p).within(G.geometry[i-1])),0) for p in P[3:]]
    dif+=[int(v) for v in r[-5::2]]!=w
    if ch:
        c=G[G.index.isin([i-1 for i in ch])].geometry.unary_union.centroid; v=r[7:]; n=int(v[0]); v=v[1+3*n:]; worst=max(worst,abs(int(v[0])/1e9-c.x),abs(int(v[1])/1e9-c.y))
print('section 3: 200 villages, differ',dif,'centre off at most',worst)
