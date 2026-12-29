"""Further figures on the real layers: what else can mislead."""
import warnings; warnings.filterwarnings('ignore')
import sys, json, pathlib, collections, random; O=pathlib.Path(__file__).resolve().parents[1]; sys.path.insert(0,str(O/'real')); sys.path.insert(0,str(O/'base/native/places'))
from times2_data import *
import shapely, pyproj, numpy as np; from shapely.geometry import shape; from shapely.ops import transform
t=pyproj.Transformer.from_crs(4326,32643,always_xy=True).transform
go=lambda q: ask(str(O/'places'),packed(q),O/'tmp').split('\n')[:-1]
# 1. in the watersheds and outside the villages
pts=[(u(f['properties']['lon']),u(f['properties']['lat'])) for f in NN]; work=[(None,[],p) for p in pts]
a=go(numbers(5,one=[(None,[],o) for o in W],two=work))[2:]; b=go(numbers(5,one=[(None,[],o) for o in V],two=work))[2:]
print('works in the watersheds', a.count('1'), 'of them in no village', sum(x=='1' and y=='0' for x,y in zip(a,b)), '; in a village and no watershed', sum(x=='0' and y=='1' for x,y in zip(a,b)))
# 2. villages without a number, and numbers on two lines
ids=[f['properties']['vill_ID'] for f in VV]; g=[transform(t,shape(f['geometry']).buffer(0)) for f in VV]
c=collections.Counter(ids); print('villages with number 0:', c[0], 'area share', shapely.union_all([x for x,i in zip(g,ids) if i==0]).area/shapely.union_all(g).area, 'numbers on several lines', {i:n for i,n in c.items() if n>1 and i})
# 3. section 6 with the works as facilities
r=go(numbers(6,one=[(i,[],o) for i,o in zip(ids,V)],two=[(k+1,[None],p) for k,p in enumerate(pts)])); print('section 6, works as facilities: inside two repeats without', r[1], 'pairs', len(r)-2, 'with village 0', sum(l.split()[1]=='0' for l in r[2:]), 'with the town', sum(l.split()[1]=='803231' for l in r[2:]))
# 3b. with each line of the layer as its own village
r=go(numbers(6,one=[(k+1,[],o) for k,o in enumerate(V)],two=[(k+1,[None],p) for k,p in enumerate(pts)])); print('each line a village:', r[1], 'pairs', len(r)-2)
# 4. how near to the border the point of a village is, against the widest circle in the village
P=json.load(open(O/'real/points.json')); d=np.array([shapely.Point(*t(*p)).distance(x.boundary) for p,x in zip(P,g)]); m=np.array([max(shapely.maximum_inscribed_circle(q,20).length for q in (x.geoms if x.geom_type=='MultiPolygon' else [x])) for x in g]); q=d/m; o=np.argsort(q)
print('point against the best point: ratio', np.percentile(q,[0,10,50]).round(2), [(VV[i]['properties']['vill_name'],round(d[i]),round(m[i]),round(g[i].area/1e6,2)) for i in o[:5]])
pole=[max((shapely.maximum_inscribed_circle(q,20) for q in (x.geoms if x.geom_type=='MultiPolygon' else [x])),key=lambda s:s.length) for x in g]; off=np.array([shapely.Point(*t(*p)).distance(shapely.Point(s.coords[0])) for p,s in zip(P,pole)]); print('and metres from it: median', np.median(off).round(), 'max', off.max().round())
cen=np.array([shapely.Point(*t(*p)).distance(x.centroid) for p,x in zip(P,g)]); print('metres from the centroid: median', np.median(cen).round(), '90%', np.percentile(cen,90).round(), 'max', cen.max().round())
# 5. a watershed that lies half in each of two tehsils with least one half
from ask import rect, DEG
H=10**13
R=lambda w,s,e,n:[[[(w*H,s*H),(e*H,s*H),(e*H,n*H),(w*H,n*H)]]]
for w,e,name in ((0,10,'A'),(10,20,'B')): print('tehsil',name,go(numbers(3,0,500000,asked=['s','d','t'],one=[(None,['s','d','t'],R(w,0,e,10))],two=[(7,[],R(5,2,15,4))])))
# 6. shares: the area of the 114 watersheds, weighted
sh=[int(l.split()[1])/1e6 for l in go(numbers(3,1,0,asked=['s','d','t'],one=[(None,['s','d','t'],o) for o in V],two=[(k+1,[],o) for k,o in enumerate(W)]))[2:]]; ha=[float(f['properties']['area_in_ha']) for f in WW]
print('section 3 on the real layers: at most half', sum(x<=.5 for x in sh),'>0',sum(x>0 for x in sh),'>=1%',sum(x>=.01 for x in sh),'>1%',sum(x>.01 for x in sh),'>=10%',sum(x>=.1 for x in sh),'>=50%',sum(x>=.5 for x in sh),'; km2 whole', sum(ha)/100, 'weighted', sum(x*y for x,y in zip(sh,ha))/100)
