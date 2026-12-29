"""Real input: census fields of the published village layer of Chintamani. Exact count of villages within one point of a limit (17.7)."""
import os
import json,sys,pathlib
from fractions import Fraction as F
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
P=os.environ['REPO']+'/native/build/'
import glob,works_census as w
d=json.load(open(w.P+'C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']
print(sorted(k for k in d[0]['properties']))
r={}
for f in d:
    p=f['properties']; v=p['vill_ID']
    if v: r.setdefault(v,set()).add((p['TOT_P'],p['P_SC'],p['P_ST']))
one={v:next(iter(s)) for v,s in r.items() if len(s)==1}; print('villages',len(r),'one record',len(one))
for la,lb in ((1700,3300),(1700,1700),(3300,3300),(5000,5000),(1700,2500)): pass
g=[(v,F(100*a,p),F(100*b,p)) for v,(p,a,b) in one.items() if p]
for name,LA,LB in (('defaults of the rule',17,33),('swapped',33,17)):
    dist=[(min(abs(a-LA),abs(b-LB)),v) for v,a,b in g]
    print(name,'of',len(g),'<1:',sum(x<1 for x,_ in dist),'<=1:',sum(x<=1 for x,_ in dist),'nearest to 1',[ (float(x),v) for x,v in sorted(dist,key=lambda t:abs(t[0]-1))[:3]])
    print(' only SC',sum(abs(a-LA)<=1 for _,a,_ in g),'only ST',sum(abs(b-LB)<=1 for _,_,b in g))
