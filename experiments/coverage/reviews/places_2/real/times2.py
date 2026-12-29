import os
import sys, json, pathlib; O=pathlib.Path(__file__).resolve().parents[1]; sys.path.insert(0,str(O/'real'))
from times import *; from decimal import Decimal
R=os.environ['REPO']+'/native/build/'
def u(v): return int(Decimal(repr(v))*DEG)
def outline(g):
    parts=[g['coordinates']] if g['type']=='Polygon' else g['coordinates']
    return [[[(u(c[0]),u(c[1])) for c in (r[:-1] if r[0]==r[-1] else r)] for r in p] for p in parts]
W=[outline(f['geometry']) for f in json.load(open(R+'pipelines/B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'))['features']]
V=[outline(f['geometry']) for f in json.load(open(R+'pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']]
n=lambda o: sum(len(r) for p in o for r in p)
print('corners: watersheds', min(map(n,W)), sorted(map(n,W))[57], max(map(n,W)), sum(map(n,W)), 'villages', sum(map(n,V)), max(map(n,V)))
if sys.argv[1]=='real':
    a=go('touch, real: 443 lines of tehsil, 114 watersheds',numbers(3,1,0,asked=['s','d','t'],one=[T(o) for o in V],two=[(k+1,[],o) for k,o in enumerate(W)]),570); print(a and a[:200])
if sys.argv[1]=='one':
    a=go('share, real: 443 lines of tehsil, 1 watershed',three(V,W[:1]),300)
if sys.argv[1]=='largest':
    f=[(None,[],o) for o in V]; a=go('section 4 largest: 443 villages as features in 114 real watersheds',numbers(4,0,one=[(k+1,[],o) for k,o in enumerate(W)],two=f),570)
if sys.argv[1]=='smooth':
    for n_,s in ((2000,4000),): go('one smooth',three([smooth(s,78,13,.25)],[smooth(n_,78.15,13.1,.12)]))
