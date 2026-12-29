"""Made-up shapes with crossing and doubled sides, holes outside, make_valid raised',len(fails),'several parts: side against buffer(0), odd against make_valid. Small whole corners."""
from real_common import *
import random, warnings; warnings.filterwarnings('ignore')
from shapely.geometry import MultiPolygon, Polygon
from shapely.validation import make_valid
import sys
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); S=10**12
def rg(m,g): return [(random.randrange(g),random.randrange(g)) for _ in range(random.randrange(3,m))]
sh=[]
for _ in range(N):
    g=random.choice([4,7,20]); m=random.choice([5,8,12]); sh.append([[rg(m,g)]+[rg(6,g) for _ in range(random.choice([0,0,1,2]))] for _ in range(random.choice([1,1,1,2,3]))])
def enc(o): return w_outline([[[(x*S,y*S) for x,y in r] for r in p] for p in o])
A={k:ask([[2,k,10**8,10**8,*enc(o),0] for o in sh],tag='mu%s'%sys.argv[1]) for k in (0,2)}
fails=[]; bad={'side':[], 'odd1':[], 'oddn':[]}
for i,o in enumerate(sh):
    G=MultiPolygon([Polygon(p[0],p[1:]) for p in o]) if len(o)>1 else Polygon(o[0][0],o[0][1:])
    a=G.buffer(0).area
    try: c=make_valid(G).area
    except Exception: c=A[0][i][1]/1e8; fails.append(i)
    if abs(a-A[2][i][1]/1e8)>1e-6: bad['side'].append((i,a,A[2][i][1]/1e8,o))
    if abs(c-A[0][i][1]/1e8)>1e-6: bad['odd1' if len(o)==1 else 'oddn'].append((i,c,A[0][i][1]/1e8,o))
print(N,'shapes;',{k:len(v) for k,v in bad.items()},'make_valid raised',len(fails),'several parts',sum(len(o)>1 for o in sh))
for k,v in bad.items():
    for x in sorted(v,key=lambda x:sum(len(r) for p in x[3] for r in p))[:3]: print(k,x)
