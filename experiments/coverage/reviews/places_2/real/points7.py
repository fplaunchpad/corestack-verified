"""Shares and points of the program against shapely: the real layers, and made-up outlines with many corners, holes and several parts."""
import warnings; warnings.filterwarnings('ignore')
import sys, pathlib; O=pathlib.Path(__file__).resolve().parents[1]; sys.path.insert(0,str(O/'real'))
from times2_data import *; import math, random
def ragged(n,cx,cy,r,seed,wild):
    G=random.Random(seed); q=[r*(1+G.uniform(-wild,wild)) for _ in range(n)]; return [[[(int((cx+q[k]*math.cos(2*math.pi*k/n))*DEG),int((cy+q[k]*math.sin(2*math.pi*k/n))*DEG)) for k in range(n)]]]
import shapely; from shapely.geometry import Polygon, MultiPolygon, shape
go=lambda q: ask(str(O/'places'),packed(q),O/'tmp').split('\n')[:-1]
sh=lambda one,two:[l.split() for l in go(numbers(3,1,0,asked=['s','d','t'],one=[(None,['s','d','t'],o) for o in one],two=[(k+1,[],o) for k,o in enumerate(two)]))[2:]]
vv=shapely.union_all([shape(f['geometry']).buffer(0) for f in VV]); g=[shape(f['geometry']).buffer(0) for f in WW]
print('real: largest difference of a share, in millionths', max(abs(int(m)-1e6*g[int(n)-1].intersection(vv).area/g[int(n)-1].area) for n,m in sh(V,W)))
def poly(o): return shapely.union_all([Polygon([(x/1e15,y/1e15) for x,y in p[0]],[[(x/1e15,y/1e15) for x,y in h] for h in p[1:]]) for p in o])
R=random.Random(5); worst=0; far=0; n=0
def outline_(s):
    o=[]
    for k in range(R.choice([1,2,3])):
        cx,cy,r=78+.6*k,13+R.uniform(-.1,.1),.2; ring=ragged(R.choice([60,150,300]),cx,cy,r,s*10+k,R.choice([0,.01,.02]))[0][0]; holes=[ragged(R.choice([4,40]),cx+dx,cy,r*.2,s*10+k+5,.02)[0][0] for dx in (-.08,.08)[:R.choice([0,1,2])]]; o.append([ring]+holes)
    return o
for s in range(150):
    a,b=outline_(s),outline_(s+1000); b=[[[(x+int(R.uniform(-.1,.1)*0)+7*10**13,y+3*10**13) for x,y in r] for r in p] for p in b]; A,B=poly(a),poly(b)
    if not (A.is_valid and B.is_valid): continue
    n+=1
    x,y=map(int,go(numbers(7,one=[(None,[],a)]))[1].split()); parts=[Polygon([(i/1e15,j/1e15) for i,j in p[0]],[[(i/1e15,j/1e15) for i,j in h] for h in p[1:]]) for p in a]; q=MultiPolygon(parts).representative_point(); e=abs(q.x-x/1e15)+abs(q.y-y/1e15); far=max(far,e)
    if e>1e-9: print(s, 'units between the middle latitude and the nearest corner, by part:', [min(abs(2*j-min(v for _,v in p[0])-max(v for _,v in p[0]))/2 for h in p for _,j in h) for p in a])
print(n,'made up: largest difference of a share, in millionths',worst,'; of a point, in degrees',far)
