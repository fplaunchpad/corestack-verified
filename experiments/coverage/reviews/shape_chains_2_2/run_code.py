"""The two functions of computing/utils.py that the rule cites, run on a stand-in for Earth Engine in metres: shapes of shapely, pixels by their centre. Compared with mine.py."""
import subprocess,random,sys,signal,math
from fractions import Fraction as F
from shapely.geometry import Polygon,MultiPolygon,Point
from shapely.ops import unary_union
from mine import *
signal.alarm(300)
t=subprocess.run(['git','-C','/Users/kc/corestack-verified/.tools/core-stack-backend','show','800ff992:computing/utils.py'],capture_output=True,text=True).stdout
log=[]
class N:
    def __init__(s,v): s.v=v
    def lt(s,k): return N(s.v<k)
class G:
    def __init__(s,g): s.g=g.g if isinstance(g,G) else g
    def dissolve(s,maxError): log.append(('dissolve',maxError)); return G(unary_union(s.g))
    def simplify(s,e): log.append(('simplify',e)); return G(s.g.simplify(e) if SIMPLE else s.g)
    def area(s): return N(s.g.area)
    def buffer(s,d): log.append(('buffer',d)); return G(s.g.buffer(d,quad_segs=64))
class E_: pass
class I:
    def __init__(s,px): s.px=px
    def unmask(s,k): return I([(c,k if v is None else v) for c,v in s.px])
    def reduceRegion(s,reducer,geometry,scale,maxPixels,tileScale,bestEffort):
        l=[v for c,v in s.px if v is not None and geometry.g.covers(Point(c))]; m=max(l,default=None)
        class D_: get=lambda self,b:m
        return D_()
ee=E_(); ee.Geometry=G; ee.Number=lambda v:v; ee.Algorithms=E_(); ee.Algorithms.If=lambda c,a,b:a if (c.v if isinstance(c,N) else c) else b
ee.Reducer=E_(); ee.Reducer.max=lambda:'max'
src=t[t.index('def clean_geometry'):t.index('#  MAIN FUNCTION TO PROCESS')]; exec(src,globals())
R=random.Random(5); KX_,KY_=scales(int(13.5e9)); from collections import Counter
for SIMPLE in (False,True):
    C=Counter(); eg={}
    for i in range(4000):
        k=R.random(); w,h=R.choice([(R.uniform(3,40),R.uniform(3,40)),(R.uniform(2,12),R.uniform(60,200)),(R.uniform(.2,.9),R.uniform(20,90))])
        x,y=R.uniform(-40,40),R.uniform(-40,40); ps=[[(x,y),(x+w,y),(x+w,y+h),(x,y+h)]]
        parts=[[ps[0]]]
        if k<.3 and w>6 and h>6: parts[0].append([(x+w/4,y+h/4),(x+w/2,y+h/4),(x+w/2,y+h/2),(x+w/4,y+h/2)])
        if .3<k<.5: parts.append([[(x+w+5,y),(x+w+20,y),(x+w+20,y+9)]])
        if .5<k<.7: parts=[[[(x,y),(x+w,y+h/3),(x+w/2,y+h)]]]
        vals=[[R.choice([None,0,1,2,3,4,-5]) for _ in range(8)] for _ in range(8)]
        px=[((-120+30*c+15,120-30*r-15),vals[r][c]) for r in range(8) for c in range(8)]
        got=safe_reduce_max(I(px),G(MultiPolygon([Polygon(p[0],p[1:]) for p in parts])))
        X=lambda v:round((78+v/1000*1e6/KX_)*0)+78*U+round(v*1000*U/KX_); Y=lambda v:int(F('13.5')*U)+round(v*1000*U/KY_)
        o=[[[(X(a),Y(b)) for a,b in r] for r in p] for p in parts]
        m=(X(-120),Y(120),round(30000*U/KX_),round(30000*U/KY_),vals); a=answer(15000,9000000,0,o,[m,(78*U,0,1,1,[])]).split()
        want=None if a[1]=='M' else int(a[1]); un=int(a[2])>int(a[3])
        s='same' if want==got else 'none is 0' if want is None and got==0 else 'below 0, with an unknown pixel, is 0' if want is not None and want<0 and got==0 and un else 'OTHER'
        C[s]+=1; eg.setdefault(s,(parts,want,got,a[7],a[8]))
    print('simplify' if SIMPLE else 'without simplify',dict(C),sorted(set(log))); print(eg.get('OTHER'))
