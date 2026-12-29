"""Real bodies with real watersheds and villages: touch against area, against shapely and against the published columns."""
from real_common import *
from shapely.geometry import shape
from shapely.strtree import STRtree
import collections, time
B,W,V=load(SWB),load(MWS),load(VIL)
key=next(k for k in V[0]['properties'] if k.lower() in('vill_name','name','village','panchayat','vill_nam'))
print('village name column',key,'blank names',sum(not v['properties'][key] for v in V),'different',len({v['properties'][key] for v in V}))
OB=[outline(f['geometry']) for f in B]; OW=[outline(f['geometry']) for f in W]; OV=[outline(f['geometry']) for f in V]
R={}
for how in (0,1):
    q=[5,how,len(B)]
    for o in OB: q+=w_outline(o)
    q.append(len(W))
    for f,o in zip(W,OW): q+=text(f['properties']['uid'])+w_outline(o)
    q.append(len(V))
    for f,o in zip(V,OV): q+=text(f['properties'][key] or None)+w_outline(o)
    t=time.time(); a=ask([q],tag='vil')[0]; print('meet',how,'seconds',round(time.time()-t,1)); assert a[0]==0
    i=1; L=[]
    def tx():
        global i
        n=a[i]; i+=1
        if n<0: return None
        s=''.join(map(chr,a[i:i+n])); i+=n; return s
    for _ in B:
        d=tx(); nw=a[i]; one=a[i+1]; i+=2; assert one==1; m,no,nn=a[i:i+3]; i+=3; t_=tx(); l=tx(); L.append((d,nw,m,no,nn,t_,json.loads(l)))
    assert i==len(a); R[how]=L
T,A=R[0],R[1]; n=len(B)
print('bodies',n,'watersheds differ',sum(T[i][1]!=A[i][1] for i in range(n)),'village count differs',sum(T[i][2]!=A[i][2] for i in range(n)),'names differ',sum(T[i][6]!=A[i][6] for i in range(n)))
print('touch: watersheds met',collections.Counter(x[1] for x in T),'villages',collections.Counter(x[2] for x in T)); print('area:  watersheds met',collections.Counter(x[1] for x in A),'villages',collections.Counter(x[2] for x in A))
SB,SW,SV=[[shape(f['geometry']).buffer(0) for f in F] for F in (B,W,V)]
for nm,S,c in (('watersheds',SW,1),('villages',SV,2)):
    tr=STRtree(S); dt=da=0; tiny=[]
    for i,s in enumerate(SB):
        c1=tr.query(s,predicate='intersects'); c2=[j for j in tr.query(s) if s.intersection(S[j]).area>0]
        dt+=len(c1)!=T[i][c]; da+=len(c2)!=A[i][c]
        kx,ky=scale(lat0(OB[i]))
        if len(c2)>1: tiny.append(min(s.intersection(S[j]).area/s.area for j in c2))
    print(nm,'shapely differs: touch',dt,'area',da,'| bodies in several by area',len(tiny),'of these with a share below 1%',sum(t<.01 for t in tiny),'below 5%',sum(t<.05 for t in tiny))
P_=[f['properties'] for f in B]
pub=[sorted(set(json.loads(p['intersecting_villages'] or '[]'))) for p in P_]
print('published names = touch',sum(sorted(x[6])==p for x,p in zip(T,pub)),'= area',sum(sorted(x[6])==p for x,p in zip(A,pub)),'published count = names touch',sum(x[4]==p['intersecting_villages_count'] for x,p in zip(T,P_)))
print('names differ from number of villages (touch)',sum(x[2]!=x[4] for x in T), 'example', next(((T[i][5],A[i][5]) for i in range(n) if T[i][6]!=A[i][6]),None))
