"""Real shapes: three ways of repair, against shapely. Areas in cm2 at the middle latitude of each shape."""
from real_common import *
from shapely.geometry import shape
from shapely.validation import make_valid, explain_validity
import shapely, collections
print('GEOS',shapely.geos_version)
for name,path in (('bodies',SWB),('watersheds',MWS),('villages',VIL)):
    F=load(path); O=[outline(f['geometry']) for f in F]; K=[scale(lat0(o)) for o in O]
    A={k:ask([[2,k,*K[i],*w_outline(o),0] for i,o in enumerate(O)],tag='rep') for k in (0,1,2)}
    assert all(x[0]==0 for k in A for x in A[k])
    S=[shape(f['geometry']) for f in F]; inv=[i for i,s in enumerate(S) if not s.is_valid]
    un=[i for i in range(len(F)) if A[0][i][4]==0]
    print(name,len(F),'not valid for GEOS',len(inv),'same=0',len(un),'zero area',sum(A[0][i][1]==0 for i in range(len(F))),'corners max',max(sum(len(r) for p in o for r in p) for o in O),'holes',sum(len(p)-1 for o in O for p in o))
    print('  reasons',collections.Counter(explain_validity(S[i]).split('[')[0] for i in inv).most_common(4))
    for i in un: print('  differs',i,'odd/round/side m2',[A[k][i][1]/1e4 for k in A],'lost',[A[k][i][2]/1e4 for k in A],'added',[A[k][i][3]/1e4 for k in A], 'buffer0', S[i].buffer(0).area*K[i][0]*K[i][1]/1e6)
    worst=max(range(len(F)),key=lambda i:abs(S[i].buffer(0).area*K[i][0]*K[i][1]/100-A[2][i][1])); d=lambda i:(S[i].buffer(0).area*K[i][0]*K[i][1]/100-A[2][i][1])
    print('  largest difference buffer(0) - side, cm2',d(worst),'of',A[2][worst][1]); m=lambda i:(make_valid(S[i]).area*K[i][0]*K[i][1]/100-A[0][i][1]); w=max(range(len(F)),key=lambda i:abs(m(i))); print('  largest difference make_valid - odd, cm2',m(w))
    T=[A[0][i][1]/1e8 for i in range(len(F))]
    if name=='watersheds':
        s=[i for i in range(len(F)) if T[i]<=400]; st=[f['properties']['area_in_ha'] for f in F]
        print('  at most 400 ha drawn',len(s),'ha in them',sum(T[i] for i in s),'of',sum(T),'stored<=400',sum(v<=400 for v in st),'stored/drawn',sum(st)/sum(T),min(a/b for a,b in zip(st,T)),max(a/b for a,b in zip(st,T)))
    if name=='bodies':
        ar=[f['properties']['area_ored']*1e4 for f in F]; print('  area<900 m2 drawn',sum(t*1e4<900 for t in T),'area_ored<900',sum(a<900 for a in ar),'ratio stored/drawn',sum(ar)/sum(T)/1e4)
    json.dump([A[0][i][1] for i in range(len(F))],open(f'{HERE}/area_{name}.json','w'))
