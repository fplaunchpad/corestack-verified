"""Real input: outlines of 114 watersheds (drought layer), villages, points of works. Few works = below 100. Needs places_env.sh."""
import sys,json,collections,pathlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent)); from works_census import ask,run,M,P
from shapely.geometry import shape,Point; from shapely import STRtree
from shapely.validation import make_valid
import math
def feats(f): return json.load(open(P+f))['features']
W=[(f['properties'].get('uid') or f['properties'].get('UID'),make_valid(shape(f['geometry']))) for f in feats('B/drought.chik_ballapur_chintamani_drought.json')]
V=[(f['properties']['vill_ID'],make_valid(shape(f['geometry'])),f['properties']['TOT_P']) for f in feats('C/panchayat_boundaries.chik_ballapur_chintamani.json')]
k=(111.32**2)*math.cos(math.radians(13.4))*100   # ha for a square degree, near enough
tree=STRtree([g for _,g in W]); vt=STRtree([g for _,g,_ in V]); cnt=collections.Counter(); vcnt=collections.Counter(); inside=0
for f in feats('C/nrega_assets.chik_ballapur_chintamani.json'):
    p=f['properties']; q=Point(p['lon'],p['lat']); h=[i for i in tree.query(q) if W[i][1].covers(q)]; inside+=bool(h)
    for i in h[:1]: cnt[i]+=1
    for i in [i for i in vt.query(q) if V[i][1].covers(q)][:1]: vcnt[V[i][0]]+=1
print('watersheds',len(W),'works inside',inside,'of 84891; in a village shape',sum(vcnt.values()))
marks=[[i+1,int(cnt[i]<100)] for i in range(len(W))]; print('watersheds with fewer than 100 works',sum(m for _,m in marks))
def lists(least,share=0):
    out=[]
    for i,(u,g) in enumerate(W):
        l=[]
        for j in tree and vt.query(g):
            a=V[j][1].intersection(g).area*k
            if a>least and a>=share*V[j][1].area*k: l.append(V[j][0])
        out.append([i+1,sorted(l)])
    return out
ids=sorted({v for v,_,_ in V if v>=1})
for name,l in (('any shared area',lists(0)),('above 1 ha',lists(1)),('at least 5% of the village',lists(0,.05)),('at least half',lists(0,.5))):
    r=run(ask(6,[len(W),1],[[v] for v in ids],l,marks))[0]; m={v:r[5+4*n:9+4*n] for n,v in enumerate(ids)}
    y=[v for v in ids if m[v][0]==1]; print(name,'1/0/M',r[1:4],'without list',r[4],'| marked villages that have 100 works or more themselves',sum(vcnt[v]>=100 for v in y),'max',max([vcnt[v] for v in y] or [0]),'villages with <100 works not marked',sum(m[v][0]==0 and vcnt[v]<100 for v in ids))
    # the way back once more by hand
    ls=dict(l); mk=dict(marks); hand=lambda v:(max([mk[w] for w in ls if v in ls[w]],default=None)); assert all((m[v][0]==hand(v)) or (hand(v) is None and m[v][1]==5) for v in ids)
few=[v for v in ids if vcnt[v]>=0]; print('villages: works below 100',sum(vcnt[v]<100 for v in ids),'below 100 with fewer than 500 people',sum(vcnt[v]<100 and next(p for q,_,p in V if q==v)<500 for v in ids),'0 works',sum(vcnt[v]==0 for v in ids))
pop={v:p for v,_,p in V if v>0}; r=run(ask(8,[1,100,300,0],[[vcnt[v],M] for v in ids]))[0]; print('classes of works per village',collections.Counter(r[1::4])if 0 else collections.Counter(r[1:][0::3]))
hi=[v for v in ids if vcnt[v]>=300]; lo=[v for v in ids if vcnt[v]<100]; per=lambda l:[round(vcnt[v]/pop[v],2) for v in l if pop[v]]
print('works per person: high',min(per(hi),default=0),'low max',max(per(lo),default=0),'low villages with more per person than the lowest high one',sum(x>min(per(hi)) for x in per(lo)) if hi else '')
