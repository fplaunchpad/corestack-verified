import os
from real import *
from collections import Counter
def inside(o,x,y): # second reckoning: a centre in one part with an odd number of edges east of it
    for p in o:
        n=0
        for r in p:
            for i in range(len(r)):
                (ax,ay),(bx,by)=r[i-1],r[i]
                if (ay<=y)!=(by<=y):
                    if by<ay: ax,ay,bx,by=bx,by,ax,ay
                    if (y-ay)*(bx-ax)>(x-ax)*(by-ay): n+=1
        if n%2: return True
    return False
B=os.environ['REPO']+'/native/build/pipelines/'
W=[outline(f['geometry']) for f in json.load(open(B+'B/drought.chik_ballapur_chintamani_drought.json'))['features']]
px,(x,y,d,a)=pixels(W); bad=0
for o,(t,p) in zip(W,px):
    xs=[c[0] for q in o for r in q for c in r]; ys=[c[1] for q in o for r in q for c in r]
    w=[r*a+c for r in range((y-max(ys))//S-1,(y-min(ys))//S+2) for c in range((min(xs)-x)//S-1,(max(xs)-x)//S+2) if inside(o,x+c*S+S//2,y-r*S-S//2)]
    bad+=w!=p
print('watersheds whose pixels differ from the second reckoning:',bad)
F=[f for f in json.load(open(B+'C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features'] if f['geometry']]
V=[outline(f['geometry']) for f in F]; ar=areas(V); pa=(S/1e15)**2
for claim in (0,1):
    pv,g=pixels(V,claim); print('villages',len(V),'claim',claim,'touched only',sum(t for t,_ in pv),'at most 3 pixels',sum(len(p)<=3 for _,p in pv))
    rows=sorted((v/(len(p)*pa),round(v/1e4,1),len(p),t,f['properties'].get('vill_name') or f['properties'].get('NAME') or i) for i,((t,p),v,f) in enumerate(zip(pv,ar,F)) if t); print([(round(r[0],3),)+r[1:] for r in rows][:12])
import statistics
ow=Counter(q for t,p in pixels(V,0)[0] for q in p); print('pixels in two or more villages, each:',sum(v>1 for v in ow.values()))
