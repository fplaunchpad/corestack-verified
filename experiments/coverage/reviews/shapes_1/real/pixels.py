"""Real bodies on a made-up grid of 30 m, moved in steps of 5 m, with every value 1: how many bodies of 900 m2 or more take no pixel with `centre`. The
grid of the real maps is not at hand. area is that of the outline, or area_ored of the layer."""
from real_common import *
B=load(SWB); OB=[outline(f['geometry']) for f in B]; K=[scale(lat0(o)) for o in OB]; AR=json.load(open(HERE+'/area_bodies.json'))
D=269494585236  # 30 m, 1/3710.6 degree of the pixels of Earth Engine
rows=[]
for sx,sy in ((0,0),(0,1),(1,0),(1,1),(2,2),(3,3),(4,5),(5,2)):
    Q=[[],[]]
    for i,o in enumerate(OB):
        xs=[c[0] for p in o for r in p for c in r]; ys=[c[1] for p in o for r in p for c in r]
        x0=(min(xs)-D)//D*D+sx*D//6-D; y1=(max(ys)//D+3)*D+sy*D//6; nc=(max(xs)-x0)//D+3; nr=(y1-min(ys))//D+3
        m=[x0,y1,D,D,nr]+([nc]+[1,1]*nc)*nr
        for t in (0,1): Q[t].append([4,t,*K[i],AR[i],15000,9000000,*w_outline(o),*m,0,0,1,1,0])
    a,b=[ask(q,tag='pix') for q in Q]
    cnt=lambda x: x[3] if x[1]==1 else x[2]
    big=[i for i in range(len(B)) if AR[i]>=9000000]; sm=[i for i in range(len(B)) if AR[i]<9000000]
    rows.append((sx,sy,len(big),sum(cnt(a[i])==0 for i in big),len(sm),sum(cnt(a[i])==0 for i in sm),sum(cnt(b[i])==0 for i in range(len(B)))))
    print('shift',sx*5,sy*5,'m: at least 900 m2',rows[-1][2],'no pixel',rows[-1][3],'| below',rows[-1][4],'no pixel',rows[-1][5],'| touched none',rows[-1][6],flush=True)
