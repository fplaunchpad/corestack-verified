import os
# further numbers of section 6, own computation
import math,json,sys,random
from shapely.geometry import shape,box,Polygon,Point
from shapely import affinity
a=6378137;e2=0.00669437999014
def deg(lat): t=math.radians(lat);n=a/math.sqrt(1-e2*math.sin(t)**2);return math.radians(1)*n*math.cos(t),math.radians(1)*n*(1-e2)/(1-e2*math.sin(t)**2)
for lat in (13.4,31): kx,ky=deg(lat);d=10/111319.49079327358;print('pixel area',lat,round(kx*d*ky*d,2))
sys.argv=['x']; R=os.environ['REPO']+'/experiments/coverage/images/runs/3/'
random.seed(7); src=open(R+'facts_7.py').read(); ns={'__file__':R+'facts_7.py'}; exec(src[:src.index("if 'ask'")],ns)
rows=[]
for ha,j in ((250,0),(500,1),(1000,2)):
    tn=[];ar=[]
    for s in ns['SHAPES'][20*j:20*j+20]:
        g=Polygon(s).buffer(0);x0,y0,x1,y1=g.bounds;n=0
        for i in range(int(x0*100)-1,int(x1*100)+2):
            for k in range(int(y0*100)-1,int(y1*100)+2):
                n+=g.intersection(box(i/100,k/100,(i+1)/100,(k+1)/100)).area>1e-12
        tn.append(n);ar.append(g.area/1e-4)
    print(ha,'ha: area in pixels %.1f-%.1f'%(min(ar),max(ar)),'touched (n of the rule with parts)',min(tn),'to',max(tn))
# plantation of 1 ha: how many 30 m pixels it touches, how many are whole
def cnt(g):
    x0,y0,x1,y1=[int(math.floor(v/30)) for v in g.bounds];t=w=0
    for i in range(x0,x1+1):
        for k in range(y0,y1+1):
            c=box(30*i,30*k,30*i+30,30*k+30);A=g.intersection(c).area;t+=A>1e-6;w+=A>900-1e-6
    return t,w
r=random.Random(1)
for nm,base in (('square',box(0,0,100,100)),('90 by 111',box(0,0,90,111.11)),('circle',Point(0,0).buffer(56.42,64)),('50 by 200',box(0,0,50,200))):
    L=[cnt(affinity.translate(affinity.rotate(base,r.random()*90),r.random()*30,r.random()*30)) for _ in range(3000)]
    print(nm,'touches',min(t for t,_ in L),'to',max(t for t,_ in L),'whole',min(w for _,w in L),'to',max(w for _,w in L))
print('aligned 90 by 111',cnt(box(0,0,90,111.11)))
F=json.load(open(R+'found.json')); got=F['149 the project']['answer']; k=[int(got[f'{q}m_pixel_count']) for q in range(100,1501,50)]; print('project counts',k)
