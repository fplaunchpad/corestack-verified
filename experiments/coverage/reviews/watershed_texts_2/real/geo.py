import json,math,sys
sys.path.insert(0,sys.argv[1]); from ask import ask
from statistics import median
g=json.load(open(__import__('os').environ['REPO']+'/native/build/terrain-scout/published/cluster.json'))['features']
a,f=6378137.0,1/298.257223563; e2=f*(2-f)
def rings(o): return [[o['coordinates'],]] if 0 else ([o['coordinates']] if o['type']=='Polygon' else o['coordinates'])
def loc(ps,la0,lo0):
    s=math.sin(math.radians(la0)); w=1-e2*s*s; M=a*(1-e2)/w**1.5; N=a/math.sqrt(w); k=math.pi/180
    return [((x-lo0)*k*N*math.cos(math.radians(la0)),(y-la0)*k*M) for x,y,*_ in ps]
def A(p): return sum(p[i][0]*p[i+1][1]-p[i+1][0]*p[i][1] for i in range(len(p)-1))/2
def L(p): return sum(math.dist(p[i],p[i+1]) for i in range(len(p)-1))
def cen(p):
    s=A(p); return sum((p[i][0]+p[i+1][0])*(p[i][0]*p[i+1][1]-p[i+1][0]*p[i][1]) for i in range(len(p)-1))/6/s,sum((p[i][1]+p[i+1][1])*(p[i][0]*p[i+1][1]-p[i+1][0]*p[i][1]) for i in range(len(p)-1))/6/s
def dp(p,t):  # Douglas-Peucker on an open line
    if len(p)<3: return p
    (x1,y1),(x2,y2)=p[0],p[-1]; d=math.hypot(x2-x1,y2-y1)
    def ds(q): 
        if d==0: return math.dist(q,p[0])
        u=max(0,min(1,((q[0]-x1)*(x2-x1)+(q[1]-y1)*(y2-y1))/d/d)); return math.dist(q,(x1+u*(x2-x1),y1+u*(y2-y1)))
    i=max(range(1,len(p)-1),key=lambda j:ds(p[j])); return [p[0],p[-1]] if ds(p[i])<=t else dp(p[:i+1],t)[:-1]+dp(p[i:],t)
sys.setrecursionlimit(10000)
C=[];S=[];cs=[];q=[]
for x in g:
    P=max(rings(x['geometry']),key=lambda r:len(r[0])); r=P[0]; la,lo=sum(p[1] for p in r)/len(r),sum(p[0] for p in r)/len(r)
    parts=rings(x['geometry']); l=[loc(z[0],la,lo) for z in parts]; per=sum(map(L,l)); ar=sum(abs(A(z)) for z in l)-sum(abs(A(loc(h,la,lo))) for z in parts for h in z[1:])
    C.append(100*per/2/math.sqrt(math.pi*ar)); q.append(f'4 {round(per*1000)} 0 {round(ar*1e4)} 0')
    h=len(l[0])//2; m=[dp(z[:len(z)//2+1],30)[:-1]+dp(z[len(z)//2:],30) for z in l]; S.append(100*sum(map(L,m))/2/math.sqrt(math.pi*sum(abs(A(z)) for z in m)))
    z=[loc(p[0],13.4,78.05) for p in parts]; w=[abs(A(p)) for p in z]; c=[cen(p) for p in z]; cs.append((sum(w),sum(a*b[0] for a,b in zip(w,c))/sum(w),sum(a*b[1] for a,b in zip(w,c))/sum(w)))
print('median compactness',median(C),'simplified by 30 m',median(S),'program agrees',[int(v.split()[1]) for v in ask(sys.argv[1]+'/prog',q)]==[math.floor(c+.5) for c in C])
T=sum(c[0] for c in cs);X=sum(c[0]*c[1] for c in cs)/T;Y=sum(c[0]*c[2] for c in cs)/T
print('nearer to an axis',sum(round(math.degrees(math.atan2(c[1]-X,c[2]-Y))/45)%2==0 for c in cs))
