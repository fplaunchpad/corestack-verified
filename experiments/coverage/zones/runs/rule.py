"""The two rules, in exact fractions and 60 digits. Used to compute the examples."""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext, ROUND_FLOOR
from math import floor, isqrt
import datetime
getcontext().prec=60
PI=D('3.14159265358979323846264338327950288419716939937510582097494')
def fr(x): return x if isinstance(x,F) else F(str(x))
def half_up(x): return floor(x+F(1,2)) if isinstance(x,F) else int((x+D('0.5')).to_integral_value(ROUND_FLOOR))
def d(x): return D(x.numerator)/D(x.denominator)
def sincos(x):
    s=t=x; n=1
    c=u=D(1)
    for n in range(1,40): u=-u*x*x/((2*n-1)*(2*n)); c+=u; t=-t*x*x/((2*n)*(2*n+1)); s+=t
    return s,c
def scale(lat):                       # whole mm for a degree east and north
    p=d(fr(lat))*PI/180; s,c=sincos(p); a=D(6378137000); f=1/D('298.257223563'); e=f*(2-f); w=1-e*s*s
    return half_up(PI/180*a*c/w.sqrt()), half_up(PI/180*a*(1-e)/(w*w.sqrt()))
def ring(r):
    A=X=Y=F(0); r=[(fr(x),fr(y)) for x,y in r]
    for (x,y),(u,v) in zip(r,r[1:]+r[:1]): c=x*v-u*y; A+=c; X+=(x+u)*c; Y+=(y+v)*c
    s=1 if A>=0 else -1
    return A*s,X*s,Y*s
def shape_centre(parts):              # parts: list of lists of rings
    A=X=Y=F(0)
    for p in parts:
        for i,r in enumerate(p):
            a,x,y=ring(r); s=-1 if i else 1; A+=s*a; X+=s*x; Y+=s*y
    if A<=0: return None
    return (X/(3*A),Y/(3*A),A/2)
def nano(x): return F(half_up(x*10**9),10**9)
def shape_area(parts):
    c=shape_centre(parts)
    if not c: return None
    kx,ky=scale(nano(c[1])); return half_up(c[2]*kx*ky/100)
def radius(cm2,mode='none'):          # mm
    A=D(cm2)/D(10**8); s=1/(1+(-50*(A-D('0.2'))).exp()); L=(A+D('0.05')).ln()
    small=(1-s)*(D('126.84')*L+D('383.57')); large=s*(140*L+500)
    if mode=='second': return half_up((small+half_up(large))*1000)
    if mode=='whole': return 1000*half_up(small+large)
    return half_up((small+large)*1000)
def zone_area(R): return half_up(PI*R*R/D(10**8))      # hundredths of a hectare
def stored(text):
    try: v=half_up(F(str(text).strip())*10**8)
    except Exception: return None
    return v if v>0 else None
def bodies(maps,inside,areas,x0,y0,dx,dy,years='all',gap='ignore',join=8,least=1):
    n=len(maps); H=len(inside); Wd=len(inside[0]) if H else 0
    use=maps if years=='all' or n==1 else maps[:-1]
    def water(r,c):
        v=[m[r][c] for m in use]
        if not inside[r][c] or (gap=='strict' and any(not 1<=x<=13 for x in v)): return False
        return any(2<=x<=4 for x in v)
    seen={}; out=[]
    for r in range(H):
        for c in range(Wd):
            if (r,c) in seen or not water(r,c): continue
            st=[(r,c)]; seen[r,c]=1; px=[]
            while st:
                p,q=st.pop(); px.append((p,q))
                for i in (-1,0,1):
                    for j in (-1,0,1):
                        if (i or j) and (join==8 or not(i and j)) and 0<=p+i<H and 0<=q+j<Wd and (p+i,q+j) not in seen and water(p+i,q+j): seen[p+i,q+j]=1; st.append((p+i,q+j))
            if len(px)<least: continue
            X=fr(x0)+fr(dx)*F(sum(2*q+1 for _,q in px),2*len(px)); Y=fr(y0)-fr(dy)*F(sum(2*p+1 for p,_ in px),2*len(px))
            out.append(dict(pixels=sorted(px),n=len(px),area=sum(areas[p] for p,_ in px),centre=(nano(X),nano(Y))))
    return out
def in_zone(pt,centre,R):
    kx,ky=scale(centre[1]); return ((fr(pt[0])-centre[0])*kx)**2+((fr(pt[1])-centre[1])*ky)**2<=R*R
def window(start,end,part='accept'):
    if start>end: return None
    y=lambda t:t.year if t.month>=7 else t.year-1
    a,b=y(start),y(end)
    if part=='refuse' and (start.month,start.day)!=(7,1) or part=='refuse' and (end.month,end.day)!=(6,30): return None
    if part=='whole':
        if (start.month,start.day)!=(7,1): a+=1
        if (end.month,end.day)!=(6,30): b-=1
        if a>b: return None
    return a,b
# ---- rule 2
def root(q): n=isqrt(floor(4*q)); return (n+1)//2          # nearest whole number to the root of q
def P(p,k,o): return ((fr(p[0])-o[0])*k[0],(fr(p[1])-o[1])*k[1])
def pt_seg(p,a,b):
    ux,uy=b[0]-a[0],b[1]-a[1]; L=ux*ux+uy*uy; t=F(0) if L==0 else min(F(1),max(F(0),((p[0]-a[0])*ux+(p[1]-a[1])*uy)/L))
    return (p[0]-a[0]-t*ux)**2+(p[1]-a[1]-t*uy)**2
def orient(a,b,c): v=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]); return (v>0)-(v<0)
def seg_seg(a,b,c,e):
    if orient(a,b,c)*orient(a,b,e)<0 and orient(c,e,a)*orient(c,e,b)<0: return F(0)
    return min(pt_seg(a,c,e),pt_seg(b,c,e),pt_seg(c,a,b),pt_seg(e,a,b))
def edges(parts): return [(r[i],r[(i+1)%len(r)]) for p in parts for r in p for i in range(len(r))]
def inside(p,parts):
    for part in parts:
        n=0
        for r in part:
            for i in range(len(r)):
                a,b=r[i],r[(i+1)%len(r)]
                if pt_seg(p,a,b)==0: return True
                if (a[1]>p[1])!=(b[1]>p[1]) and (b[0]-a[0])*(p[1]-a[1])/(b[1]-a[1])+a[0]>p[0]: n+=1
        if n%2: return True
    return False
def plane(parts,k,o): return [[[P(q,k,o) for q in r] for r in p] for p in parts]
def dist2_line(parts,line,o):        # body and line of parts, mm^2
    k=scale(o[1]); B=plane(parts,k,o); best=None
    for l in line:
        l=[P(q,k,o) for q in l]
        if inside(l[0],B): return F(0)
        for a,b in zip(l,l[1:]) if len(l)>1 else [(l[0],l[0])]:
            for c,e in edges(B):
                v=seg_seg(a,b,c,e); best=v if best is None or v<best else best
    return best
def dist2_point(pt,parts):
    o=(fr(pt[0]),fr(pt[1])); k=scale(o[1]); B=plane(parts,k,o); z=(F(0),F(0))
    return F(0) if inside(z,B) else min(pt_seg(z,a,b) for a,b in edges(B))
def kind(parts,rivers,canals,limit=500,pick='nearest',unnamed='accept'):
    if rivers is None and canals is None: return ('unknown',None)
    c=shape_centre(parts); o=(nano(c[0]),nano(c[1])); 
    for name,l in (('river',rivers),('canal',canals)):
        hit=[(dist2_line(parts,x['line'],o),i) for i,x in enumerate(l or []) if unnamed!='skip' or x['name'] is not None]
        hit=[h for h in hit if h[0]<=(limit*1000)**2]
        if hit:
            i=min(hit)[1] if pick=='nearest' else min(h[1] for h in hit); return (name,i)
    return ('individual',None)
def wettest(k,kr,krz,years,mode='lead'):
    if mode=='sum':
        v=[(a+b+c) if min(a,b,c)>=0 else -1 for a,b,c in zip(k,kr,krz)]; g=[('sum',v)]
    else: g=[('krz',krz),('kr',kr),('k',k)]
    for n,v in g:
        if v and max(v)>0: i=v.index(max(v)); return n,max(v),years[i]
    return None
def farthest(parts,which='all'):
    c=shape_centre(parts); o=(nano(c[0]),nano(c[1])); k=scale(o[1]); best=None
    for p in parts if which=='all' else parts[:1]:
        for q in p[0]:
            x,y=P(q,k,o); v=x*x+y*y
            if best is None or v>best[0]: best=(v,q)
    return best[1],root(best[0])
def nearest_water(pt,water,x0,y0,dx,dy,limit=1500):
    x,y=fr(pt[0]),fr(pt[1]); x0,y0,dx,dy=map(fr,(x0,y0,dx,dy)); c=floor((x-x0)/dx); r=floor((y0-y)/dy); H=len(water);W=len(water[0])
    if 0<=r<H and 0<=c<W and water[r][c]: return ('here',(x,y),0)
    k=scale(y); best=None
    for i in range(H):
        for j in range(W):
            if water[i][j]:
                q=(x0+dx*(2*j+1)/2,y0-dy*(2*i+1)/2); v=((q[0]-x)*k[0])**2+((q[1]-y)*k[1])**2
                if v<=(limit*1000)**2 and (best is None or v<best[0]): best=(v,q,(i,j))
    return ('none',None,-1) if best is None else ('near',best[1],root(best[0]),best[2])
