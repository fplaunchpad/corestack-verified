from rule import *; import sys; sys.path.insert(0,'.')
from rule import inside as ins
x0,y0,s,b=F(78),F('13.5'),F('0.0001'),F('0.0003'); so=[[1,5]];ca=[[9,100]]; so2=[[1,-1]]
def fine(px,m):
    v=[]
    for r,c in px:
        X=x0+s*F(2*c+1,2);Y=y0-s*F(2*r+1,2); C=floor((X-x0)/b);R=floor((y0-Y)/b)
        if 0<=R<1 and 0<=C<2 and m[R][C]>=0: v.append(m[R][C])
    return max(v,default=-1)
def coarse(px,m):
    v=[]
    for C in (0,1):
        X=x0+b*F(2*C+1,2);Y=y0-b/2
        if any(floor((X-x0)/s)==c and floor((y0-Y)/s)==r for r,c in px) and m[0][C]>=0: v.append(m[0][C])
    return max(v,default=-1)
fits=lambda n,c: None if n<1 or c<0 else 9*2**(n-1)<=c
for px,m in (([(0,2)],so),([(0,2),(0,3)],so),([(0,4)],so2)): n,c=fine(px,m),fine(px,ca); print(px,n,c,fits(n,c),'coarse',coarse(px,m),coarse(px,ca))
def layer(bs,mode):
    w=[wettest(*x,['17-18','18-19','19-20']) for x in bs]; w=[x for x in w if x]
    if not w: return None
    if mode=='top': m=max(x[1] for x in w); return next(x[2] for x in w if x[1]==m)
    c={}
    for x in w: c[x[2]]=c.get(x[2],0)+1
    return min(k for k in c if c[k]==max(c.values()))
bs=[([10000,9000,10000],[5000,8000,8000],[0,0,0]),([3000,0,0],[0]*3,[0]*3),([2000,1000,0],[0]*3,[0]*3)]; print(layer(bs,'top'),layer(bs,'votes'),layer([([0]*3,)*3],'top'))
k=scale('13.49975'); print('30 m?',root((F('0.0002')*k[0])**2+(F('0.0002')*k[1])**2))
P_=PI
for a in (1,970000,10**7,614*10**8,615*10**8,10**15): R=radius(a); print('beyond',a,P_*R*R/100<a)
