import pathlib; ROOT=pathlib.Path(__file__).resolve().parents[4]
"""Steps 4 and 5 of find_closest_water_pixel on small maps, as Earth Engine's documentation describes them. A stand-in, not Earth Engine."""
import numpy as np; from scipy import ndimage as N
def old(w,p):
    d=np.hypot(*np.meshgrid(np.arange(w.shape[0])-p[0],np.arange(w.shape[1])-p[1],indexing='ij')); m=d[w].min()
    k=w&(abs(d-m)<=.1); l,n=N.label(k,np.ones((3,3))); return [tuple(float(v) for v in c) for c in N.center_of_mass(k,l,range(1,n+1))],m
def mk(c): 
    w=np.zeros((9,9),bool)
    for x in c: w[x]=True
    return w
for n,c in (('one',[(4,6)]),('two at a corner',[(3,4),(4,5)]),('all round',[(3,4),(4,5),(5,4),(4,3)]),('a pond round an islet',[(i,j) for i in range(3,6) for j in range(3,6) if (i,j)!=(4,4)])):
    w=mk(c); r,m=old(w,(4,4)); print(n,r,'smallest distance',m,'is water',[bool(w[tuple(int(round(v)) for v in q)]) if all(v==int(v) for v in q) else 'between pixels' for q in r])
z=np.load(ROOT/'native/build/zones/maps.npz'); L=z['L'][-1]; ins=z['ins']; w=(L>=2)&(L<=4); rng=np.random.default_rng(1); rr,cc=np.nonzero(ins&~w); far=n=merged=0; mx=0
for i in rng.integers(0,len(rr),4000):
    r,c=rr[i],cc[i]; a,e=max(r-151,0),max(c-155,0); s=w[a:r+152,e:c+156]
    if not s.any(): continue
    q,_=old(s,(r-a,c-e)); q=q[0]; n+=1
    y,x=int(round(q[0])),int(round(q[1])); k=not s[y,x]; merged+=k
    d=np.hypot((np.argwhere(s)-[r-a,c-e])[:,0]*9.938,(np.argwhere(s)-[r-a,c-e])[:,1]*9.7255); g=np.hypot((q[0]-(r-a))*9.938,(q[1]-(c-e))*9.7255); far+=abs(g-d.min())>.5; mx=max(mx,abs(g-d.min()))
print('land points of 2025',n,'answer is not on a water pixel',merged,'distance off by more than 0.5 m',far,'most',mx)
