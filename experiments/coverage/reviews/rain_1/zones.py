"""zones.py: random outlines given to the program as it is and to a changed one, until they answer differently."""
from witness import *; import random, inspect
a=Program(BASE)
def ring(r,n): return [(r.randint(0,12),r.randint(0,12)) for _ in range(n)]
for name in ('J1','J4','J19','J3'):
    b=Program(O/'work'/name/'onset'); r=random.Random(3); found=None
    for k in range(6000):
        o=[[ring(r,r.choice([3,4,5])) for _ in range(r.choice([1,1,4]) if name=='J3' else 1)] for _ in range(r.choice([1,2,3]))]
        c=r.randint(2,10); y=r.randint(1,12); B=[[0,0,c,y,10],[c,0,12,r.randint(1,12),20]]
        f=zone(o,1,1,B,1); x,z=a(f),b(f)
        if x!=z: found=(k,o,B,'right',x,'changed',z); break
    print(name,found or ('none in',k+1,'last answer',x),flush=True)
