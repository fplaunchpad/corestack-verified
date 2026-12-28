import os
from real import *
B=os.environ['REPO']+'/native/build/pipelines/'
F=[f for f in json.load(open(B+'C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features'] if f['geometry']]
V=[outline(f['geometry']) for f in F]; e,_=pixels(V,0); l,_=pixels(V,1); n=[f['properties'].get('vill_name') for f in F]
print('fewer with last, mark 0:',sorted((len(b[1]),len(a[1]),n[i]) for i,(a,b) in enumerate(zip(e,l)) if b[0]==0 and len(b[1])<len(a[1]))[:12])
print('mark 1 with last, mark 0 with each:',sum(a[0]==0 and b[0]==1 for a,b in zip(e,l)))
# figures: a gap taken as a value; half of a group; exactly half
print('VCI 45 at 24 pixels, one of -9999 given as a value:',ask([3,1,0,1,1,25]+[1,1,1,45]*24+[1,1,1,-9999])[0],' as missing:',ask([3,1,0,1,1,25]+[1,1,1,45]*24+[1,1,0,0])[0])
print('ET 200 (0.1 mm), PET 400, one ET pixel with the fill 32766; MAI:',ask([3,2,0,100,1,25]+[1,1,1,200,1,400]*24+[1,1,1,32766,1,400])[0])
print('stored int16:',ask([4,0,0,1,0,0,1,1,1,-8919,25])[0])
print('onset day 166 and 201 with the same weight:',ask([3,3,0,1,1,2, 1,12,1,166, 1,12,1,201])[0],' 11 and 13:',ask([3,3,0,1,1,2, 1,11,1,166, 1,13,1,201])[0])
print('2 of 25 cropland pixels with VCI 62, 23 missing:',ask([3,1,1,1,1,25]+[1,1,1,62]*2+[1,1,0,0]*23)[0])
print('PET 0 over a group with ET:',ask([3,2,0,100,1,2,1,1,1,5,1,0,1,1,1,5,1,0])[0])
# a map: a tile that is there but holds only the gap is not missing
print('tile of gaps:',ask([6,1,1,2,0,0,-9999,2,1,1,1,0,0,1,1,1,-9999])[0])
