import os
from real import *
B=os.environ['REPO']+'/native/build/pipelines/'
for f in ('B/drought.chik_ballapur_chintamani_drought.json','C/panchayat_boundaries.chik_ballapur_chintamani.json'):
    L=[outline(x['geometry']) for x in json.load(open(B+f))['features'] if x['geometry']]
    print(f,'longest side from west to east, m',max(abs(r[i][0]-r[i-1][0]) for o in L for p in o for r in p for i in range(len(r)))/1e15)
