"""Likely inputs whose answer follows the rule and misleads. REAL: the map of Chintamani. MADE UP: said so."""
import os
import json,subprocess,collections,pathlib
H=pathlib.Path(__file__).parent; M=-10**12
def ask(*q):
    (H/'f.in').write_text(''.join(' '.join(map(str,l))+'\n' for l in q)); subprocess.run([H/'prog0',H/'f.in',H/'f.out'],check=True,capture_output=True); return [[int(v) for v in l.split()] for l in (H/'f.out').read_text().splitlines()]
D=[f['properties'] for f in json.load(open(os.environ['REPO']+'/native/build/pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']]
rec=[p for p in D if p['vill_ID']]; keys=[p['vill_ID'] for p in D]
print('REAL map, its own table as records, TOT_P as the one field')
a=ask([3,1,0,0,0,1,len(D),*keys,1,len(rec),*(v for p in rec for v in(p['vill_ID'],1,p['TOT_P']))])[0]; print(' 3: rows, no number, matched, coverage; villages, matched, coverage; unused',a[1:11])
print(' the 68 as records of a village they were given, but their numbers taken as they stand: TOT_P 0 in',sum(p['TOT_P']==0 for p in D if not p['vill_ID']),'and No_HH, block_cen, dist_cen, state_cen 0 in',sum(p['No_HH']==p['block_cen']==p['dist_cen']==p['state_cen']==0 for p in D if not p['vill_ID']))
for rep in(0,1):
    r=ask([6,rep,1,1,0,1,len(D),*(v for k in keys for v in(k,7)),1,len(rec),*(v for p in rec for v in(p['vill_ID'],p['TOT_P'],round(1e6*p['P_LIT']/p['TOT_P']),p['TOT_P'],M))])[0]; print(' 6, a = people, x = share that can read (REAL), repeat',['once','each'][rep],r[1:])
seen={};[seen.setdefault(p['vill_ID'],p) for p in rec]; S=list(seen.values()); print(' right: people',sum(p['TOT_P'] for p in S),'readers',round(1e6*sum(p['P_LIT'] for p in S)/sum(p['TOT_P'] for p in S)))
print('MADE UP: two villages, the second with ten blanks, quiet 1 as in the code, then quiet 0')
r=ask([4,1,0,0,0,1,2,1,2,1,2,1,*[10]*10,2,*[M]*10],[4,0,0,0,0,1,2,1,2,1,2,1,*[10]*10,2,*[M]*10]); print(r)
print(' all animals of quiet 1 into section 6: animals, k of n',ask([6,0,1,0,0,1,2,1,7,2,7,1,2,1,r[0][15],M,M,M,2,r[0][32],M,M,M])[0])
print('MADE UP: a column of 5 blanks, lo 0',ask([51,1,0,0,0,1,5,*[0]*10,0])[0],' and names, all "No data"',ask([52,0,0,0,0,1,1,1,1,97,1,2,1,7,*map(ord,'No data'),0,0])[0])
