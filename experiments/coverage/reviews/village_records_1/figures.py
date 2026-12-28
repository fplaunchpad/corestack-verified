import os
"""What the program says for the real villages of Chintamani: figures.py PROGRAM. Only sums and counts are printed."""
import json,sys,subprocess,tempfile,os
from collections import Counter,defaultdict
M=-10**12; RUN=sys.argv[1]; B=os.environ['REPO']+'/native/build/pipelines/'
def ask(kind,args,one,two,lf=False,ls=False):
    def tab(l,c): return [0] if l is None else [1,len(l)]+[n for x in l for n in ([x[0],len(x)-1,*x[1:]] if c else x)]
    q=[kind,*args,*[0]*(4-len(args)),*tab(one,lf),*tab(two,ls)]
    with tempfile.TemporaryDirectory() as t:
        open(t+'/i','w').write(' '.join(map(str,q))+'\n'); subprocess.run([RUN,t+'/i',t+'/o'],check=True,capture_output=True); return list(map(int,open(t+'/o').read().split()))
P=[g['properties'] for g in json.load(open(B+'C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']]
TOWN=803231
rows=[[p['vill_ID'],1] for p in P]
# x: an index in millionths made from ADI_2019 (0 to 16, 0 where the layer has none) is MADE UP as x = ADI/16. a: MADE UP as 1 per household.
def rec(blank0): return [[p['vill_ID'],p['No_HH'],(M if blank0 and p['ADI_2019']==0 else p['ADI_2019']*62500),p['TOT_P'],M] for p in P if p['vill_ID']>0]
print('polygons',len(P),'number 0:',sum(p['vill_ID']==0 for p in P),'records of the town',sum(p['vill_ID']==TOWN for p in P))
town=sorted((p['TOT_P'] for p in P if p['vill_ID']==TOWN),reverse=True); print('town: largest record',town[0],'sum of the other',sum(town[1:]))
true={p['vill_ID']:p['TOT_P'] for p in P if p['vill_ID']>0 and p['vill_ID']!=TOWN}; print('people outside the town',sum(true.values()),'in the town',town[0],'share',round(town[0]/(town[0]+sum(true.values())),3))
r=ask(3,[1],[[p['vill_ID']] for p in P],[[p['vill_ID'],p['TOT_P']] for p in P if p['vill_ID']>0],ls=True); print('section 3, population: ',r[:11]); c=Counter((r[11+3*i],r[13+3*i]) for i in range(len(P))); print('   (state, reason) of the rows:',dict(c))
for b in (False,True):
    for w in (0,1): print('section 6 once skip',('blank 0' if b else '0 kept'),('people' if w else 'equal'),ask(6,[0,1,w],rows,rec(b)))
print('unmatched rows are places: strict',ask(6,[0,0,1],rows,rec(True)))
# watersheds
F=json.load(open(B+'B/drought.chik_ballapur_chintamani_drought.json'))['features']; print('watershed layer fields',[k for k in F[0]['properties']][:12],len(F))
