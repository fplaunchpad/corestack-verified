# Sampling: entries grouped by area (areas in alphabetical order), shuffled within area,
# then a systematic draw with one random start, step 351/40. Every entry has probability 40/351
# and each area gets its proportional share to within one.
import collections, json, pathlib, random
L=json.load(open(pathlib.Path(__file__).with_name('catalogue.json')))
r=random.Random(20261224)
g=collections.defaultdict(list)
for e in L: g[e['area']].append(e['id'])
o=[]
for a in sorted(g):
    x=sorted(g[a]); r.shuffle(x); o+=x
step=len(o)/40; s=r.random()*step
S=[o[int(s+i*step)] for i in range(40)]
files=sorted({(x.rsplit(':',1)[0] if isinstance(x,str) else x.get('path') or x.get('file')) for e in L for x in e['sites']})
F=r.sample(files,5)
print(len(set(S)),len(files)); print(F)
B={e['id']:e for e in L}
for i in S: print(i,'|',B[i]['area'],'|',B[i]['part'],'|',B[i]['name'],'|',B[i]['sites'])
print(collections.Counter(e['part'] for e in L))
