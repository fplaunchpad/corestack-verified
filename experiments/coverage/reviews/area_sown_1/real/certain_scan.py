"""Weeks that the drought program marks certain although a small part of the land was compared, on inputs of drought/test.py."""
import sys,random,tempfile,collections; sys.path.insert(0,'base/native/source/drought'); sys.argv=['x']
import numpy as np, test as T
from pathlib import Path
s=collections.Counter(); ex=None
for seed in range(1,260):
    rnd=random.Random(seed); g=np.random.default_rng(seed); made=[]
    for _ in range(4): t=T.world(rnd,g); made.append(t); rnd.random()<.5 and T.spoil(rnd,t)
    with tempfile.TemporaryDirectory(dir=T.OUT) as f: got=T.cases([T.files(t) for t in made],[T.record(t['r'],t['days']) for t in made],Path(f),str(T.OUT/'run'))
    for o in got:
        if 'refused' in o or not o.get('ok'): continue
        for (a,u,c,l),d,m in zip(o['compared'],o['drought'],o['certain']):
            if 0<c<l*.1:
                s['seasons under 10% compared']+=1
                for x,y in zip(d['labels'],m[1]):
                    s[f'class {x} '+('certain' if y else 'open')]+=1
                    if x==3 and y and (ex is None or c/l<ex[2]/ex[3]): ex=(a,u,c,l,seed)
print(dict(s),'smallest share with a certain severe week (8x sown, 8x usual, common, all, seed):',ex)
