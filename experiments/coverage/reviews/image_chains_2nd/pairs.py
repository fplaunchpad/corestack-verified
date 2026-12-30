"""20 pairs of names.txt by chance, worked out again from the order.txt files. pairs.py COPY"""
import sys,random,pathlib,re
N=pathlib.Path(sys.argv[1])/'native'; T=(N/'image_chains/names.txt').read_text()
told={}
for a,b,c in re.findall(r'^  (\S+) \+ (\S+): (.*)$',T,re.M): told[a,b]=set(c.split(', '))
F={}
for o in N.glob('**/order.txt'):
    k=str(o.parent.relative_to(N)); 
    if k.startswith('build'): continue
    d={}
    for l in o.read_text().split():
        l=l.replace('native/','',1) if l.startswith('native/') else l; l=l[:-3] if l.endswith('.ml') else l
        if l.startswith('vox/'): continue
        p=N/(l+'.ml') if '/' in l else o.parent/(l+'.ml')
        if p.exists(): d[p.stem.lower()]=p.read_bytes()
    F[k]=d
print(len(F),'lists here;',len(told),'pairs told; folders told but not here:',sorted({x for p in told for x in p}-set(F)))
R=random.Random(11); K=sorted(F); P=[(a,b) for i,a in enumerate(K) for b in K[i+1:]]; bad=0
for a,b in R.sample(P,20):
    mine={n for n in F[a].keys()&F[b].keys() if F[a][n]!=F[b][n]}; t=told.get((a,b),told.get((b,a),set())); bad+=mine!=t; print(a,b,len(mine),'ok' if mine==t else ('DIFFERS',mine^t))
print('all pairs that differ:',sum({n for n in F[a].keys()&F[b].keys() if F[a][n]!=F[b][n]}!=told.get((a,b),told.get((b,a),set())) for a,b in P))
