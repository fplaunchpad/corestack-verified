import changes as X; B=X.B
for n in ('B7','B8','B9','B10','B11','B12'):
    n,c=next(p for p in X.BOTH.items() if p[0].split()[0]==n); d=B.folder('TQ',n); ag=B.copied(d,B.altered(n,c)); i=ag.index('chain_index')
    e=B.compiled(d,ag[:i],'-smt-assume-verified') or B.compiled(d,ag[i:]); print(n,str(e)[:140],flush=True); B.shutil.rmtree(d)
