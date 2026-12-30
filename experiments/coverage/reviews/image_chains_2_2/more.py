import sys; K=sys.argv[1:]; sys.argv=['more.py']
import mut,shutil; b=mut.b
for k in K:
    n,c=('tag',[]) if k=='tag' else next((n,c) for n,c in mut.A.items() if n.split()[0]==k)
    d=b.folder('more',k); t=b.altered(n,c) if c else {}; again=b.copied(d,t); r=b.compiled(d,again) if c else None; shutil.copy('more_laws.ml',d); print(k,r,'| more_laws:',b.compiled(d,['more_laws']),flush=True); shutil.rmtree(d)
