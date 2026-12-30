"""both_written.py COPY: for each mistake of the kinds BOTH and HAND in breaks.py, without the proofs: does an answer written out in examples.py find it?"""
import sys,pathlib,shutil; sys.dont_write_bytecode=True; sys.path.insert(0,str(pathlib.Path(sys.argv[1]).resolve()/'native/report_chains'))
import breaks as b
from concurrent.futures import ThreadPoolExecutor
def one(w):
    k,n,c=w; d=b.folder('W'+k,n); again=b.copied(d,b.altered(n,c)); cut=b.ALL.index('text_laws'); r=b.compiled(d,[x for x in again if b.ALL.index(x)<cut]); v=(None,r) if r else b.written(d); shutil.rmtree(d); return k,n,v
with ThreadPoolExecutor(2) as p:
    bad=0; t=0
    for k,n,v in p.map(one,[(k,n,c) for k in('BOTH','HAND') for n,c in getattr(b,k).items()]):
        t+=1
        if v[0] is not True: bad+=1; print(k,n,v,flush=True)
    print(t,'mistakes,',bad,'not found by a written answer')
