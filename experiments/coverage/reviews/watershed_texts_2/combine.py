"""One program with all changes of meaning.py that no test saw and that do not overlap, for runner_test.py."""
import csv,sys,importlib.util,pathlib
O=pathlib.Path(__file__).resolve().parent
def load(p): s=importlib.util.spec_from_file_location('c',O/p); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m.C
un={int(r[0]) for f in ('meaning.csv','meaning2.csv') if (O/f).exists() for r in csv.reader(open(O/f)) if r[2]=='NOT SEEN'}
T={}; used=[]; out=[]
for n,_,patch,name,line,right in load('meaning2.py'):
    if n not in un: continue
    N=dict(T); ok=True
    for f,a,b in patch:
        t=N.get(f) or (O/'base/native/watershed_texts'/f).read_text()
        if a not in t: ok=False; break
        N[f]=t.replace(a,b,1)
    if ok: T=N; used.append(n)
for f,t in T.items(): out.append((f,(O/'base/native/watershed_texts'/f).read_text(),t))
C=[(900,'all',out)]; USED=used
if __name__=='__main__': print(len(used),used,sorted(un-set(used)))
