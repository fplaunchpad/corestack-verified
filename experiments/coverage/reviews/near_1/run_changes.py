"""run_changes.py [numbers]: applies each change to a fresh copy of base, compiles from the first changed file on, links, and compares."""
import sys,os,shutil,subprocess,pathlib,random
from concurrent.futures import ThreadPoolExecutor
from patches import P
O=pathlib.Path(__file__).resolve().parent; B=O/'base/native'; NEAR=B/'near'
sys.path.insert(0,str(NEAR)); from made import Made
order=[l for l in (NEAR/'order.txt').read_text().split()]
ours=[m for m in order if '/' not in m]
base=[m.split('/')[-1]+'.cmx' for m in order]
VOXC=str(B/'areas/voxc'); W=O/'work'
R=random.Random(4711); M=Made(R)
Qs=''.join(' '.join(map(str,M.one()))+'\n' for _ in range(20000))
(O/'questions.txt').write_text(Qs)
subprocess.run([B/'build/near/near',O/'questions.txt',O/'answers.txt'],check=True,capture_output=True)
want=(O/'answers.txt').read_text().split('\n'); qs=Qs.split('\n')
def one(c):
    n,where,what,edits=c; d=W/str(n)
    shutil.rmtree(d,ignore_errors=True); shutil.copytree(B/'build/near',d)
    for f in ('run.ml',): shutil.copy(NEAR/f,d/f)
    for f,a,b in edits:
        t=(d/f).read_text()
        if t.count(a)!=1: return n,f'PATCH {f} {t.count(a)}',''
        (d/f).write_text(t.replace(a,b))
    ch=[f[:-3] for f,_,_ in edits]; idx=[ours.index(x) for x in ch if x in ours]
    for m in ours[min(idx):] if idx else []:
        r=subprocess.run([VOXC,'-O3','-w','+228-222','-warn-error','+228','-c',m+'.ml'],cwd=d,capture_output=True,text=True)
        if r.returncode: return n,'no',m+': '+' '.join((r.stderr).split())[:260]
    for x in ('run','edges'):
        r=subprocess.run([VOXC,'-O3',*base,x+'.ml','-o',{'run':'near'}.get(x,x)],cwd=d,capture_output=True,text=True)
        if r.returncode: return n,'no link',x+r.stderr[:300]
    e=subprocess.run(['./edges'],cwd=d,capture_output=True,text=True)
    r=subprocess.run(['./near',O/'questions.txt','out'],cwd=d,capture_output=True,text=True)
    got=(d/'out').read_text().split('\n') if (d/'out').exists() else []
    diff=[(q,a,b) for q,a,b in zip(qs,want,got) if a!=b]
    s=f'edges {e.stdout.strip()[-20:]!r}; exit {r.returncode}; lines {len(got)}/{len(want)}; differ {len(diff)}'
    if diff: q,a,b=min(diff,key=lambda t:len(t[0])); s+=f' e.g. IN {q!r} RIGHT {a!r} GOT {b!r}'
    return n,'yes',s
if __name__=='__main__':
    want_n=set(map(int,sys.argv[1:]))
    with ThreadPoolExecutor(3) as ex:
        for n,c,s in ex.map(one,[c for c in P if not want_n or c[0] in want_n]): print(n,c,s,sep='\t',flush=True)
