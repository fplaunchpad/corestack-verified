"""run_changes.py BASE [ids...]: BASE has native/ with a finished build. Makes each change on a copy, checks the proofs, and runs each test apart.
Writes results.jsonl beside it."""
import sys,os,shutil,subprocess,json,pathlib,re
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from changes import C,D
HERE=pathlib.Path(__file__).resolve().parent; BASE=pathlib.Path(sys.argv[1]).resolve()/'native'; PY='/opt/homebrew/bin/python3'
VOX=os.environ['VOX']; order=(BASE/'farm_water/order.txt').read_text().split()
contract=re.search(r"contract\.ml <<'END'\n(.*?)\nEND\n",(BASE/'farm_water/build.sh').read_text(),re.S)[1]+'\n'
env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',FIRST='1')
def sh(cmd,cwd): return subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True,stdin=subprocess.DEVNULL)
def one(id,title,edits,keep=False):
    w=HERE/'work'/id; shutil.rmtree(w,ignore_errors=True); (w/'native/build').mkdir(parents=True)
    shutil.copytree(BASE/'areas',w/'native/areas'); shutil.copytree(BASE/'farm_water',w/'native/farm_water'); shutil.copytree(BASE/'build/farm_water',w/'native/build/farm_water')
    out=w/'native/build/farm_water'; hit=set()
    for f,a,b in edits:
        p=w/f'native/farm_water/{f}.ml'; s=p.read_text(); assert a in s,(id,f,a); p.write_text(s.replace(a,b)); shutil.copy(p,out); hit.add(f)
    (out/'contract.ml').write_text(contract)
    r=dict(id=id,title=title)
    vox=[VOX,'-extension','refinement_types','-extension','small_numbers']; strict='-O3 -w +228-222 -warn-error +228'.split()
    own=[m for m in order if '/' not in m]; first=min([own.index(f) for f in hit if f in own],default=len(own))
    for m in own[first:]+['contract']:
        p=sh(vox+strict+['-c',m+'.ml'],out)
        if p.returncode:
            r.update(found='proofs',where=m,said=p.stderr[-900:]); break
    else:
        k=sh([PY,'-I',str(w/'native/farm_water/marks.py')]+[m+'.ml' for m in own]+['contract.ml','--','real_spec.ml','walk_spec.ml','maps_spec.ml'],out)
        p=sh(vox+strict+[m.split('/')[-1]+'.cmx' for m in order]+['run.ml','-o','farm_water'],out)
        if p.returncode or k.returncode: r.update(found='proofs',where='run/marks',said=(p.stderr+k.stdout+k.stderr)[-900:])
        else:
            t={}
            for n in ('examples','effects','runner_test'):
                q=sh([PY,'-I',str(w/f'native/farm_water/{n}.py'),str(out/'farm_water')],w); t[n]=q.returncode; r[n]=(q.stdout+q.stderr)[-400:]
            q=sh([PY,str(HERE/'oracle.py'),str(out/'farm_water')],w); t['oracle']=q.returncode; r['oracle']=q.stdout[-1500:]
            r.update(tests=t,found=[n for n in ('examples','effects','runner_test') if t[n]] or 'nothing')
    if not keep: shutil.rmtree(w)
    with open(HERE/'results.jsonl','a') as f: f.write(json.dumps(r)+'\n')
    print(id,r['found'],r.get('where',''),r.get('tests',''),title,flush=True); return r
jobs=[(i,t,e) for i,t,e in C]+[(i+'a',t,a) for i,t,a,b,l in D]+[(i+'b',t,a+b+l) for i,t,a,b,l in D]
pick=sys.argv[2:]
if pick: jobs=[j for j in jobs if j[0] in pick]
with ThreadPoolExecutor(2) as ex: res=list(ex.map(lambda j:one(*j),jobs))
