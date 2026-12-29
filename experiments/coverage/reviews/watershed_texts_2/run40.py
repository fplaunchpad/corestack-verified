"""run40.py CHANGES.py OUT.csv [n ...]: each change in a copy of the compiled base; compiles from the changed file on, with proofs. Two at a time."""
import sys,os,re,shutil,subprocess,signal,time,csv,importlib.util,pathlib
from concurrent.futures import ThreadPoolExecutor
O=pathlib.Path(__file__).resolve().parent; B=O/'base/native'; src=B/'watershed_texts'
sp=importlib.util.spec_from_file_location('c',sys.argv[1]); m=importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
want=set(map(int,sys.argv[3:])); order=(src/'order.txt').read_text().split()
env=dict(os.environ,PATH='/opt/homebrew/bin:/usr/bin:/bin')
def group(cmd,cwd,limit):
    p=subprocess.Popen(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,start_new_session=True)
    try: t,_=p.communicate(timeout=limit); return p.returncode,t
    except subprocess.TimeoutExpired: os.killpg(p.pid,signal.SIGKILL); p.communicate(); return 124,'LIMIT'
def one(c):
    n,where,patch=c[:3]; w=O/f'w{n}'; shutil.rmtree(w,ignore_errors=True); (w/'native').mkdir(parents=True); os.symlink(__import__('os').environ['REPO']+'/.tools',w/'.tools')
    for d in ('areas','zones'): shutil.copytree(B/d,w/'native'/d,symlinks=True)
    out=w/'native/build/watershed_texts'; shutil.copytree(B/'build/watershed_texts',out,symlinks=True); shutil.copytree(src,w/'native/watershed_texts',symlinks=True)
    first=999
    for f,a,b in patch:
        p=out/f; t=p.read_text()
        if t.count(a)<1: shutil.rmtree(w); return n,where,'PATCH?',f+' '+a[:60]
        p.write_text(t.replace(a,b,1)); shutil.copy(p,w/'native/watershed_texts'/f)
        first=min([first]+[i for i,o in enumerate(order) if o==f[:-3]])
    voxc=w/'native/areas/voxc'; own=[o for o in order if '/' not in o]; res='compiles'; why=''
    t0=time.time()
    for o in order[first:]+['contract','words','letters','premises'] if first<999 else ['contract','words','letters','premises']:
        rc,t=group([voxc,'-O3','-w','+228-222','-warn-error','+228','-c',o+'.ml'],out,300)
        if rc: res='refused'; why=o+': '+' '.join(t.split())[:260]; break
    if res=='compiles':
        rc,t=group(['/opt/homebrew/bin/python3','-I','-B',w/'native/watershed_texts/marks.py',*[o+'.ml' for o in own],'contract.ml','words.ml','letters.ml','premises.ml','--','real_spec.ml','walk_spec.ml','maps_spec.ml','--','words.ml','letters.ml','--','numbers_spec.ml','plain.ml',*sorted(p.name for p in out.glob('*_plain.ml')),'--','text_spec.ml','text_laws.ml','whole_laws.ml','--','Question_spec.reply'],out,300)
        if rc: res='marks'; why=t[-300:]
    # a program without proofs, to see what a refused change would have done
    rc,t=group(['/bin/bash','-c',f'cd {out}; for m in {" ".join(o.split("/")[-1] for o in order[first:order.index("program")+1])}; do {voxc} -smt-assume-verified -O3 -w -a -c $m.ml || exit 1; done; {voxc} -smt-assume-verified -O3 -w -a {" ".join(o.split("/")[-1]+".cmx" for o in order[:order.index("program")+1])} run.ml -o prog'],out,300)
    if rc==0: (O/'progs').mkdir(exist_ok=True); shutil.copy(out/'prog',O/f'progs/{pathlib.Path(sys.argv[1]).stem}_{n}')
    else: why+=' || no program: '+' '.join(t.split())[:200]
    shutil.rmtree(w); return n,where,res,f'{time.time()-t0:.0f}s {why}'
todo=[c for c in m.C if not want or c[0] in want]
while os.getloadavg()[0]>11: time.sleep(20)
with ThreadPoolExecutor(2) as ex, open(sys.argv[2],'a') as h:
    for r in ex.map(one,todo): csv.writer(h).writerow(r); h.flush(); print(*r,flush=True)
