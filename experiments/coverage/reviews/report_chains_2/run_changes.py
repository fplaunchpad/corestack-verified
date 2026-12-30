"""run_changes.py COPY [PART]: applies each change, compiles (and proves) from the first changed file on; ALL: builds without the laws and asks examples.py (written, then all),
effects.py, runner_test.py and against_reference.py, each with the changed model.py."""
import sys,os,re,shutil,subprocess,pathlib
from concurrent.futures import ThreadPoolExecutor
here=pathlib.Path(__file__).resolve().parent; sys.path.insert(0,str(here)); import changes as C
copy=pathlib.Path(sys.argv[1]).resolve(); nat=copy/'native'; rc=nat/'report_chains'; built=nat/'build/report_chains'; voxc=nat/'areas/voxc'; part=sys.argv[2] if len(sys.argv)>2 else ''
FILES=(rc/'order.txt').read_text().split(); ALL=[f.split('/')[-1] for f in FILES]
def comp(d,xs,*more):
    for x in xs:
        r=subprocess.run([voxc,'-O3','-w','+228-222','-warn-error','+228',*more,'-c',x+'.ml'],cwd=d,capture_output=True,text=True)
        if r.returncode:
            at=r.stderr.find('Error'); return f'{x} line {re.findall(r"lines? (\d+)",r.stderr[:at])[-1:]}: {" ".join(r.stderr[at:].split())[:230]}'
def prep(name,ch):
    d=here/'tmp'/re.sub(r'\W+','_',name)[:40]; shutil.rmtree(d,ignore_errors=True); d.mkdir(parents=True); texts={}; model=None
    for f,a,b in ch:
        if f=='model': model=model or (rc/'model.py').read_text(); assert model.count(a)==1,(name,a,model.count(a)); model=model.replace(a,b); continue
        t=texts.get(f) or (rc/(f+'.ml')).read_text(); assert t.count(a)==1,(name,f,a,t.count(a)); texts[f]=t.replace(a,b)
    first=min(ALL.index(x) for x in texts)
    for x in ALL:
        for e in('ml','mli','cmi','cmx','o'):
            p=built/f'{x}.{e}'
            if p.exists() and (ALL.index(x)<first or e in('ml','mli')): shutil.copy2(p,d)
    for x,t in texts.items(): (d/(x+'.ml')).write_text(t)
    return d,ALL[first:],model
def alone(k,name,ch):
    d,again,_=prep(name,ch); r=comp(d,again)
    if r is None and k=='DEF': r='NOT REJECTED'
    shutil.rmtree(d); return k,name,r or 'NOT REJECTED'
def alike(k,name,ch):
    d,again,model=prep(name,ch); cut=ALL.index('text_laws'); r=comp(d,[x for x in again if ALL.index(x)<cut])
    if r: return k,name,'does not compile: '+r
    shutil.copy2(built/'run.ml',d); r=subprocess.run([voxc,'-O3','-w','-a',*[x+'.cmx' for x in ALL[:cut]],'run.ml','-o','report_chains'],cwd=d,capture_output=True,text=True)
    if r.returncode: return k,name,'link '+r.stderr[:200]
    # a small tree with the changed model.py and program, so that against_reference.py finds both
    t=d/'tree'; (t/'native/report_chains').mkdir(parents=True); (t/'native/build/report_chains').mkdir(parents=True)
    for f in('examples','effects','runner_test','against_reference'): shutil.copy2(rc/(f+'.py'),t/'native/report_chains')
    (t/'native/report_chains/model.py').write_text(model); shutil.copy2(d/'report_chains',t/'native/build/report_chains'); (t/'reference').symlink_to(copy/'reference'); p=t/'native/build/report_chains/report_chains'; out=[]
    for n,args in(('written',['examples',p,'written']),('examples',['examples',p]),('effects',['effects',p]),('runner_test',['runner_test',p]),('reference 4 50',['against_reference','4','50']),('reference 5 2000',['against_reference','5','2000'])):
        r=subprocess.run([sys.executable,'-I','-B',t/'native/report_chains'/(str(args[0])+'.py'),*map(str,args[1:])],capture_output=True,text=True); lines=r.stdout.strip().split('\n')
        msg=''
        if r.returncode: msg=' '.join((lines[0] if n in('written','examples','runner_test') else lines[-1]+' '+r.stderr[-150:]).split())[:130]
        out.append(f'{n}: '+('passes' if not r.returncode else 'FINDS '+msg))
        if n=='written' and r.returncode: break
    shutil.rmtree(d); return k,name,' | '.join(out)
work=[(f,k,n,c) for k,D,f in(('DEF',C.DEF,alone),('SEC',C.SEC,alone),('ALL',C.ALL,alike)) for n,c in D.items() if part in(k,'') or n.startswith(part+' ')]
with ThreadPoolExecutor(2) as pool:
    for k,n,r in pool.map(lambda w:w[0](*w[1:]),work): print(k,n,'\n   ',r,flush=True)
