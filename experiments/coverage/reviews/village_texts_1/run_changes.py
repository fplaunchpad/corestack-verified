"""Builds each change on a copy and says what stops it: run_changes.py BASE ID...   BASE has native/ after one run of build.sh. Results go to results/ID.json"""
import sys,os,subprocess,shutil,json,pathlib,time
O=pathlib.Path(__file__).resolve().parent; B=pathlib.Path(sys.argv[1]).resolve(); sys.path.insert(0,str(O))
import make_changes as mc
V=B/'native/village_texts'; BUILT=B/'native/build/village_texts'; VOXC=B/'native/areas/voxc'; PY='/opt/homebrew/bin/python3'
order=(V/'order.txt').read_text().split(); strict='-O3 -w +228-222 -warn-error +228'.split()
env={'PATH':'/opt/homebrew/bin:/usr/bin:/bin','HOME':os.environ['HOME'],'TMPDIR':os.environ['TMPDIR'],'PYTHONDONTWRITEBYTECODE':'1','VOX':str(B/'.tools/vox/_install/bin/ocamlopt')}
def comp(d,f):
    r=subprocess.run([VOXC,*strict,'-c',f],cwd=d,env=env,capture_output=True,text=True); return r.returncode,(r.stdout+r.stderr)
def one(i):
    d=O/'v'/i; shutil.rmtree(d,ignore_errors=True); d.mkdir(parents=True); src=d/'src'; src.mkdir()
    for f in V.glob('*'):
        if f.is_file(): shutil.copy(f,src)
    if i!='base': mc.apply(i,src)
    for m in order:
        if '/' in m:
            for f in BUILT.glob(m.split('/')[1]+'.*'): shutil.copy(f,d)
    out={'id':i,'fails':[]}; t=time.time()
    names=[m for m in order if '/' not in m]
    for m in names: shutil.copy(src/(m+'.ml'),d)
    for w in ('contract','words','letters','premises'): shutil.copy(BUILT/(w+'.ml'),d)
    bad=set()
    for m in names+['contract','words','letters','premises']:
        c,s=comp(d,m+'.ml')
        if c:
            k='proof' if ('efinement' in s or 'rove' in s or 'verif' in s.lower()) else 'other'
            dep='nbound module' in s or 'inconsistent' in s or 'corrupted' in s
            out['fails'].append((m,k,dep,s[:700]))
    out['prove_s']=round(time.time()-t)
    cut=order.index('text_laws'); cmx=[m.split('/')[-1]+'.cmx' for m in order[:cut]]
    shutil.copy(src/'run.ml',d); r=subprocess.run([VOXC,*strict,*cmx,'run.ml','-o','prog'],cwd=d,env=env,capture_output=True,text=True)
    out['linked']=r.returncode==0; out['link_err']=r.stderr[:300]
    if r.returncode==0:
        for t_ in ('examples','effects','runner_test'):
            r=subprocess.run([PY,'-I','-B',src/(t_+'.py'),d/'prog'],env=env|{'FIRST':'1'},capture_output=True,text=True); out[t_]=(r.returncode,(r.stdout+r.stderr)[:900], (r.stdout+r.stderr)[-200:])
    out['total_s']=round(time.time()-t); (O/'results').mkdir(exist_ok=True); (O/'results'/(i+'.json')).write_text(json.dumps(out,indent=1))
    print(i,'fails:',[(f[0],f[1],'dep' if f[2] else '') for f in out['fails']],'tests:',{k:out[k][0] for k in ('examples','effects','runner_test') if k in out},out['total_s'],flush=True)
if __name__=='__main__':
    for i in sys.argv[2:]:
        if not (O/'results'/(i+'.json')).exists(): one(i)
