import os
#!/usr/bin/env python3
"""run.py FILE_OF_CHANGES ID... : each change in its own copy, compiled from the first changed file on, then contract, marks, link and the three tests."""
import sys, os, shutil, subprocess, pathlib, json, importlib.util, time
D = pathlib.Path(__file__).resolve().parent; base = D/'base/native'; src = base/'sites'; built = base/'build/sites'
vox=os.environ['REPO']+'/.tools/vox/_install/bin/ocamlopt'; py='/opt/homebrew/bin/python3'
env = {'PATH':'/usr/bin:/bin:/usr/sbin:/sbin:/opt/homebrew/bin','HOME':os.environ['HOME'],'TMPDIR':str(D/'tmp'),'VOX':vox,'PYTHONDONTWRITEBYTECODE':'1'}
order = (src/'order.txt').read_text().split(); STRICT='-O3 -w +228-222-226 -warn-error +228'.split()
def sh(cmd, cwd): return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, errors='replace')
def one(name, patches, keep=False):
    out = D/'m'/name; shutil.rmtree(out, ignore_errors=True); shutil.copytree(built, out)
    changed=set()
    for f, old, new, n in patches:
        p = out/(f+'.ml'); t = p.read_text() if f!='run' or 1 else ''; c = t.count(old)
        if c == 0 or (n is not None and c != n): return name, f'BADPATCH {f}: {c} of {old[:60]!r}'
        p.write_text(t.replace(old, new)); changed.add(f)
    todo = [m for m in order if '/' not in m]; idx = [i for i,m in enumerate(todo) if m in changed]
    if idx:
        for m in todo[idx[0]:]:
            r = sh([str(base/'areas/voxc'), *STRICT, '-c', m+'.ml'], out)
            if r.returncode: return name, f'PROOF {m}: ' + ' '.join((r.stdout+r.stderr).split())[:700]
        r = sh([str(base/'areas/voxc'), *STRICT, '-c', 'contract.ml'], out)
        if r.returncode: return name, 'CONTRACT: ' + ' '.join((r.stdout+r.stderr).split())[:700]
        own=[m+'.ml' for m in todo]; sh_=[m.split('/')[1]+'.ml' for m in order if '/' in m and not m.startswith('vox/')]
        r = sh([py,'-I',str(src/'marks.py'),*own,'contract.ml','--',*sh_], out)
        if r.returncode: return name, 'MARKS: '+r.stdout[-300:]
    r = sh([str(base/'areas/voxc'), *STRICT, *[m.split('/')[-1]+'.cmx' for m in order], 'run.ml','-o','sites'], out)
    if r.returncode: return name, 'LINK: '+(r.stderr)[:500]
    res=[]
    for t in () if os.environ.get('NOTEST') else ('examples','effects','runner_test'):
        r = sh([py,'-I',str(src/(t+'.py')),str(out/'sites')], out); s=(r.stdout+r.stderr).strip()
        res.append(f'{t}:{"ok" if r.returncode==0 else "FOUND"} [{s[:220]} ... {s[-160:]}]' if r.returncode else f'{t}:ok')
        if r.returncode and os.environ.get('QUICK'): break
    return name, 'PROVED ' + ' | '.join(res)
if __name__=='__main__':
    spec=importlib.util.spec_from_file_location('c', D/sys.argv[1]); c=importlib.util.module_from_spec(spec); spec.loader.exec_module(c)
    ids=sys.argv[2:] or list(c.CHANGES)
    for i in ids:
        t=time.time(); n,r=one(i,c.CHANGES[i]); print(n, f'{time.time()-t:.0f}s', r, flush=True)
        with open(D/'results.jsonl','a') as f: f.write(json.dumps([n,r])+'\n')
        if not os.environ.get('KEEP'): shutil.rmtree(D/'m'/n, ignore_errors=True)
