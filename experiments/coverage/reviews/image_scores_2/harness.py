"""harness.py KIND NUMBER...: applies a change of changes.py to a copy of the build folder and compiles from the first changed file on.
A refused file is noted and then taken on trust. Ends at the first counterexample unless FULL is set. When all is through, links the runner and runs examples.py
with the (changed) model.py and the second program."""
import sys, os, re, shutil, subprocess, pathlib, time, fcntl
O=pathlib.Path(__file__).resolve().parent; C=O/'copy/native'; BASE=C/'build/image_scores'; S=C/'image_scores'
sys.path.insert(0,str(O)); from changes import CH
LIMIT=re.compile('canceled|returned unknown|resource limit|timed out|incomplete')
voxc=str(C/'areas/voxc'); strict=['-O3','-w','+228-222','-warn-error','+228']; trust=['-O3','-smt-assume-verified','-w','-a']
order=[x.split('/')[-1] for x in (S/'order.txt').read_text().split()]; tail=['run','contract','words','letters','premises']
CUT=order.index('text_laws'); PY=str(O/'../../../../../../../nothing')
def go(n):
    ch=CH[n]; d=O/'work'/n; shutil.rmtree(d,ignore_errors=True); shutil.copytree(BASE,d); (d/'py').mkdir()
    for f in ('model.py','examples.py','runner_test.py'): shutil.copy(S/f,d/'py'/f)
    changed=set()
    for f,a,b in ch['patch']:
        p=d/'py'/f if f.endswith('.py') else d/(f+'.ml'); t=p.read_text(); assert t.count(a)==1,(n,f,t.count(a),a[:80]); p.write_text(t.replace(a,b)); changed.add(f)
    seq=order+tail; ml=[seq.index(f) for f in changed if not f.endswith('.py')]; first=min(ml); notes=[]; real=False; full=os.environ.get('FULL') or n[0]=='C'
    todo=seq[first:] if ml else []
    for m in todo:
        if m=='run': continue
        r=subprocess.run([voxc,*strict,'-c',m+'.ml'],cwd=d,capture_output=True,text=True)
        if r.returncode:
            e=r.stderr; i=e.find('Error'); k='LIMIT' if LIMIT.search(e) else 'REFUSED'; notes.append(f"{k} {m}:{(re.findall(r'line[s]? (\d+)',e[:i]) or ['?'])[-1]} {' '.join(e[i:].split())[:260]}"); real|=k=='REFUSED'
            print(n,notes[-1],flush=True)
            if real and not full: break
            r=subprocess.run([voxc,*trust,'-c',m+'.ml'],cwd=d,capture_output=True,text=True)
            if r.returncode: notes.append('NOT EVEN ON TRUST '+m+' '+' '.join(r.stderr.split())[:300]); print(n,notes[-1],flush=True); real=True; break
    # The runner is always made, from the definition alone, for the wrong result.
    if not (d/'run.ml').exists(): shutil.copy(S/'run.ml',d/'run.ml')
    code=order[:CUT]
    for m in code[min(first,CUT):]:
        r=subprocess.run([voxc,*trust,'-c',m+'.ml'],cwd=d,capture_output=True,text=True)
        if r.returncode: print(n,'trust fails',m,r.stderr[-300:]); return
    r=subprocess.run([voxc,'-O3','-w','-a',*[m+'.cmx' for m in code],'run.ml','-o','image_scores'],cwd=d,capture_output=True,text=True)
    if r.returncode: print(n,'link',r.stderr[-300:]); return
    r=subprocess.run(['/opt/homebrew/bin/python3','-I','-B',str(d/'py/examples.py'),str(d/'image_scores')],capture_output=True,text=True); ex=(r.stdout+r.stderr).strip()
    print(n,'examples exit',r.returncode,ex[:900].replace('\n',' | '),flush=True)
    keep=O/'runners'; keep.mkdir(exist_ok=True); shutil.copy(d/'image_scores',keep/n)
    with open(O/'results.txt','a') as f: f.write(f"{n}\t{ch['what']}\t{' ;; '.join(notes) or 'all files compile'}\texamples exit {r.returncode}: {ex[-300:]!r}\n")
    shutil.rmtree(d)
for n in sys.argv[1:]:
    t=time.time(); go(n); print(n,'done',round(time.time()-t),'s',flush=True)
