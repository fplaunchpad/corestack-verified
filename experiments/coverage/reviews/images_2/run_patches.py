"""run_patches.py BASE WORK RESULTS [number ...]: runs changes on a copy. BASE is a tree of images-v2 in which native/images/build.sh has run.
Each change: the files that rest on the changed ones are compiled again in the order of order.txt, then contract, meaning, words, letters and premises
as build.sh writes them. For the kind 'alike' a refusal of one of these five is written down and passed over, as if it had been changed alike too.
A program that is accepted is linked and meets examples.py, own.py (this review) and reference/images."""
import sys,os,re,shutil,subprocess,json,time,pathlib
from patches import P
BASE,WORK,RES=map(pathlib.Path,sys.argv[1:4]); only=set(map(int,sys.argv[4:])); SRC=BASE/'native/images'; OUT=BASE/'native/build/images'
PYT='/opt/homebrew/bin/python3'; HERE=pathlib.Path(__file__).resolve().parent
order=[l.strip() for l in open(SRC/'order.txt')]; names=[o.split('/')[-1] for o in order]
def uses(p): return {m[0].lower()+m[1:] for m in re.findall(r'\b([A-Z][a-z_]*)\b',p.read_text())}
def heredocs():
    t=(SRC/'build.sh').read_text(); return {n:b for n,b in re.findall(r"cat > build/images/(\w+)\.ml <<'END'\n(.*?)\nEND\n",t,re.S)}
def comp(w,f,strict=True):
    fl=['-O3','-w','+228-222','-warn-error','+228'] if strict else ['-O3','-w','-222-228']
    r=subprocess.run([str(SRC.parent/'areas/voxc'),*fl,'-c',f],cwd=w,capture_output=True,text=True,timeout=900); return r.returncode,(r.stdout+r.stderr)
def one(n,kind,what,edits):
    w=WORK/str(n); shutil.rmtree(w,ignore_errors=True); subprocess.run(['cp','-Rc',str(OUT),str(w)],check=True); t0=time.time()
    py=w/'tests'; py.mkdir(); shutil.copy(SRC/'model.py',py); shutil.copy(os.environ.get('EXAMPLES',SRC/'examples.py'),py/'examples.py')
    changed=set()
    for files,old,new,times in edits:
        for f in ([files] if isinstance(files,str) else files):
            p=py/f if f=='model.py' else w/f; s=p.read_text(); c=s.count(old)
            assert c>=1 and (times is None or c==times),(n,f,old[:60],c); p.write_text(s.replace(old,new)); 
            if f!='model.py': changed.add(f[:-3])
    r=dict(n=n,kind=kind,what=what,files=sorted(changed),steps=[]); dirty=set(changed)
    for m in names:
        if m in changed or (uses(w/f'{m}.ml')&dirty):
            dirty.add(m); [os.path.exists(w/f'{m}.{x}') and os.remove(w/f'{m}.{x}') for x in('cmi','cmx','o') if not (w/f'{m}.mli').exists()]
            c,o=comp(w,f'{m}.ml')
            if c: r.update(refused=f'{m}.ml',message=o[-700:],seconds=round(time.time()-t0)); return w,r
    for m,b in heredocs().items():
        (w/f'{m}.ml').write_text(b+'\n'); c,o=comp(w,f'{m}.ml')
        if c:
            r['steps'].append(dict(refused=f'{m}.ml',message=o[-500:]))
            if not(kind=='alike' and True): r.update(refused=f'{m}.ml',message=o[-700:],seconds=round(time.time()-t0)); return w,r
    link=names[:names.index('text_laws')]; q=subprocess.run([str(SRC.parent/'areas/voxc'),'-O3','-w','+228-222',*[f'{m}.cmx' for m in link],'run.ml','-o','images'],cwd=w,capture_output=True,text=True); assert q.returncode==0,q.stderr
    e=subprocess.run([PYT,'-I','-B','-c',f"import sys;sys.path.insert(0,{str(py)!r});import examples as E,subprocess,pathlib,collections,model\nx=E.everything()\na,b=pathlib.Path('i'),pathlib.Path('o');a.write_text(''.join(q+chr(10) for _,_,q,_ in x));subprocess.run(['./images',a,b],check=True,capture_output=True)\ng=b.read_text().split(chr(10))\nc=collections.Counter(('fixed' if k[0] not in('by chance','one word changed') and not k[1].startswith(('at the limit','figure ','cell')) else 'model')+': '+k[0] for k,v in zip(x,g) if k[3]!=v)\nprint(dict(c), [ (k[1],k[2][:120],k[3][:60],v[:60]) for k,v in zip(x,g) if k[3]!=v][:2])"],cwd=w,capture_output=True,text=True)
    r['examples']=(e.stdout or e.stderr[-400:]).strip()[:700]
    env={**os.environ,'IMAGES':str(w/'images'),'REFERENCE':str(BASE/'reference/images')}
    f=subprocess.run([PYT,'-I','-B',str(SRC/'against_reference.py'),'1','1500','figures from images','months from images'],env=env,capture_output=True,text=True); r['reference']=(f.stdout or f.stderr)[-1200:]
    g=subprocess.run([PYT,'-B',str(HERE/'compare.py'),str(w/'images'),'1','40000','short'],capture_output=True,text=True); r['own']=(g.stdout or g.stderr)[-1400:]; r['seconds']=round(time.time()-t0); return w,r
for p in P:
    if only and p[0] not in only: continue
    try: w,r=one(*p)
    except AssertionError as x: print(p[0],'BAD PATCH',x); continue
    (RES/f'{p[0]}.json').write_text(json.dumps(r,indent=1)); shutil.rmtree(w)
    print(p[0],p[1],'|',p[2],'|',r.get('refused','ACCEPTED'),[s['refused'] for s in r['steps']],r['seconds'],'s',flush=True)
