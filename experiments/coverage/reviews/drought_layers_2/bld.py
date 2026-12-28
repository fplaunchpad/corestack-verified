#!/usr/bin/env python3
# bld.py NAME [CHANGE.json]: compile a changed copy of drought_layers against the baseline (NAME=base builds the baseline itself).
# Only files that changed, and those that depend on them, are compiled again. Prints ok or the first file that fails.
import sys,os,re,shutil,subprocess,json,time,hashlib
O=os.path.dirname(os.path.abspath(__file__)); N=O+'/base/native'; F=N+'/drought_layers'
VOXC=N+'/areas/voxc'; LIB=N+'/../.tools/vox/verification/library'
os.environ.setdefault('VOX',N+'/../.tools/vox/_install/bin/ocamlopt')
STRICT='-O3 -w +228-222 -warn-error +228'.split()
def order():
    return open(F+'/order.txt').read().split()
def src(m):
    b=m.split('/')[-1]
    if m.startswith('vox/'): return LIB+'/'+b+'.ml'
    if '/' in m: return N+'/'+m+'.ml'
    return F+'/'+b+'.ml'
def comp(d,m,extra=None):
    b=m.split('/')[-1]
    if m.startswith('vox/'): fl='-O3 -w -228'.split(); fs=[b+'.mli',b+'.ml']
    elif '/' in m: fl='-O3 -w -222-228'.split(); fs=[b+'.ml']
    else: fl=STRICT; fs=[b+'.ml']
    if os.environ.get('NOPROOF'): fl=['-O3','-smt-assume-verified','-w','-a']  # to see what a refused change would answer
    t=time.time(); r=subprocess.run([VOXC]+fl+['-c']+fs,cwd=d,capture_output=True,text=True)
    return r.returncode,(r.stdout+r.stderr),time.time()-t
def deps(text):
    return set(x[0].lower()+x[1:] for x in re.findall(r'\b([A-Z][A-Za-z0-9_]*)\b',text))
def build(name,edits):
    """edits: list of [file, old, new] or [file, old, new, count]; file relative to drought_layers (or ../dir/x.ml)."""
    d=O+'/w/'+name; shutil.rmtree(d,ignore_errors=True); base=O+'/w/base'
    if name=='base': os.makedirs(d)
    else: shutil.copytree(base,d)
    texts={}
    for e in edits:
        f=e[0]; b=os.path.basename(f)
        if b not in texts: texts[b]=open(os.path.normpath(F+'/'+f)).read()
        n=texts[b].count(e[1]); want=e[3] if len(e)>3 else 1
        if n!=want: return 'EDIT',f'{f}: {n} times: {e[1][:80]}'
        texts[b]=texts[b].replace(e[1],e[2])
    dirty=set()
    for m in order():
        b=m.split('/')[-1]
        if name!='base':
            t=texts.get(b+'.ml') 
            s=t if t is not None else open(src(m)).read()
            if t is None and not (deps(s)&dirty): continue
            dirty.add(b); open(d+'/'+b+'.ml','w').write(s)
            for x in('.cmi','.cmx','.cmo','.o','.cmt'):
                if os.path.exists(d+'/'+b+x): os.remove(d+'/'+b+x)
        else:
            shutil.copy(src(m),d)
            if m.startswith('vox/'): shutil.copy(src(m)+'i',d)
        rc,out,t=comp(d,m)
        if name=='base': print(b,rc,round(t,1),flush=True)
        if rc: return b,out[-1500:]
    r='run.ml'; open(d+'/'+r,'w').write(texts.get(r) or open(F+'/'+r).read())
    p=subprocess.run([VOXC]+STRICT+[m.split('/')[-1]+'.cmx' for m in order()]+[r,'-o','dl'],cwd=d,capture_output=True,text=True)
    if p.returncode: return 'run',(p.stdout+p.stderr)[-1500:]
    return 'ok',''
if __name__=='__main__':
    n=sys.argv[1]; e=json.load(open(sys.argv[2])) if len(sys.argv)>2 else []
    print(*build(n,e))
