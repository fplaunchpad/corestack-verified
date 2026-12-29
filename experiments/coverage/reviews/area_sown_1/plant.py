"""plant.py N... : puts each change on a fresh copy, checks the proofs of whole, season and source/whole, and says which stopped it.
Copies the built base (b_*) and compiles again from the first changed module on."""
import sys,os,subprocess,shutil,json
from changes import C
O=os.path.dirname(os.path.abspath(__file__)); N=O+'/base/native'; VOX=os.environ['REPO']+'/.tools/vox/_install/bin/ocamlopt'
env=dict(os.environ,VOX=VOX,NATIVE=N); vox=N+'/areas/voxc'
def words(p): return open(p).read().split()
W=[m for m in words(N+'/join/order.txt')]+['whole/'+m for m in words(N+'/whole/order.txt')]
base=lambda l:[m.split('/')[-1] for m in l]
rest=['library/values','library/rounding']+W[:-1]+[m for m in words(N+'/indices/order.txt') if m.startswith(('indices/','gamma/'))]
T={'whole':(base(W),['run','edges'],'b_whole'),'season':(base(rest)+base(words(N+'/source/season/order.txt'))+['read'],['run','edges'],'b_season'),
   'source':(words(O+'/b_source/names'),['run','edges'],'b_source')}
OWN={'whole':'whole/','season':'source/season/','source':'source/whole/'}
def sh(cmd,cwd):
    return subprocess.run(['bash','-c',cmd],cwd=cwd,env=env,capture_output=True,text=True)
def calm():
    import time
    while os.getloadavg()[0]>11: time.sleep(10)
def one(c,targets=('whole','season','source')):
    calm(); d=f"{O}/work/{c['n']}"; shutil.rmtree(d,ignore_errors=True); os.makedirs(d); new={}
    for e in c['edits']:
        f,a,b=e[:3]; k=e[3] if len(e)>3 else 1; t=new.get(f) or open(f'{N}/{f}').read()
        assert t.count(a)==k,(c['n'],f,a,t.count(a)); new[f]=t.replace(a,b)
    for f in new: os.makedirs(os.path.dirname(f'{d}/changed/{f}'),exist_ok=True); open(f'{d}/changed/{f}','w').write(new[f])
    out={}
    for t in targets:
        mods,last,b=T[t]; w=f'{d}/{t}'; subprocess.run(['cp','-cR',f'{O}/{b}',w],check=True); hit=[]
        for f in new:
            m=f.split('/')[-1][:-3]
            if (m in last and f.startswith(OWN[t])) or (m in mods): open(f'{w}/{m}.ml','w').write(new[f]); hit.append(m)
        if not hit: out[t]='same'; continue
        i=min([mods.index(m) for m in hit if m in mods] or [len(mods)]); r=None
        for m in mods[i:]:
            r=sh(f'"{vox}" -w -228 -O3 -c {m}.ml',w)
            if r.returncode: out[t]=f'proof:{m}'; open(f'{d}/{t}.log','w').write(r.stderr); break
        if r is not None and r.returncode: continue
        al=' '.join(m+'.cmx' for m in mods)
        if t=='source':
            v='common lexer_utils codec basic safe raw yojson optics geojson_intf geojson'.split()
            r=sh(f'"{vox}" -I vendor -I +unix -O3 unix.cmxa inflate.o -cclib -lz areas.cmx {" ".join("vendor/"+x+".cmx" for x in v)} {al} bounds.cmx geo.cmx raster.cmx export.cmx shape.cmx wcs.cmx run.ml -o run && "{vox}" -I vendor -I +unix -O3 areas.cmx {al} edges.ml -o edges',w)
        else: r=sh(f'"{vox}" -O3 -I +unix unix.cmxa areas.cmx {al} run.ml -o run && "{vox}" -O3 -I +unix unix.cmxa areas.cmx {al} edges.ml -o edges',w)
        out[t]='passes' if r.returncode==0 else 'link'
        if r.returncode: open(f'{d}/{t}.log','w').write(r.stderr)
        else:
            e=sh('./edges',w); open(f'{d}/{t}.edges','w').write(e.stdout+e.stderr); out[t]='edges ok' if e.returncode==0 else 'edges fail'
    json.dump(out,open(f'{d}/result.json','w')); print(c['n'],c['group'],c['what'],out,flush=True)
if __name__=='__main__':
    for c in C:
        if not sys.argv[1:] or str(c['n']) in sys.argv[1:]: one(c)
