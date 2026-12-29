"""quick.py NUMBER...: each change of kind C with the examples of examples.patch and model.py alike, only the fixed examples of entries.py. First the unchanged program."""
import changes as c,sys,os,subprocess,shutil
S=c.S; LAST='def main(): rule();'
def ask(prog,model,d):
    t=d+'/t'; shutil.rmtree(t,ignore_errors=True); os.makedirs(t); [shutil.copy(c.SRC+'/'+f+'.py',t) for f in('model','examples')]
    s=open(S+'/entries_new.py').read(); i=s.index('def main()'); open(t+'/entries.py','w').write(s[:i]+"def main(): rule(); e.compare('entries')\nif __name__ == '__main__': main()\n")
    if model: open(t+'/model.py','w').write(c.change(open(c.SRC+'/model.py').read(),model,'model'))
    q=subprocess.run([c.PY,'-I','-B',t+'/entries.py',prog],capture_output=True,text=True); return q.returncode,' '.join((q.stdout+q.stderr).split())[:330]
os.makedirs(S+'/tmp/q0',exist_ok=True); print('unchanged',ask(c.BUILD+'/watershed_texts',None,S+'/tmp/q0'))
for x in c.C:
    if x[0] not in sys.argv[1:]: continue
    d=S+'/tmp/q_'+x[0]; shutil.rmtree(d,ignore_errors=True); subprocess.run(['cp','-Rc',c.BUILD,d]); ch={f for f in x[2] if f.endswith('_spec')}
    for f in ch: open(f'{d}/{f}.ml','w').write(c.change(open(f'{c.SRC}/{f}.ml').read(),x[2][f],f))
    dirty=set(); cmx=[]
    for m in c.ORDER:
        if m=='text_laws': break
        cmx.append(m+'.cmx')
        if m in ch or c.D[m]&dirty: dirty.add(m); r,e=c.comp(d,m+'.ml',True); assert not r,e[-300:]
    c.comp(d,'run.ml'); p=subprocess.run(c.VOXC+['-O3',*cmx,'run.ml','-o','prog'],cwd=d,capture_output=True,text=True); assert not p.returncode,p.stderr
    print(x[0],ask(d+'/prog',x[3],d),flush=True); shutil.rmtree(d)
