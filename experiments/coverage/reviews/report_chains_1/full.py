"""full.py NAME: makes a copy with the change everywhere and runs the whole build.sh (E), or the proofs alone of D and S."""
import sys,os,subprocess,shutil,pathlib,hashlib
sys.dont_write_bytecode=True
W=pathlib.Path(__file__).parent; A=W.parent/'a'; sys.path.insert(0,str(W)); import changes as C
def sub(t,o,n): assert t.count(o)==1,(t.count(o),o); return t.replace(o,n)
def copy(tag):
    d=W/'f'/tag; 
    if d.exists(): (d/'.tools').unlink(); shutil.rmtree(d)
    d.mkdir(parents=True); shutil.copytree(A/'native',d/'native',symlinks=True,ignore=shutil.ignore_patterns('build')); shutil.copytree(A/'reference',d/'reference'); os.symlink(os.readlink(A/'.tools'),d/'.tools'); (d/'native/build').mkdir(); return d
def edit(d,l):
    for f,o,n in l: p=d/'native/report_chains'/f; p.write_text(sub(p.read_text(),o,n))
def everywhere(name):
    ch=C.E[name]; d=copy(name.split()[0]); edit(d,ch['spec']+ch['plain']+(ch['laws'] or [])); edit(d,[('model.py',o,n) for o,n in ch['model']]); edit(d,[('build.sh',o,n) for o,n in ch['words']])
    b=d/'native/report_chains/build.sh'; old=hashlib.sha256((A/'native/report_chains/model.py').read_bytes()).hexdigest(); b.write_text(sub(b.read_text(),old,hashlib.sha256((d/'native/report_chains/model.py').read_bytes()).hexdigest()))
    r=subprocess.run([b],capture_output=True,text=True,env={**os.environ,'PATH':'/opt/homebrew/bin:/usr/bin:/bin'}); out=(r.stdout+r.stderr); print(name,'| exit',r.returncode); print('\n'.join('    '+l[:700] for l in out.strip().split('\n')[-(6 if r.returncode==0 else 14):])); sys.stdout.flush()
if __name__=='__main__':
    for a in sys.argv[1:]: everywhere(next(n for n in C.E if n.split()[0]==a))
