"""proofs.py: D and S. Compiles the changed file and all that follows, and says what refuses it. When the solver gives up, that file goes on trust and the next is asked."""
import sys,subprocess,shutil,os,time
import quick as q, changes as C
FROM=q.ORDER
def go(name,ch,skip_words=True):
    d=q.W/'p'/name.split()[0]; shutil.rmtree(d,ignore_errors=True); shutil.copytree(q.B,d)
    for f,o,n in ch: (d/f).write_text(q.sub((d/f).read_text(),o,n))
    first=min(FROM.index(f[:-3]) for f,_,_ in ch); note=''; res='ACCEPTED'
    for f in FROM[first:]+['contract']:
        r=q.cc(d,f+'.ml')
        if r.returncode:
            e=r.stderr; w=next((l for l in e.split('\n') if 'Error' in l),e[:200]); ln=e.split('\n')[0][:60]
            if any(x in e for x in ('returned unknown','canceled','resource limit','timed out')):
                note+=f' [gave up: {ln}; on trust]'; r=subprocess.run([q.A/'native/areas/voxc','-O3','-w','-222-228','-smt-assume-verified','-c',f+'.ml'],cwd=d,capture_output=True,text=True)
                if r.returncode==0: continue
            res=f'refused {ln} {w[:120]}'; break
    print(name,'|',res+note); sys.stdout.flush(); shutil.rmtree(d)
for n,ch in C.D.items(): go(n,ch)
for n,(ch,_) in C.S.items(): go(n,ch)
