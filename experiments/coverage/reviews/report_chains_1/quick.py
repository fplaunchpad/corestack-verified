"""quick.py [NAME..]: builds the changed definition into a program, no laws; examples.py with the changed model, reference, and smallest input against mine.py."""
import sys,os,subprocess,shutil,pathlib
sys.dont_write_bytecode=True
W=pathlib.Path(__file__).parent; A=W.parent/'a'; B=A/'native/build/report_chains'; sys.path.insert(0,str(W))
import changes as C, mine
ORDER=[l.split('/')[-1] for l in (A/'native/report_chains/order.txt').read_text().split()]
OWN=[l for l in (A/'native/report_chains/order.txt').read_text().split() if '/' not in l]
def sub(t,o,n): assert t.count(o)==1,(t.count(o),o); return t.replace(o,n)
def cc(d,f): return subprocess.run([A/'native/areas/voxc','-O3','-w','+228-222','-warn-error','+228','-c',f],cwd=d,capture_output=True,text=True)
def program(name,spec):
    d=W/'q'/name.split()[0]; shutil.rmtree(d,ignore_errors=True); shutil.copytree(B,d)
    for f,o,n in spec: (d/f).write_text(sub((d/f).read_text(),o,n))
    for f in ['steps_spec','slopes_spec','spells_spec','fish_spec','question_spec','index','text_spec','scan','writing','program']:
        r=cc(d,f+'.ml')
        if r.returncode: return None,f+': '+r.stderr[:600]
    cm=[f+'.cmx' for f in ORDER[:ORDER.index('text_laws')]]
    r=subprocess.run([A/'native/areas/voxc','-O3','-w','-222-228',*cm,'run.ml','-o','report_chains'],cwd=d,capture_output=True,text=True)
    return (d/'report_chains',None) if r.returncode==0 else (None,r.stderr[:600])
QS=None
def smallest(p):
    global QS
    if QS is None: QS=[q for s in range(40,46) for q in mine.make(6000,s)]
    got=mine.run(str(p),[q[0] for q in QS]); bad=[(q[0],q[1],g) for q,g in zip(QS,got) if q[1]!=g]; return len(bad),min(bad,key=lambda b:(len(b[0].split()),len(b[0])),default=None)
if __name__=='__main__':
    for name,ch in [*C.D.items(),*C.E.items()]:
        if sys.argv[1:] and name.split()[0] not in sys.argv[1:]: continue
        p,err=program(name,ch if isinstance(ch,list) else ch['spec'])
        if err: print(name,'\n   NO BUILD',err); continue
        n,b=smallest(p); print(name,f'\n   {n} of 36000 of mine differ; smallest {b}')
        if not isinstance(ch,list):
            t=W/'q'/name.split()[0]/'t'; t.mkdir(); [shutil.copy(A/'native/report_chains'/f,t) for f in ('examples.py','model.py')]
            m=(t/'model.py').read_text()
            for o,n_ in ch['model']: m=sub(m,o,n_)
            (t/'model.py').write_text(m)
            r=subprocess.run([sys.executable,'-I','-B',t/'examples.py',p],capture_output=True,text=True); print('   examples.py:',r.stdout[-90:].strip(),r.stderr[-300:],'| first:',r.stdout[:120] if 'WRONG' in r.stdout else '')
            ref=(A/'native/report_chains/against_reference.py').read_text(); k=t/'ref.py'; k.write_text(ref.replace("PROGRAM = root / 'native/build/report_chains/report_chains'",f"PROGRAM = pathlib.Path({str(p)!r})").replace('pathlib.Path(__file__).resolve().parents[2]',f'pathlib.Path({str(A)!r})'))
            for s,c in ((4,50),(4,2000)):
                r=subprocess.run([sys.executable,'-I','-B',k,str(s),str(c)],capture_output=True,text=True); print(f'   reference {s} {c}:',(r.stdout.strip().split(chr(10)) or [''])[-1][:160],r.stderr[-200:])
        sys.stdout.flush()
