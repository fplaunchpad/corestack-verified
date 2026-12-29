"""later.py FOLDER: each planted mistake that was found only by a limit of the solver on godel is compiled here file by file. A file that is refused is noted, then taken on trust, so the later ones are looked at too."""
import sys, importlib.util, shutil, subprocess, re
R=__import__('os').environ['REPO'] + '/native/'; F=sys.argv[1]; sys.path.insert(0,R+F); sp=importlib.util.spec_from_file_location('b',R+F+'/breaks.py'); b=importlib.util.module_from_spec(sp); sys.argv=[R+F+'/breaks.py']; sp.loader.exec_module(b)
LIMIT='canceled|returned unknown|resource limit|timed out'; TRUST=['-smt-assume-verified','-w','-a']; none=0
for l in open(R+'build/elsewhere/limits/'+F+'.out'):
    m=re.match(r'ok  (BOTH|LOOSE|SHARED) (.*?): Vox, (.*)',l)
    if not m or not re.search(LIMIT,l): continue
    kind,name,why=m.groups(); print(kind,name,'| godel:',why.strip()[:90],flush=True)
    d=b.folder(kind,'limit '+name); again=[x for x in b.copied(d,b.altered(name,getattr(b,kind)[name])) if x!='run']; past=b.CODE_FILES if kind in ('BOTH','SHARED') else (); real=0
    for x in again:
        for opts in ([TRUST] if x in past else [['-w','+228-222','-warn-error','+228'],TRUST]):
            c=subprocess.run([b.voxc,'-O3',*opts,'-c',f'{x}.ml'],cwd=d,capture_output=True,text=True)
            if not c.returncode: break
            e=c.stderr; at=e.find('Error'); 
            if opts is TRUST: print('   not built on trust',x,e[at:][:150]); break
            real+=not re.search(LIMIT,e); print('  ',x,re.findall(r'line[s]? (\d+)',e[:at])[-1:],e[at:].split('\n')[0][:130],flush=True)
    shutil.rmtree(d); none+=not real; print('   =>', 'refused' if real else 'NOTHING REFUSES IT',flush=True)
print(F,'refused by nothing:',none)
