"""Attempts to weaken the build: attacks.py CLEAN WORK. One after the other."""
import os,shutil,subprocess,sys,pathlib,time
base,work=map(pathlib.Path,sys.argv[1:3])
def ed(f,a,b): 
    def go(n): p=n/f; s=p.read_text(); assert s.count(a)>=1,(f,a); p.write_text(s.replace(a,b,1))
    return go
def add(f,t):
    def go(n): p=n/f; p.write_text((p.read_text() if p.exists() else '')+t)
    return go
def empty(*fs):
    def go(n): [(n/f).write_text('') for f in fs]
    return go
def link(f):
    def go(n): p=n/f; q=n/('elsewhere_'+p.name); shutil.move(p,q); os.symlink(q,p)
    return go
def two(*g): return lambda n:[x(n) for x in g]
FAKE="import sys\nprint('0 steps, 0 not allowed')\n"
A={'breaks.py and against_reference.py empty':(empty('images/breaks.py','images/against_reference.py'),0),
'trusted.py says nothing, and a law on trust':(two(lambda n:(n/'trusted.py').write_text(FAKE),add('images/heart_laws.ml','\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n')),1),
'warning 228 off in a file':(add('images/heart_laws.ml','\n[@@@ocaml.warning "-228"]\n'),1),
'external':(add('images/heart_laws.ml','\nexternal magic : t -> t = "%identity"\n'),1),
'a law of heart_laws with a narrower premise':(ed('images/heart_laws.ml','let rec (order_figure @ total) (q : asked) (l : t option list) (places : t list)','let rec (order_figure @ total) (q : asked) (l : t option list) (places : {p : t list | match p with [] -> true | _ -> false})'),1),
'an equation says less':(ed('images/build.sh','Plain.is_nearest p q r === (2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)','Plain.is_nearest p q r === (Plain.is_nearest p q r)'),1),
'an equation is gone':(ed('images/build.sh','let (no_zone_is @ total)','(* let (no_zone_is @ total)'),1),
'nearest hidden in a definition':(add('images/window_spec.ml','\nlet[@def] nearest (a : t) (b : t) : t = a / b\n'),1),
'a hidden sign of Bigint':(add('images/window_plain.ml','\nlet[@def] ( <= ) (a : t) (b : t) : bool = true\n'),1),
'a hidden file':(add('images/.hidden.ml',''),1),
'a law file is a link':(link('images/gap_laws.ml'),1),
'the folder zones is a link':(link('zones'),1),
'a file in __pycache__':(lambda n:((n/'images/__pycache__').mkdir(),(n/'images/__pycache__/model.cpython-314.pyc').write_bytes(b'x')),0),
'an unproved recursion':(add('images/heart_laws.ml','\nlet rec (loops @ total) (u : t) : {u : unit | 1Z = 2Z} = loops u\n'),1),
'run.ml with one more blank':(add('images/run.ml','\n'),1),
}
for name,(go,want) in A.items():
    t=work/'attack'; shutil.rmtree(t,ignore_errors=True); t.mkdir(parents=True); shutil.copytree(base/'native',t/'native',symlinks=True); os.symlink(os.environ['REPO']+'/.tools',t/'.tools')
    go(t/'native')
    while os.getloadavg()[0]>11: time.sleep(5)
    if shutil.disk_usage(work).free<6e9: sys.exit('disk')
    r=subprocess.run([t/'native/images/build.sh'],capture_output=True,text=True,env=os.environ|{'ONLY':'' if want==0 else 'proof'}); o=(r.stdout+r.stderr)
    if 'No space' in o: sys.exit('no room')
    print('as expected' if (r.returncode!=0)==bool(want) else 'UNEXPECTED',r.returncode,name,'|',' / '.join([l[:150] for l in o.strip().split('\n') if 'Error' in l][:1] or [l[:150] for l in o.strip().split('\n')[-1:]]),flush=True); shutil.rmtree(t)
