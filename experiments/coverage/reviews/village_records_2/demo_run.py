"""The five changes of run.ml that every step of build.sh accepts, each with an input: demo_run.py"""
import subprocess,os,pathlib
H=pathlib.Path(__file__).parent; Q=b'3 1 0 0 0 1 1 1 1 1 1 1'; A=b'0 1 0 1 1000000 0 1 1 1000000 0 0 0 7 0\n'; i,o=H/'d.in',H/'d.out'
def run(p,f=i,**e): r=subprocess.run([p,f,o],capture_output=True,env=os.environ|e); b=o.read_bytes(); return r.returncode,len(b),b[-40:],b[:60]
for c,make,name,env in (('c16',lambda f:f.write_bytes(Q+b' '*250_000_000+b' 7\n'),'d.in',{}),('c17',lambda f:f.write_bytes(b'\n'*100_000_001),'d.in',{}),('c18',lambda f:f.write_bytes(Q.replace(b' ',b',')+b',7\n'),'d.csv',{}),('c19',lambda f:f.write_bytes(Q+b' 7\n'),'d.in',{'VILLAGE_IN':'8 1 0 0 0 0 0'}),('c20',lambda f:f.write_bytes(b'\n'*75_000_100),'d.in',{})):
    f=H/name; make(f); print(c,'\n  changed',run(H/f'w/{c}/prog',f,**env),'\n  right  ',run(H/'prog0',f,**env),flush=True); f.unlink()
