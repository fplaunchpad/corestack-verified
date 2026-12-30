"""Applies add/ to a fresh copy of native and runs its build.sh, ONLY=proof or in full."""
import os, pathlib, shutil, subprocess, sys
N=pathlib.Path(__file__).resolve().parent.parent; R=N/'build/r_pack'; shutil.rmtree(R,ignore_errors=True); T=R/'native'; T.mkdir(parents=True)
for d in N.iterdir():
    if d.name in ('build','zz_review'): continue
    (shutil.copytree if d.is_dir() else shutil.copy)(d,T/d.name)
root=N.parent; (R/'.tools').symlink_to((root/'.tools').resolve())
if (root/'reference').exists(): (R/'reference').symlink_to(root/'reference')
subprocess.run([sys.executable,N/'zz_review/add/apply.py',T],check=True)
print((T/'pattern_engine/order.txt').read_text().split()[-7:])
if 'apply' in sys.argv: sys.exit()
e=dict(os.environ,OTHER_VOX='1',ONLY=os.environ.get('ONLY','')); r=subprocess.run(['bash','pattern_engine/build.sh'],cwd=T,env=e,capture_output=True,text=True); print(r.returncode,(r.stdout+r.stderr)[-6000:])
