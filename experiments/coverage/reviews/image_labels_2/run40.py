"""run40.py COPY OUTDIR ID... : applies one change after the other to COPY (from PRISTINE), brings the checksums of model.py and run.ml in build.sh up to date, runs build.sh and then the second program."""
import sys, pathlib, shutil, subprocess, hashlib, os, re, time
O = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(O)); import patches
copy, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]); pristine = O / 'C/native/image_labels'; here = copy / 'native/image_labels'; out.mkdir(exist_ok=True)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for i, g, what, subs in patches.C:
    if len(sys.argv) > 3 and i not in sys.argv[3:]: continue
    for f in pristine.iterdir():
        if f.is_file(): shutil.copy2(f, here / f.name)
    miss = []
    for f, old, new in subs:
        t = (here / f).read_text(); n = t.count(old)
        if not n: miss.append((f, old[:80]))
        (here / f).write_text(t.replace(old, new))
    b = here / 'build.sh'; t = b.read_text()
    for f in ('model.py', 'run.ml'): t = t.replace(sha(pristine / f), sha(here / f))
    b.write_text(t)
    if miss: print(i, 'NOT FOUND', miss, flush=True); continue
    t0 = time.time(); p = subprocess.run(['./native/image_labels/build.sh'], cwd=copy, capture_output=True, text=True); log = p.stdout + p.stderr; (out / f'{i}.log').write_text(log)
    prog = copy / 'native/build/image_labels/image_labels'; second = 'no program'
    if prog.exists() and p.returncode:
        q = subprocess.run([os.environ['PY'], 'native/image_labels/against_reference.py', '4', '2000'], cwd=copy, capture_output=True, text=True); second = (q.stdout.strip().split('\n')[-1] or q.stderr[-200:]); (out / f'{i}.second').write_text(q.stdout + q.stderr)
    print(i, g, '|', what, '| exit', p.returncode, f'{time.time() - t0:.0f}s |', log.strip().split('\n')[-1][:200], '| second:', second, flush=True)
