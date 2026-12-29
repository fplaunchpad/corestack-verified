"""drive.py CHANGES BASE N ...  each change on a fresh copy of BASE, then build.sh; the last lines go to log/N.txt and a line to results.txt"""
import os
import sys, os, subprocess, shutil, pathlib, time
mod, base = sys.argv[1], pathlib.Path(sys.argv[2]).resolve(); O = pathlib.Path(__file__).parent; log = O / 'log'; log.mkdir(exist_ok=True)
for n in sys.argv[3:]:
    w = O / f'w{os.getpid()}'; shutil.rmtree(w, ignore_errors=True); w.mkdir()
    shutil.copytree(base / 'native', w / 'native', symlinks=True, ignore=lambda d, l: [x for x in l if x == 'build' and d.endswith('/native')]); os.symlink(os.environ['REPO']+'/.tools', w / '.tools')
    p = subprocess.run([sys.executable, mod, w, n], capture_output=True, text=True); t = time.time()
    if p.returncode: open(O / 'results.txt', 'a').write(f'{n}\tPATCH\t{p.stdout.strip()[:200]}\n'); continue
    with open(log / f'{n}.txt', 'w') as f: r = subprocess.run(['./build.sh'], cwd=w / 'native/village_indicators', stdout=f, stderr=subprocess.STDOUT, env=os.environ | {'PYTHONDONTWRITEBYTECODE': '1'})
    tail = ' | '.join((log / f'{n}.txt').read_text(errors='replace').split('\n')[4:12])[:300]
    open(O / 'results.txt', 'a').write(f'{n}\t{r.returncode}\t{time.time()-t:.0f}s\t{tail}\n'); keep = O / f'bin'; keep.mkdir(exist_ok=True)
    shutil.rmtree(w)
