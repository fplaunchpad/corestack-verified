"""fast.py NUMBER...  makes each change on a copy (clone) of the built base, compiles from the first changed file on, then the contract and words.ml with the text of
build.sh, then (code and alike changes) links and runs examples.py and runner_test.py. One line a change in work/results.tsv."""
import sys, os, subprocess, shutil, time, re, pathlib
import changes
H = pathlib.Path(__file__).resolve().parent; B = H/'base/native'; OUT = B/'build/grids'
order = [m for m in (B/'grids/order.txt').read_text().split()]
env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', TMPDIR=str(H/'tmp'), PATH='/opt/homebrew/bin:/usr/bin:/bin')
voxc = str(B/'areas/voxc'); strict = '-O3 -w +228-222 -warn-error +228'.split()
def sh(cmd, cwd, t=1500):
    try: r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=t)
    except subprocess.TimeoutExpired: return 99, 'time'
    return r.returncode, (r.stdout + r.stderr)
def build(d, src, first=None):
    started = False
    for m in order:
        b = m.split('/')[-1]
        if '/' in m: continue
        if not started and (src/(b+'.ml')).read_bytes() == (B/'grids'/(b+'.ml')).read_bytes(): continue
        started = True; shutil.copy(src/(b+'.ml'), d/(b+'.ml')); c, o = sh([voxc, *strict, '-c', b+'.ml'], d)
        if c: return b, o
    return None, ''
def brief(o): return re.sub(r'\s+', ' ', o)[:300]
def one(n, tests=True, keep=False, edit=None):
    t = time.time(); d = H/f'work/b{n}'; s = H/f'work/s{n}'
    for x in (d, s): shutil.rmtree(x, ignore_errors=True)
    subprocess.run(['cp','-cR',str(OUT),str(d)],check=True); subprocess.run(['cp','-cR',str(B/'grids'),str(s)],check=True)
    (edit or (lambda s: changes.apply(n, str(s))))(s); res = []
    f, o = build(d, s)
    if f: res.append(f'proof:{f}: {brief(o)}')
    else:
        runml = (s/'run.ml').read_bytes() != (B/'grids/run.ml').read_bytes()
        if runml: res.append('checksum of run.ml'); shutil.copy(s/'run.ml', d/'run.ml')
        else:
            c, o = sh([voxc, *strict, '-c', 'contract.ml'], d); res.append('contract ' + ('ok' if not c else 'FAILS ' + brief(o)))
            c, o = sh([voxc, *strict, '-c', 'words.ml'], d); res.append('words ' + ('ok' if not c else 'FAILS ' + brief(o)))
        if tests:
            c, o = sh([voxc, *strict, *[m.split('/')[-1]+'.cmx' for m in order], 'run.ml', '-o', 'grids'], d)
            if c: res.append('link FAILS ' + brief(o))
            else:
                c, o = sh(['/opt/homebrew/bin/python3','-I','-B',str(B/'grids/examples.py'),str(d/'grids')], d); res.append(f'examples {c}: {brief(o[-250:])}')
                c, o = sh(['/opt/homebrew/bin/python3','-I','-B',str(B/'grids/runner_test.py'),str(d/'grids')], d, 1500); w=[l[:140] for l in o.split('\n') if l.startswith('WRONG')]; res.append(f'runner {c}: {len(w)} wrong {w[:3]} {brief(o[-120:])}')
    if not keep:
        for x in (d, s): shutil.rmtree(x, ignore_errors=True)
    line = f'{n}\t{changes.C[n][0] if n in changes.C else "x"}\t{time.time()-t:.0f}s\t' + ' | '.join(res); print(line, flush=True)
    with open(H/'work/results.tsv','a') as g: g.write(line + '\n')
if __name__ == '__main__':
    for a in sys.argv[1:]: one(int(a))
