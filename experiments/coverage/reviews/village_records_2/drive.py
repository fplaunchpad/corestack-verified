"""drive.py BASE WORK RES NAME... : makes each change on a copy, and says which stage of the build stops it.
Stages: the files in their order (words_ says which), then contract, words, letters, premises, each alone; examples; effects; runner_test."""
import subprocess, sys, pathlib, shutil, json, os, fcntl, time
HERE = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(HERE)); import changes
base, work, res = map(lambda p: pathlib.Path(p).resolve(), sys.argv[1:4])
VR = base / 'native/village_records'; OUT = base / 'native/build/village_records'; VOXC = base / 'native/areas/voxc'
env = os.environ | {'VOX': str(base / '.tools/vox/_install/bin/ocamlopt'), 'PYTHONDONTWRITEBYTECODE': '1', 'FIRST': '1'}
order = [m for m in (VR / 'order.txt').read_text().split() if '/' not in m]; shared = [m.split('/')[1] for m in (VR / 'order.txt').read_text().split() if '/' in m]
code = order[:order.index('text_laws')]
FL = '-O3 -w +228-222 -warn-error +228'.split()
def sh(cmd, cwd, t=600):
    t0 = time.time()
    try: r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=t); return r.returncode, (r.stdout + r.stderr), time.time() - t0
    except subprocess.TimeoutExpired: return -99, 'time', t
for name in sys.argv[4:]:
    d = work / name; shutil.rmtree(d, ignore_errors=True); shutil.copytree(VR, d, ignore=shutil.ignore_patterns('against_reference.py'))
    changes.apply(name, d)
    for s in shared:
        for e in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            if (OUT / f'{s}.{e}').exists(): shutil.copy(OUT / f'{s}.{e}', d)
    r = {'name': name, 'note': changes.C[name][1]}; failed = None
    for m in order:
        c, o, _ = sh([VOXC, *FL, '-c', m + '.ml'], d)
        if c: failed = m; r['stops'] = m; r['said'] = o[:700]; break
    if failed is None:
        for m in ('contract', 'words', 'letters', 'premises'):
            shutil.copy(OUT / f'{m}.ml', d); c, o, _ = sh([VOXC, *FL, '-c', m + '.ml'], d); r[m] = 'ok' if c == 0 else o[:500]
    if failed is None or failed not in code:
        c, o, _ = sh([VOXC, *FL, *[f'{s}.cmx' for s in shared], *[f'{m}.cmx' for m in code], 'run.ml', '-o', 'prog'], d); r['link'] = 'ok' if c == 0 else o[:500]
        if c == 0:
            for t in ('examples', 'effects') + (('runner_test',) if name[0] != 'a' else ()):
                with open(work / 'lock', 'w') as l:
                    if t == 'runner_test': fcntl.flock(l, fcntl.LOCK_EX)
                    c, o, s = sh(['/opt/homebrew/bin/python3', '-I', '-B', t + '.py', './prog'], d, 1500); r[t] = 'ok' if c == 0 else o[:900]; r[t + '_s'] = round(s)
    (res / f'{name}.json').write_text(json.dumps(r, indent=1)); print(name, r.get('stops'), {k: (r[k] if r[k] == 'ok' else 'FAILS') for k in ('contract', 'words', 'letters', 'premises', 'link', 'examples', 'effects', 'runner_test') if k in r}, r.get('runner_test_s'), flush=True)
    for p in d.glob('*.cm*'): p.unlink()
    for p in d.glob('*.o'): p.unlink()
