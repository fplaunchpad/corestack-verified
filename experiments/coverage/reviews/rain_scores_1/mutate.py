"""mutate.py [POOL=n] NAME ...: builds changed copies of native/rain_scores with the whole of build.sh and says how each ends. Runs inside the sandbox of there.py, or anywhere with .tools."""
import hashlib, os, pathlib, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; sys.path.insert(0, str(here)); import changes
work = (pathlib.Path('/dev/shm') if os.path.isdir('/dev/shm') else pathlib.Path(os.environ.get('TMPDIR', '/tmp'))) / os.environ.get('WORK', 'rs1'); work.mkdir(exist_ok=True)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def one(name):
    root = work / name; shutil.rmtree(root, ignore_errors=True); shutil.copytree(native, root / 'native', symlinks=True, ignore=shutil.ignore_patterns('build', 'review_rs1', '__pycache__')); os.symlink(native.parent / '.tools', root / '.tools')
    if (native.parent / 'experiments').exists(): os.symlink(native.parent / 'experiments', root / 'experiments')
    if (native.parent / 'reference').exists(): os.symlink(native.parent / 'reference', root / 'reference')
    d = root / 'native/rain_scores'; old = {p: sha(p) for p in [*d.glob('*.py'), *d.glob('*.ml'), *d.glob('lean/*')] if p.is_file()}
    for file, a, b, *every in changes.ALL[name]:
        p = d / file; t = p.read_text(); n = t.count(a)
        if not n or n > 1 and not every: shutil.rmtree(root); return name, f'TEXT {n} times in {file}: {a[:90]}', 0
        p.write_text(t.replace(a, b))
    b = d / 'build.sh'; t = b.read_text()
    for p, s in old.items():
        if sha(p) != s: t = t.replace(s, sha(p))
    b.write_text(t); start = time.time(); r = subprocess.run([str(b)], capture_output=True, text=True, stdin=subprocess.DEVNULL)
    said = r.stdout + r.stderr; (work / f'{name}.log').write_text(said); 
    prog = d.parent / 'build/rain_scores/rain_scores'
    if prog.exists(): said_ = subprocess.run([sys.executable, '-B', str(here / 'more_examples.py'), str(prog)], capture_output=True, text=True); said += '\nMORE ' + (said_.stdout + said_.stderr)[-900:]
    if 'keep' not in sys.argv: shutil.rmtree(root)
    return name, (f'ACCEPTED' if r.returncode == 0 else 'refused'), time.time() - start, said
def short(said):
    l = [x for x in said.split('\n') if x.strip()]; i = next((k for k, x in enumerate(l) if re.search(r'^File "|Error|WRONG|not as by hand', x)), max(0, len(l) - 6)); return '\n'.join('    ' + x[:230] for x in l[i:i + 14] + [y for y in l[i + 14:] if y.startswith(('MORE', 'WRONG |', 'more ex'))])
if __name__ == '__main__':
    pool = 6; names = []
    for a in sys.argv[1:]:
        if a.startswith('POOL='): pool = int(a[5:])
        elif a != 'keep': names.append(a)
    names = names or list(changes.ALL)
    with ThreadPoolExecutor(pool) as ex:
        for r in ex.map(one, names): print(f'=== {r[0]}: {r[1]} {r[2]:.0f} s' + ('' if len(r) < 4 else '\n' + short(r[3])), flush=True)
