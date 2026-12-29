"""Makes changes again on copies and says what stops each: run_changes.py BASE OUT NUMBER...   BASE is a folder with native/ whose build.sh has run.
The steps are those of build.sh: the files whose text or whose used files changed, the second statement alone, the contract, the equations, marks.py, the link, the three tests."""
import pathlib, re, shutil, subprocess, sys, os, json, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import importlib
mod = importlib.import_module(os.environ.get('CHANGES', 'changes'))
base = pathlib.Path(sys.argv[1]).resolve(); outd = pathlib.Path(sys.argv[2]).resolve(); outd.mkdir(exist_ok=True)
native = base/'native'; voxc = native/'areas/voxc'; PY = '/opt/homebrew/bin/python3'
env = {k: os.environ[k] for k in ('HOME', 'TMPDIR')} | {'PATH': '/usr/bin:/bin:/usr/sbin:/sbin:/opt/homebrew/bin', 'VOX': str(base/'.tools/vox/_install/bin/ocamlopt'), 'PYTHONDONTWRITEBYTECODE': '1', 'FIRST': '1'}
order = (native/'places/order.txt').read_text().split(); names = [o.split('/')[-1] for o in order]; own = [o for o in order if '/' not in o]
strict = '-O3 -w +228-222-226 -warn-error +228'.split()
def sh(cmd, cwd):
    r = subprocess.run([str(c) for c in cmd], cwd=cwd, env=env, capture_output=True, text=True, timeout=3000); return r.returncode, (r.stdout + r.stderr)
def one(n):
    top = outd/f'w{n}'; shutil.rmtree(top, ignore_errors=True); subprocess.run(['cp', '-Rc', str(native/'build/places'), str(top)], check=True)
    src = outd/f's{n}'; shutil.rmtree(src, ignore_errors=True); subprocess.run(['cp', '-Rc', str(native/'places'), str(src)], check=True)
    mod.apply(src, n)
    changed = {m for m in own if (src/f'{m}.ml').read_bytes() != (native/'places'/f'{m}.ml').read_bytes()}
    extra = {}  # changes of a shared file
    for m in order:
        if '/' in m and (src/('shared_'+m.split('/')[-1]+'.ml')).exists(): extra[m.split('/')[-1]] = src/('shared_'+m.split('/')[-1]+'.ml'); changed.add(m.split('/')[-1])
    text = {m: (top/f'{m}.ml').read_text() for m in names}; dirty = set()
    contract = native/'build/places/contract.ml'
    def uses(m, d): return re.search(r'\b' + d.capitalize() + r'\b', text[m])
    start = time.time()
    for o, m in zip(order, names):
        if m in changed or any(uses(m, d) for d in dirty):
            dirty.add(m)
            if m in extra: shutil.copy(extra[m], top/f'{m}.ml')
            elif m in changed: shutil.copy(src/f'{m}.ml', top/f'{m}.ml')
            text[m] = (top/f'{m}.ml').read_text()
            code, said = sh([voxc, *(strict if '/' not in o else ['-O3', '-w', '-222-228']), '-c', f'{m}.ml'], top)
            if code: return f'proof: {m}', said[:700]
    run_changed = (src/'run.ml').read_bytes() != (native/'places/run.ml').read_bytes()
    shutil.copy(src/'run.ml', top/'run.ml')
    if dirty or os.environ.get('BUILD_SH'):
        # BUILD_SH=FILE takes the contract of another build.sh, and ends there
        if other := os.environ.get('BUILD_SH'): (top/'contract.ml').write_text(re.search(r"contract\.ml <<'END'\n(.*?)\nEND\n", pathlib.Path(other).read_text(), re.S)[1] + '\n')
        code, said = sh([voxc, *strict, '-c', 'contract.ml'], top)
        if code: return 'contract', said[:700]
        if other: return 'nothing up to the contract', ''
        plain = [m for m in own if m.endswith('_plain')]
        head = contract.read_text().split('\nlet (text_as_defined ')[0]
        for m in plain:
            for w in re.findall(r'^let\[@def\] (?:rec )?([a-z_0-9]+) ', (top/f'{m}.ml').read_text(), re.M):
                if not re.search(r'[^A-Za-z_]' + m.capitalize() + r'\.' + w + '_def ', head): return f'equations: {m}.{w}', ''
        shared = [m.split('/')[-1]+'.ml' for m in order if '/' in m and not m.startswith('vox/')]
        code, said = sh([PY, '-I', native/'places/marks.py', *[f'{m}.ml' for m in own], 'contract.ml', '--', *shared], top)
        if code: return 'marks.py', said[:700]
    code, said = sh([voxc, *strict, *[f'{m}.cmx' for m in names], 'run.ml', '-o', 'places'], top)
    if code: return 'link', said[:700]
    shutil.copy(top/'places', outd/f'places{n}')
    out = []
    for t in ('examples', 'effects', 'runner_test'):
        code, said = sh([PY, '-I', native/f'places/{t}.py', top/'places'], top)
        if code: return t, said[:700]
    return 'nothing', ''
if __name__ == '__main__':
    for n in map(int, sys.argv[3:]):
        t = time.time()
        try: got = one(n)
        except Exception as e: got = ('error', repr(e))
        k = next((c for c in mod.C if c[0] == n), (n, '-', 'no change'))
        with open(outd/'results.jsonl', 'a') as f: f.write(json.dumps([n, k[1], k[2], *got, round(time.time() - t)]) + '\n')
        for d in (f'w{n}', f's{n}'): shutil.rmtree(outd/d, ignore_errors=True)
