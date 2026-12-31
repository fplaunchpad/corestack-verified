"""Checks the proofs about ../ground_spec.ml: python3 lean/check.py [keep]. Takes no network.
translate.py writes the definitions in Lean as Defs.lean, and Ground.lean speaks of those. The parts of Mathlib that
.tools/mathlib-local has not built are unpacked from ~/.cache/mathlib to build/ground/mathlib (3.1 GB), and removed at
the end unless `keep` is given. breaks.py needs them. At the end ../../lean/look.py compares what the theorems and the translated
definitions say, as Lean has read them, with Said.txt. After a wanted change the new text is said.txt in the folder with the compiled files,
to be read before it is kept."""
import os, pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; built = root/'native/build/ground'; to = built/'mathlib'
source = root/'.tools/mathlib-local/mathlib'; cache = pathlib.Path.home()/'.cache/mathlib'
version = (root/'.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = pathlib.Path.home()/'.elan/toolchains'/version/'bin'
VOX = os.environ.get('VOX', root/'.tools/vox/_install/bin/ocamlopt'); PLAIN = {'propext', 'Classical.choice', 'Quot.sound'}
RESULTS = 'on_ellipsoid normal_at surface_eq pixel_near area_within area_nearest sphere_between sphere_to_45 sphere_at_13'.split()
def imports(path):
    out = []
    for l in open(path):
        g = re.match(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib\.[\w.]+|Mathlib)\s*(--.*)?$', l)
        if g: out.append(g[1])
        elif re.match(r'^(/-!|namespace|open|section|@\[expose)', l): break
    return out
def unpack():
    if (to/'done').exists(): return
    need, left = set(), imports(here/'Ellipsoid.lean')
    while left:
        m = left.pop()
        if m not in need: need.add(m); left += imports(source/(m.replace('.', '/')+'.lean'))
    # Several versions of a file can be in the cache: the newest is taken, and Lean checks that they fit.
    pick = {}
    for f in sorted(cache.glob('*.ltar'), key=lambda f: f.stat().st_mtime):
        with open(f, 'rb') as h: g = re.search(rb'\.lake/(build|packages/\w+/\.lake/build)/lib/lean/([\w/]+)\.trace', h.read(400))
        if g and (g[1] != b'build' or g[2].decode().replace('/', '.') in need): pick[g[1], g[2]] = str(f)
    to.mkdir(parents=True, exist_ok=True); files = list(pick.values()); print(len(files), 'archives')
    for i in range(0, len(files), 400):
        subprocess.run([tools/'leantar', '--jobs', '2', '-C', to, '-d', *files[i:i+400]], check=True)
    (to/'done').touch()
def own_names():
    """The translator takes Bigint and Stdlib for those of the library. Modules of ours with such a name."""
    out = []
    for d, inside, files in os.walk(root/'native'):
        if d == str(root/'native'): inside[:] = [i for i in inside if i != 'build']
        out += [os.path.join(d, f) for f in files if f.lower() in ('bigint.ml', 'bigint.mli', 'stdlib.ml', 'stdlib.mli')]
    return out
def translate(spec):
    """The definitions in Lean, or None and the reason."""
    r = subprocess.run([sys.executable, here/'translate.py', VOX, spec], capture_output=True, text=True)
    return (r.stdout, '') if r.returncode == 0 else (None, r.stderr)
def run(folder, *words):
    paths = [folder, to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
    return subprocess.run([tools/'lean', *words], cwd=folder, capture_output=True, text=True,
                          env=os.environ | {'LEAN_PATH': ':'.join(map(str, paths))})
def lean(folder, name):
    """Checks folder/name.lean and leaves name.olean there. Returns what is wrong."""
    r = run(folder, '-j2', '-o', f'{name}.olean', f'{name}.lean')
    text = r.stdout+r.stderr
    return text if r.returncode or 'error' in text or 'sorry' in text or 'warning' in text else ''
def axioms(folder, results=here/'Results.lean'):
    """The proofs rest on the three axioms of Lean and Mathlib alone. Returns what is wrong."""
    (folder/'Axioms.lean').write_text('import Sphere\n'+results.read_text()+''.join(f'#print axioms Ground.{r}\n' for r in RESULTS))
    r = run(folder, 'Axioms.lean')
    text = r.stdout+r.stderr; found = re.findall(r'depends on axioms: \[([^\]]*)\]', text)
    good = r.returncode == 0 and len(found) == len(RESULTS) and all(set(re.split(r',\s*', f)) <= PLAIN for f in found)
    return '' if good else text
def looked(folder):
    """What is wrong with what Lean has read, by ../../lean/look.py. Its text is read, so that no compiled file can stand for it."""
    path = root/'native'/'lean/look.py'; look = {'__name__': 'look', '__file__': str(path)}; exec(compile(path.read_text(), str(path), 'exec'), look)
    return look['looked'](tools/'lean', [to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')], folder, ['Defs', 'Ellipsoid', 'Ground', 'Sphere'], ['Defs'], [f'Ground.{r}' for r in RESULTS], here/'Said.txt')
if __name__ == '__main__':
    if own_names(): sys.exit(f'a module with a name of the library: {own_names()}')
    unpack(); work = built/'lean'; shutil.rmtree(work, ignore_errors=True); work.mkdir(parents=True)
    defs, wrong = translate(here.parent/'ground_spec.ml')
    if defs is None: sys.exit(wrong)
    (work/'Defs.lean').write_text(defs)
    for f in ('Ellipsoid', 'Ground', 'Sphere'): shutil.copy(here/f'{f}.lean', work)
    for step in ('Defs', 'Ellipsoid', 'Ground', 'Sphere'):
        wrong = lean(work, step)
        if wrong: print(wrong); sys.exit(f'{step}.lean FAILED')
    wrong = axioms(work) or looked(work)
    if 'keep' not in sys.argv: shutil.rmtree(to)
    if wrong: print(wrong); sys.exit('other statements or axioms')
    print('proved:', ', '.join(RESULTS))
