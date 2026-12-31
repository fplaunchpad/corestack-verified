"""Checks the proofs about ../number_spec.ml: python3 -I lean/check.py [keep]. Takes no network.
../../zones/lean/translate.py writes the definitions in Lean as Defs.lean, Scales.lean and Plane.lean speak of those, and
Results.lean says word for word what has to be proved. The parts of Mathlib that .tools/mathlib-local has not built are unpacked from ~/.cache/mathlib to
build/near_proof/mathlib (about 3 GB), and removed at the end unless `keep` is given.
FILE=PATH takes another file instead of one of ours, for breaks.py. At the end ../../lean/look.py compares what the theorems and the
translated definitions say, as Lean has read them, with Said.txt. After a wanted change the new text is said.txt in the folder with the compiled files,
to be read before it is kept."""
import os, pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]
built = root/'native/build/near_proof'; to = built/'mathlib'
source = root/'.tools/mathlib-local/mathlib'; cache = pathlib.Path.home()/'.cache/mathlib'
version = (root/'.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = pathlib.Path.home()/'.elan/toolchains'/version/'bin'
PLAIN = {'propext', 'Classical.choice', 'Quot.sound'}
FILES = ('Scales', 'Plane')
def imports(path):
    out = []
    for l in open(path):
        g = re.match(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib\.[\w.]+)\s*(--.*)?$', l)
        if g: out.append(g[1])
        elif re.match(r'^(/-!|namespace|open|section|@\[expose)', l): break
    return out
def unpack():
    if (to/'done').exists(): return
    need, left = set(), [m for f in FILES if (here/f'{f}.lean').exists() for m in imports(here/f'{f}.lean')]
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
def lean(folder, name, axioms=0):
    """Checks folder/name.lean and leaves name.olean there. Returns what is wrong."""
    paths = [folder, to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
    r = subprocess.run([tools/'lean', '-j2', '-o', f'{name}.olean', f'{name}.lean'], cwd=folder, capture_output=True, text=True,
                       env=os.environ | {'LEAN_PATH': ':'.join(map(str, paths))})
    text = r.stdout+r.stderr
    found = re.findall(r'depends on axioms: \[([^\]]*)\]', text)
    good = r.returncode == 0 and not re.search('error|sorry|warning', text) and len(found) >= axioms \
        and all(set(re.split(r',\s*', f)) <= PLAIN for f in found)
    return '' if good else text or 'failed'
def looked(folder):
    """What is wrong with what Lean has read, by ../../lean/look.py. Its text is read, so that no compiled file can stand for it."""
    path = root/'native'/'lean/look.py'; look = {'__name__': 'look', '__file__': str(path)}; exec(compile(path.read_text(), str(path), 'exec'), look)
    return look['looked'](tools/'lean', [to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')], folder, ['Defs', *FILES], ['Defs'], re.findall(r'^#print axioms (\S+)', (folder/'Results.lean').read_text(), re.M), here/'Said.txt')
if __name__ == '__main__':
    unpack(); other = dict(a.split('=') for a in sys.argv[1:] if '=' in a)
    work = pathlib.Path(other.get('out', built/'lean')); shutil.rmtree(work, ignore_errors=True); work.mkdir(parents=True)
    r = subprocess.run([sys.executable, '-I', root/'native/zones/lean/translate.py', other.get('number_spec.ml', here.parent/'number_spec.ml')], capture_output=True, text=True)
    wrong = '' if r.returncode == 0 else 'not translated: '+r.stderr
    (work/'Defs.lean').write_text(r.stdout)
    for f in (*FILES, 'Results'): shutil.copy(other.get(f'{f}.lean', here/f'{f}.lean'), work/f'{f}.lean')
    results = (work/'Results.lean').read_text().count('#print axioms')
    for step in ('Defs', *FILES, 'Results'):
        wrong = wrong or lean(work, step, results if step == 'Results' else 0)
    wrong = wrong or looked(work)
    if 'keep' not in sys.argv: shutil.rmtree(to)
    if wrong: print(wrong)
    print('FAILED' if wrong else 'all proved'); sys.exit(bool(wrong))
