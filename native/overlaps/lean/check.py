"""Checks the proofs in Lean about ../area_spec.ml: python3 lean/check.py [keep] [FILE ...]. Takes no network.
translate.py writes area_spec.ml in Lean as AreaDefs.lean, and the theorems speak of that. The files of ../ground/lean are used
unchanged. The parts of Mathlib that .tools/mathlib-local has not built are unpacked from ~/.cache/mathlib to
build/overlaps_proof/mathlib (3 GB), and removed at the end unless `keep` is given. With names of files, only those are checked.
When all are, ../../lean/look.py compares what the theorems and the translated definitions say, as Lean has read them, with Said.txt. After a
wanted change the new text is said.txt in the folder with the compiled files, to be read before it is kept."""
import os, pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; built = root/'native/build/overlaps_proof'; to = built/'mathlib'
ground = root/'native/ground'; source = root/'.tools/mathlib-local/mathlib'; cache = pathlib.Path.home()/'.cache/mathlib'
version = (root/'.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = pathlib.Path.home()/'.elan/toolchains'/version/'bin'
VOX = os.environ.get('VOX', root/'.tools/vox/_install/bin/ocamlopt'); PLAIN = {'propext', 'Classical.choice', 'Quot.sound'}
OURS = ['Sums', 'Order', 'Points', 'Section', 'Strips', 'Cells', 'Laws', 'Layer', 'Results']
def imports(path):
    out = []
    for l in open(path):
        g = re.match(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib\.[\w.]+|Mathlib)\s*(--.*)?$', l)
        if g: out.append(g[1])
        elif re.match(r'^(/-!|namespace|open|section|@\[expose)', l): break
    return out
def unpack():
    if (to/'done').exists(): return
    need, left = set(), [m for f in [ground/'lean/Ellipsoid.lean', *(here/f'{f}.lean' for f in OURS if (here/f'{f}.lean').exists())] for m in imports(f)]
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
    """The translator takes Bigint, Stdlib and Ground_spec for those that it knows. Modules of ours with such a name."""
    out = []
    for d, inside, files in os.walk(root/'native'):
        if d == str(root/'native'): inside[:] = [i for i in inside if i != 'build']
        out += [os.path.join(d, f) for f in files if f.lower() in ('bigint.ml', 'bigint.mli', 'stdlib.ml', 'stdlib.mli')]
    return out
def translated(script, spec):
    r = subprocess.run([sys.executable, script, VOX, spec], capture_output=True, text=True)
    return (r.stdout, '') if r.returncode == 0 else (None, r.stderr)
def lean(folder, name):
    """Checks folder/name.lean and leaves name.olean there. Returns what is printed, and whether it is good."""
    paths = [folder, to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
    r = subprocess.run([tools/'lean', '-j2', '-o', f'{name}.olean', f'{name}.lean'], cwd=folder, capture_output=True, text=True,
        env=os.environ | {'LEAN_PATH': ':'.join(map(str, paths))})
    text = r.stdout+r.stderr
    return text, r.returncode == 0 and not re.search('error|sorry|warning', text)
def looked(folder):
    """What is wrong with what Lean has read, by ../../lean/look.py. Its text is read, so that no compiled file can stand for it."""
    path = root/'native'/'lean/look.py'; look = {'__name__': 'look', '__file__': str(path)}; exec(compile(path.read_text(), str(path), 'exec'), look)
    return look['looked'](tools/'lean', [to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')], folder, ['Defs', 'Ellipsoid', 'Ground', 'AreaDefs', *OURS], ['Defs', 'AreaDefs'], re.findall(r'^#print axioms (\S+)', (folder/'Results.lean').read_text(), re.M), here/'Said.txt')
def everything(work, spec=here.parent/'area_spec.ml', only=None, changed={}):
    """None when all is proved, and else what is wrong."""
    work.mkdir(parents=True, exist_ok=True)
    if not only or 'Defs' in only:
        for script, ml, name in ((ground/'lean/translate.py', ground/'ground_spec.ml', 'Defs'), (here/'translate.py', spec, 'AreaDefs')):
            defs, wrong = translated(script, ml)
            if defs is None: return wrong
            (work/f'{name}.lean').write_text(defs); text, good = lean(work, name)
            if not good: return f'{name}: {text}'
        for f in ('Ellipsoid', 'Ground'):
            shutil.copy(ground/f'lean/{f}.lean', work); text, good = lean(work, f)
            if not good: return f'{f}: {text}'
    for f in OURS:
        if only and f not in only: continue
        (work/f'{f}.lean').write_text(changed.get(f) or (here/f'{f}.lean').read_text()); text, good = lean(work, f)
        if f == 'Results':
            asked = len(re.findall('^#print axioms', (here/'Results.lean').read_text(), re.M)); found = re.findall(r'depends on axioms: \[([^\]]*)\]', text)
            good = good and asked == len(found) and all(set(re.split(r',\s*', x)) <= PLAIN for x in found)
        if not good: return f'{f}: {text}'
        if only and text: print(text)
    if not only: return looked(work) or None
if __name__ == '__main__':
    if own_names(): sys.exit(f'a module with a name of the library: {own_names()}')
    unpack(); wrong = everything(built/'lean', only=[a for a in sys.argv[1:] if a != 'keep'] or None)
    if 'keep' not in sys.argv: shutil.rmtree(to)
    print(wrong or 'all proved'); sys.exit(bool(wrong))
