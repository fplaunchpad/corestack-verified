"""Checks all proofs in Lean: python3 -I gamma/lean/check.py. Takes no network. Results.lean says what has to be proved.
At the end ../../lean/look.py reads the compiled files from outside, and compares what the three theorems and the translated definitions say, as Lean has
read them, with Said.txt. After a wanted change the new text is said.txt in the folder with the compiled files, to be read before it is kept.
Spi.lean of native/indices is compiled first, unchanged: the theorems here are about its `G`. What Mathlib has not
built in .tools/mathlib-local is unpacked from the archives in ~/.cache/mathlib to build/gamma/mathlib (3.3 GB), and removed
at the end unless `keep` is given. FILE=PATH takes another file of the same name instead, and out=PATH another folder, for tests."""
import os, pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; out = root / 'native/build/gamma'; to = out / 'mathlib'
source = root / '.tools/mathlib-local/mathlib'; cache = pathlib.Path.home() / '.cache/mathlib'
version = (root / '.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = pathlib.Path.home() / '.elan/toolchains' / version / 'bin'; spi = root / 'native/indices/lean/Spi.lean'
def imports(path):
    out = []
    for l in open(path):
        g = re.match(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib\.[\w.]+)\s*(--.*)?$', l)
        if g: out.append(g[1])
        elif re.match(r'^(/-!|namespace|open|section|@\[expose)', l): break
    return out
def unpack():
    need, left = set(), [m for f in (spi, here / 'Gamma.lean', here / 'Answer.lean') for m in imports(f)]
    while left:
        m = left.pop()
        if m not in need: need.add(m); left += imports(source / (m.replace('.', '/') + '.lean'))
    # several versions of a file can be in the cache: the newest is taken, and Lean checks that they fit
    pick = {}
    for f in sorted(cache.glob('*.ltar'), key=lambda f: f.stat().st_mtime):
        with open(f, 'rb') as h: g = re.search(rb'\.lake/(build|packages/\w+/\.lake/build)/lib/lean/([\w/]+)\.trace', h.read(400))
        if g and (g[1] != b'build' or g[2].decode().replace('/', '.') in need): pick[g[1], g[2]] = str(f)
    to.mkdir(parents=True, exist_ok=True); files = list(pick.values()); print(len(files), 'archives')
    for i in range(0, len(files), 400): subprocess.run([tools / 'leantar', '--jobs', '2', '-C', to, '-d', *files[i:i + 400]], check=True)
    (to / 'done').touch()
PLAIN = {'propext', 'Classical.choice', 'Quot.sound'}
def libraries(): return [to / '.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
def lean(file, made, show=True, axioms=0):
    path = [made, *libraries()]
    r = subprocess.run([tools / 'lean', '-j2', '-o', made / f'{file.stem}.olean', file], env=os.environ | {'LEAN_PATH': ':'.join(map(str, path))}, capture_output=True, text=True)
    text = r.stdout + r.stderr
    if show: print(text, end='')
    found = re.findall(r'depends on axioms: \[([^\]]*)\]', text)
    return (r.returncode == 0 and 'sorry' not in text and 'warning' not in text and len(found) >= axioms
        and all(set(re.split(r',\s*', f)) <= PLAIN for f in found))
def own_names():
    """The translator takes Bigint and Stdlib for those of the library. Modules of ours with such a name."""
    out = []
    for d, inside, files in os.walk(root/'native'):
        if d == str(root/'native'): inside[:] = [i for i in inside if i != 'build']
        out += [os.path.join(d, f) for f in files if f.lower() in ('bigint.ml', 'bigint.mli', 'stdlib.ml', 'stdlib.mli')]
    return out
def translate(ml, spec):
    vox = os.environ.get('VOX', root / '.tools/vox/_install/bin/ocamlopt')
    r = subprocess.run([sys.executable, here / 'translate.py', vox, ml], capture_output=True, text=True); spec.write_text(r.stdout); return r
def looked(made):
    """What is wrong with what Lean has read, by ../../lean/look.py. Its text is read, so that no compiled file can stand for it."""
    path = root / 'native/lean/look.py'; look = {'__name__': 'look', '__file__': str(path)}; exec(compile(path.read_text(), str(path), 'exec'), look)
    return look['looked'](tools / 'lean', libraries(), made, ['Spi', 'Gamma', 'Answer', 'Spec', 'Same'], ['Spec'], ['Same.is_right', 'Same.low', 'Same.not_low'], here / 'Said.txt')
if __name__ == '__main__':
    if own_names(): sys.exit(f'a module with a name of the library: {own_names()}')
    if not (to / 'done').exists(): unpack()
    other = dict(a.split('=') for a in sys.argv[1:] if '=' in a); made = pathlib.Path(other.get('out', out / 'lean')); made.mkdir(exist_ok=True); ours = lambda f: pathlib.Path(other.get(f.name, f))
    ok = all(lean(ours(f), made) for f in (spi, here / 'Gamma.lean', here / 'Answer.lean'))
    if ok:      # gamma_spec.ml in Lean, the proof that Answer.lean has the same definitions, and what has to be proved
        spec = made / 'Spec.lean'; r = translate(ours(here.parent / 'gamma_spec.ml'), spec); ok = r.returncode == 0 or print(r.stderr)
        ok = ok and lean(spec, made) and lean(ours(here / 'Same.lean'), made) and lean(ours(here / 'Results.lean'), made, axioms=3)
        if ok and (wrong := looked(made)): ok = False; print(wrong)
    if 'keep' not in sys.argv: shutil.rmtree(to)
    print('all proved' if ok else 'FAILED'); sys.exit(not ok)
