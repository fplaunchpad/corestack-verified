"""Checks the proofs about ../bounds_spec.ml: python3 -I lean/check.py [keep] [NAME=PATH ...]. Takes no network.
The definitions of ../../ground/ground_spec.ml and after them those of ../bounds_spec.ml are written in Lean by ../../ground/lean/translate.py as
Defs.lean. Bounds.lean speaks of those, with Ellipsoid.lean and Ground.lean of ../../ground/lean, and Results.lean says word for word what has to be
proved. The parts of Mathlib that .tools/mathlib-local has not built are unpacked from ~/.cache/mathlib to build/forest_maps_lean/mathlib (about 3 GB),
and removed at the end unless `keep` is given. NAME=PATH takes another file for one of ours, and out=PATH another folder, for breaks.py.
At the end ../../lean/look.py compares what the theorems and the translated definitions say, as Lean has read them, with Said.txt. After a wanted change
the new text is said.txt in the folder with the compiled files, to be read before it is kept."""
import os, pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; ground = root/'native/ground'
built = root/'native/build/forest_maps_lean'; to = built/'mathlib'
source = root/'.tools/mathlib-local/mathlib'; cache = pathlib.Path.home()/'.cache/mathlib'
version = (root/'.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = pathlib.Path.home()/'.elan/toolchains'/version/'bin'; VOX = os.environ.get('VOX', root/'.tools/vox/_install/bin/ocamlopt')
PLAIN = {'propext', 'Classical.choice', 'Quot.sound'}
FILES = {'Ellipsoid': ground/'lean/Ellipsoid.lean', 'Ground': ground/'lean/Ground.lean', 'Bounds': here/'Bounds.lean', 'Results': here/'Results.lean'}
# translate.py reads `&&` and comparisons in a definition that is true or false. bounds_spec.ml also has `||`, `not` and such definitions in others:
# these four changes, in a copy, make it read them. Where a truth is asked for, a name that stands for a number is refused as before.
MORE = [("pathlib.Path(__file__).resolve().parents[2]", f"pathlib.Path({str(root/'native')!r})"),
    ("        if f == '&&' and len(a) == 2: return", "        if f == '||' and len(a) == 2: return f'({truth(a[0], local)} ∨ {truth(a[1], local)})'\n"
     "        if f == 'not' and len(a) == 1: return f'(¬ {truth(a[0], local)})'\n"
     "        if made.get(f) == ('truth', len(a)): return f'({f} {\" \".join(term(x, local) for x in a)})'\n"
     "        if f == '&&' and len(a) == 2: return"),
    ("made[f] = -1; return out", "made[f] = ('truth', len(args)); return out"),
    ("x in ('mod', 'if', 'let')", "x in ('mod', 'if', 'let', 'not')")]
def imports(path):
    out = []
    for l in open(path):
        g = re.match(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib\.[\w.]+)\s*(--.*)?$', l)
        if g: out.append(g[1])
        elif re.match(r'^(/-!|namespace|open|section|@\[expose)', l): break
    return out
def unpack():
    if (to/'done').exists(): return
    need, left = set(), [m for f in FILES.values() for m in imports(f)]
    while left:
        m = left.pop()
        if m not in need: need.add(m); left += imports(source/(m.replace('.', '/')+'.lean'))
    # Several versions of a file can be in the cache: the newest is taken, and Lean checks that they fit.
    pick = {}
    for f in sorted(cache.glob('*.ltar'), key=lambda f: f.stat().st_mtime):
        with open(f, 'rb') as h: g = re.search(rb'\.lake/(build|packages/\w+/\.lake/build)/lib/lean/([\w/]+)\.trace', h.read(400))
        if g and (g[1] != b'build' or g[2].decode().replace('/', '.') in need): pick[g[1], g[2]] = str(f)
    to.mkdir(parents=True, exist_ok=True); files = list(pick.values()); print(len(files), 'archives')
    for i in range(0, len(files), 400): subprocess.run([tools/'leantar', '--jobs', '2', '-C', to, '-d', *files[i:i+400]], check=True)
    (to/'done').touch()
def translated(work, spec):
    """The definitions in Lean, or None and the reason. Each file has to begin with the modules that it may open, and opens no others."""
    first, rest = (ground/'ground_spec.ml').read_text(), spec.read_text(); opened = 'open Bigint\nopen Ground_spec\n'
    if len(re.findall(r'\bopen\b', first)) != 1 or rest.count(opened) != 1 or len(re.findall(r'^open |\bopen!|\blet open\b|\bmodule\b|\binclude\b', rest, re.M)) != 2: return None, 'other modules are opened'
    (work/'both_spec.ml').write_text(first + rest.replace(opened, ''))
    reader = (ground/'lean/translate.py').read_text()
    for old, new in MORE:
        if reader.count(old) != 1: return None, f'translate.py has changed: {old!r}'
        reader = reader.replace(old, new)
    (work/'translate_more.py').write_text(reader)
    r = subprocess.run([sys.executable, '-I', work/'translate_more.py', VOX, work/'both_spec.ml'], capture_output=True, text=True)
    return (r.stdout, '') if r.returncode == 0 else (None, 'not translated: ' + r.stderr)
def lean(folder, name, axioms=0):
    """Checks folder/name.lean and leaves name.olean there. Returns what is wrong."""
    paths = [folder, to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
    r = subprocess.run([tools/'lean', '-j2', '-o', f'{name}.olean', f'{name}.lean'], cwd=folder, capture_output=True, text=True, env=os.environ | {'LEAN_PATH': ':'.join(map(str, paths))})
    text = r.stdout+r.stderr; found = re.findall(r'depends on axioms: \[([^\]]*)\]', text)
    good = r.returncode == 0 and not re.search('error|sorry|warning', text) and len(found) >= axioms and all(set(re.split(r',\s*', f)) <= PLAIN for f in found)
    return '' if good else text or 'failed'
def looked(folder):
    """What is wrong with what Lean has read, by ../../lean/look.py. Its text is read, so that no compiled file can stand for it."""
    path = root/'native'/'lean/look.py'; look = {'__name__': 'look', '__file__': str(path)}; exec(compile(path.read_text(), str(path), 'exec'), look)
    return look['looked'](tools/'lean', [to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')], folder, ['Defs', 'Ellipsoid', 'Ground', 'Bounds'], ['Defs'], ['Forest.'+x for x in re.findall(r'^#print axioms (\S+)', (folder/'Results.lean').read_text(), re.M)], here/'Said.txt')
if __name__ == '__main__':
    other = {k: pathlib.Path(v) for k, _, v in (a.partition('=') for a in sys.argv[1:]) if v}; unpack()
    work = other.get('out', built/'lean'); shutil.rmtree(work, ignore_errors=True); work.mkdir(parents=True)
    defs, wrong = translated(work, other.get('bounds_spec.ml', here.parent/'bounds_spec.ml'))
    if defs: (work/'Defs.lean').write_text(defs)
    for f, p in FILES.items(): shutil.copy(other.get(f'{f}.lean', p), work/f'{f}.lean')
    results = (work/'Results.lean').read_text().count('#print axioms')
    for step in ('Defs', *FILES): wrong = wrong or lean(work, step, results if step == 'Results' else 0)
    wrong = wrong or looked(work)
    if 'keep' not in sys.argv: shutil.rmtree(to)
    if wrong: print(wrong)
    print('FAILED' if wrong else f'{results} results proved'); sys.exit(bool(wrong))
