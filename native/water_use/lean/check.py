"""Checks the proofs in Lean: python3 -I water_use/lean/check.py. Takes no network.
air.ml is written in Lean by translate.py, Air.lean proves what its numbers are, and Results.lean says what has to be
proved. What Mathlib has not built in .tools/mathlib-local is unpacked from the archives in ~/.cache/mathlib to
build/water_use/mathlib, and removed at the end unless `keep` is given. FILE=PATH takes another file instead, for tests.
At the end ../../lean/look.py compares what the theorems and the translated definitions say, as Lean has read them, with Said.txt. After a wanted change
the new text is said.txt in the folder with the compiled files, to be read before it is kept."""
import os, pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; out = root / 'native/build/water_use'; to = out / 'mathlib'
source = root / '.tools/mathlib-local/mathlib'; cache = pathlib.Path.home() / '.cache/mathlib'
version = (root / '.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = pathlib.Path.home() / '.elan/toolchains' / version / 'bin'
USED = ['Mathlib.Tactic', 'Mathlib.Analysis.Complex.ExponentialBounds']
PLAIN = {'propext', 'Classical.choice', 'Quot.sound'}
# Words that could change how a later line is read, or take a step without a proof. They are searched in the text, in comments too.
WORDS = re.compile(r"\b(macro\w*|notation\d?|syntax|declare_syntax_cat|infix[lr]?|prefix|postfix|binder_predicate|elab\w*|simproc\w*|unif_hint|instance|attribute|deriving|"
    r"sorry|admit|axiom|constant|opaque|unsafe|partial|native_decide|ofReduceBool|implemented_by|extern|csimp|initialize|builtin_\w+|set_option|run_\w+|"
    r"scoped|local|export|include|omit|universe|meta|public|private|_root_|quot_precheck)\b|@\[|#(?=[a-z])(?!print axioms \w+$)", re.M)
HEAD = {'Spec.lean': ['import Mathlib.Tactic', 'namespace Vox', 'end Vox'],
    'Air.lean': ['import Spec', 'import Mathlib.Analysis.Complex.ExponentialBounds', 'namespace Air', 'open Real', 'end Air'], 'Results.lean': ['import Air']}
def words(name, text):
    """What stands in a file that should not: a word of WORDS, or an import, an `open` or a `namespace` that is not in HEAD."""
    bad = [m[0] for m in WORDS.finditer(text)]; lines = [l.strip() for l in text.split('\n')]
    head = [l for l in lines if re.match(r'(import|namespace|section|open|end)\b', l)]
    if head != HEAD[name] or len(re.findall(r'\bopen\b', text)) != ('open Real' in head): bad.append(f'the lines {head}')
    if name == 'Air.lean' and not text.rstrip().endswith('end Air'): bad.append('something behind the namespace')
    if bad: print(f'error: {name} has', ', '.join(bad))
    return not bad
def imports(path):
    found = []
    for l in open(path):
        g = re.match(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib\.[\w.]+)\s*(--.*)?$', l)
        if g: found.append(g[1])
        elif re.match(r'^(/-!|namespace|open|section|@\[expose)', l): break
    return found
def unpack():
    need, left = set(), list(USED)
    while left:
        m = left.pop()
        if m not in need: need.add(m); left += imports(source / (m.replace('.', '/') + '.lean'))
    pick = {}           # several versions of a file can be in the cache: the newest is taken, and Lean checks that they fit
    for f in sorted(cache.glob('*.ltar'), key=lambda f: f.stat().st_mtime):
        with open(f, 'rb') as h: g = re.search(rb'\.lake/(build|packages/\w+/\.lake/build)/lib/lean/([\w/]+)\.trace', h.read(400))
        if g and (g[1] != b'build' or g[2].decode().replace('/', '.') in need): pick[g[1], g[2]] = str(f)
    to.mkdir(parents=True, exist_ok=True); files = list(pick.values()); print(len(files), 'archives')
    for i in range(0, len(files), 400): subprocess.run([tools / 'leantar', '--jobs', '2', '-C', to, '-d', *files[i:i + 400]], check=True)
    (to / 'done').touch()
def lean(file, made, axioms=0):
    path = [made, to / '.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
    r = subprocess.run([tools / 'lean', '-j2', '--root', file.resolve().parent, '-o', made / f'{file.stem}.olean', file.resolve()], cwd=made, env=os.environ | {'LEAN_PATH': ':'.join(map(str, path))}, capture_output=True, text=True)
    text = r.stdout + r.stderr; print(text, end='')
    found = re.findall(r'depends on axioms: \[([^\]]*)\]', text)
    return (r.returncode == 0 and 'sorry' not in text and 'warning' not in text and len(found) == axioms
        and all(set(re.split(r',\s*', f)) <= PLAIN for f in found))
def looked(folder, results):
    """What is wrong with what Lean has read, by ../../lean/look.py. Its text is read, so that no compiled file can stand for it."""
    path = root / 'native' / 'lean/look.py'; look = {'__name__': 'look', '__file__': str(path)}; exec(compile(path.read_text(), str(path), 'exec'), look)
    wrong = look['looked'](tools / 'lean', [to / '.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')], folder, ['Spec', 'Air', 'Results'], ['Spec'], re.findall(r'^#print axioms (\S+)', results.read_text(), re.M), here / 'Said.txt')
    if wrong: print('error:', wrong)
    return not wrong
if __name__ == '__main__':
    if not (to / 'done').exists(): unpack()
    made = out / 'lean'; made.mkdir(exist_ok=True); other = dict(a.split('=') for a in sys.argv[1:] if '=' in a)
    file = lambda n, d=here: pathlib.Path(other.get(n, d / n))
    spec = made / 'Spec.lean'; r = subprocess.run([sys.executable, here / 'translate.py', root / '.tools/vox/_install/bin/ocamlopt', file('air.ml', here.parent)], capture_output=True, text=True)
    spec.write_text(r.stdout); print(r.stderr, end='')
    ok = r.returncode == 0 and all([words('Spec.lean', r.stdout), *(words(n, file(n).read_text()) for n in ('Air.lean', 'Results.lean'))])
    ok = ok and lean(spec, made) and lean(file('Air.lean'), made) and lean(file('Results.lean'), made, axioms=4) and looked(made, file('Results.lean'))
    if 'keep' not in sys.argv: shutil.rmtree(to)
    print('all proved' if ok else 'FAILED'); sys.exit(not ok)
