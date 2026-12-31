"""Checks the proofs about ../sphere_spec.ml: python3 -I lean/check.py [keep] [NAME=PATH ...]. Takes no network.
Lean is the one in .elan of the home that the system has for this user, not of HOME, and has to have the known checksum. It gets no settings but
LEAN_PATH.
../../ground/lean/translate.py writes the definitions of ../sphere_spec.ml in Lean as Defs.lean, and words.py those words in
Words.lean that the contract in ../build.sh has too. The words of Words.lean are compared with those in build/places/contract.ml, the text that Vox
has checked, so build.sh has to run first. Asked.lean says of those, word for word, what has to
be proved, and is compiled before the file of the proofs, Sphere.lean. Results.lean joins the two. ../../lean/look.py then reads the
compiled files as data, gives them to the kernel of Lean again, and compares what the theorems, the statements and the definitions of Defs.lean and Words.lean say, as Lean
has read them, with Said.txt. So a comment, a notation or a name that means something else than it seems to mean is refused, and a file of the proofs that
changes the language cannot change what is asked. After a wanted change the new text is said.txt in the folder with the compiled files, to be read before it
is kept. `refused` is a second line before this one: it lets no such change in.
The parts of Mathlib that .tools/mathlib-local has not built are unpacked from ~/.cache/mathlib to build/places_lean/mathlib (about 3 GB), and removed
at the end unless `keep` is given. NAME=PATH takes another file for one of ours or for contract.ml, and out=PATH another folder, for breaks.py."""
import hashlib, os, pathlib, pwd, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; ground = root/'native/ground'
built = root/'native/build/places_lean'; to = built/'mathlib'
source = root/'.tools/mathlib-local/mathlib'; home = pathlib.Path(pwd.getpwuid(os.getuid()).pw_dir); cache = home/'.cache/mathlib'
version = (root/'.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = home/'.elan/toolchains'/version/'bin'; VOX = os.environ.get('VOX', root/'.tools/vox/_install/bin/ocamlopt')
# Lean, leantar, the libraries that they load, and the compiled files of Init, Std and Lean. For Mathlib another sum is said and is no error, as the
# cache takes in other versions.
LEAN, MATHLIB = 'bd867390babf59cabb29112ad34f3b004cf6c940f320cdc0f420e613f3fffa96', '2dbebb62d804d615b25b8ea617170593887a8b7e75a66d5af6800803e781b932'
# The compiler reads sphere_spec.ml for translate.py. Another one than this needs OTHER_VOX=1, as in build.sh.
READER = '9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0'
STATEMENTS = ['Asked.whole_range', 'Asked.found_sure', 'Asked.found_close', 'Asked.found_one', 'Asked.found_low', 'Asked.nearest_right', 'Asked.step_grows']
FILES = {'Asked': here/'Asked.lean', 'Sphere': here/'Sphere.lean', 'Results': here/'Results.lean'}
def imports(path):
    out = []
    for l in open(path):
        g = re.match(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib\.[\w.]+)\s*(--.*)?$', l)
        if g: out.append(g[1])
        elif re.match(r'^(/-!|namespace|open|section|@\[expose)', l): break
    return out
def checksum(top, *patterns):
    """One sum for the names and the bytes of the files below `top`."""
    all_ = hashlib.sha256()
    for f in sorted({f for p in patterns for f in top.glob(p) if f.is_file()}):
        with open(f, 'rb') as h: all_.update(f'{f.relative_to(top)} {hashlib.file_digest(h, "sha256").hexdigest()}\n'.encode())
    return all_.hexdigest()
MADE = r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|local|scoped|public|meta)\s+)*(?:def|abbrev|theorem|lemma|opaque|structure|class|inductive|irreducible_def|alias)\s+([^\s:({\[]+)'
NOTATION = r'^local notation "[Kε]" => [^"\n]*$'
def refused(name, text, names):
    """What in one of our files could change how a text is read, or give a translated name another meaning."""
    text = re.sub(r'/-.*?-/|--[^\n]*', '', re.sub(NOTATION, '', text, flags=re.M), flags=re.S)
    for m in re.finditer(MADE, text, re.M):
        if (last := m[1].split('.')[-1]) in names: return f'{name}.lean defines {m[1]}, and {last} is a translated name'
    # A quote could hide a comment, or the end of one, from the line above.
    if m := re.search(r'["«#]|@\s*\[|\b(?:notation3?|infix[lr]?|prefix|postfix|macro\w*|syntax|\w*elab\w*|instance|attribute|axiom|run_\w+|declare_\w+|register_\w+|builtin_\w+|initialize|unsafe|extern|implemented_by|csimp|set_option|binder_predicate|Lean|Elab|Meta|IO)\b', text):
        return f'{name}.lean may not say {m[0]}'
    if name in ('Asked', 'Results') and re.search(r'^\s*(?:open|namespace|export|section|variable|universe)\b', text, re.M): return f'{name}.lean opens something'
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
    """The definitions in Lean, or None and the reason."""
    r = subprocess.run([sys.executable, '-I', ground/'lean/translate.py', VOX, spec], capture_output=True, text=True)
    return (r.stdout, '') if r.returncode == 0 else (None, 'not translated: ' + r.stderr)
def apart(ours, contract):
    """The words that Words.lean and the contract do not have alike, or nothing. The text of Vox is written with the signs of Lean for this."""
    line = r'^def (Asked\.\w+) \(([\w ]+) : Int\) : (Int|Prop) := (.+)$'; made = r'^let\[@def\] asked_(\w+)((?: \(\w+ : Bigint\.t\))+) : (Bigint\.t|bool) =\n  (.+)$'
    if re.sub(line + r'|/-.*?-/', '', ours, flags=re.M).split() != ['import', 'Defs']: return ['a line that is no definition']
    said = {}
    for name, args, kind, text in re.findall(made, contract, re.M):
        text = re.sub(r'let \( (\S+) \) = Bigint\.\( \1 \) in ', '', text)
        for a, b in ((r'\((-\d+)Z\)', r'\1'), (r'\b(\d+)Z\b', r'\1'), (r'\bSphere_spec\.', 'Ground.Vox.'), (r'\basked_', 'Asked.'), (r'<=', '≤'), (r'&&', '∧'), (r'\|\|', '∨'), (r'\bnot \(', '¬ (')): text = re.sub(a, b, text)
        said.setdefault('Asked.' + name, []).append((' '.join(re.findall(r'\((\w+) :', args)), {'bool': 'Prop'}.get(kind, 'Int'), text))
    if sum(map(len, said.values())) != contract.count('let[@def] asked_'): return ['a word of the contract that cannot be read']
    here_ = {}
    for name, *rest in re.findall(line, ours, re.M): here_.setdefault(name, []).append(tuple(rest))
    return sorted(n for n in {*said, *here_} if said.get(n) != here_.get(n))
def lean(folder, *words):
    """Runs Lean in the folder. Returns whether it is content, and what it says."""
    paths = [folder, to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
    r = subprocess.run([tools/'lean', '-j2', *words], cwd=folder, capture_output=True, text=True, env={'PATH': '/usr/bin:/bin', 'HOME': str(home), 'LEAN_PATH': ':'.join(map(str, paths))})
    return r.returncode == 0 and not re.search('error|sorry|warning', r.stdout+r.stderr), r.stdout+r.stderr or f'ended with {r.returncode}'
def compiled(folder, name):
    good, text = lean(folder, '-o', f'{name}.olean', f'{name}.lean'); return '' if good else text
def looked(folder):
    """What is wrong with the compiled files, by ../../lean/look.py. Its text is read, so that no compiled file can stand for it. A statement of Asked.lean
    that has no theorem stands in the last list of what it writes."""
    path = root/'native'/'lean/look.py'; look = {'__name__': 'look', '__file__': str(path)}; exec(compile(path.read_text(), str(path), 'exec'), look)
    return look['looked'](tools/'lean', [to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')], folder, ['Defs', 'Words', *FILES], ['Defs', 'Words', 'Asked'], [s.replace('Asked.', 'Results.') for s in STATEMENTS], here/'Said.txt')
def known_lean(): return checksum(tools.parent, 'bin/lean', 'bin/leantar', 'lib/*.dylib', 'lib/lean/**/*.dylib', 'lib/lean/**/*.olean*', 'lib/lean/**/*.ir')
if __name__ == '__main__':
    other = {k: pathlib.Path(v) for k, _, v in (a.partition('=') for a in sys.argv[1:]) if v}
    if (sum_ := known_lean()) != LEAN: print(f'not the known Lean: {tools.parent} {sum_}\nFAILED'); sys.exit(1)
    if hashlib.sha256(pathlib.Path(VOX).read_bytes()).hexdigest() != READER and os.environ.get('OTHER_VOX') != '1': print(f'not the known compiler: {VOX}\nFAILED'); sys.exit(1)
    unpack(); (work := other.get('out', built/'lean')).parent.mkdir(parents=True, exist_ok=True)
    shutil.rmtree(work, ignore_errors=True); work.mkdir(parents=True)
    defs, wrong = translated(work, other.get('sphere_spec.ml', here.parent/'sphere_spec.ml'))
    if defs: (work/'Defs.lean').write_text(defs)
    for f, p in FILES.items(): shutil.copy(other.get(f'{f}.lean', p), work/f'{f}.lean')
    (work/'Words.lean').write_text(subprocess.run([sys.executable, '-I', other.get('words.py', here/'words.py'), 'lean'], capture_output=True, text=True).stdout)
    names = set(re.findall(r'^def (\S+)', defs or '', re.M)); contract = other.get('contract.ml', root/'native/build/places/contract.ml')
    if not contract.exists(): wrong = wrong or 'there is no contract: build.sh has to run first'
    elif unlike := apart((work/'Words.lean').read_text(), contract.read_text()): wrong = wrong or f'Lean and the contract do not say the same: {", ".join(unlike)}'
    if not wrong and not {'across', 'along', 'up', 'gap', 'step', 'beyond', 'short', 'last_metre'} <= names: wrong = 'Defs.lean has not the definitions of sphere_spec.ml'
    for f in FILES: wrong = wrong or refused(f, (work/f'{f}.lean').read_text(), names)
    asked = []
    for step in ('Defs', 'Words', *FILES):
        wrong = wrong or compiled(work, step)
        if step == 'Asked': asked = [(work/f'{f}.olean').read_bytes() for f in ('Defs', 'Words', 'Asked')] if not wrong else []
    # Lean can write files while it compiles. The statements and Lean itself have to be those from before the proofs.
    if not wrong and (asked != [(work/f'{f}.olean').read_bytes() for f in ('Defs', 'Words', 'Asked')] or known_lean() != LEAN): wrong = 'a file of the proofs has changed the statements or Lean'
    wrong = wrong or looked(work)
    mathlib = checksum(to, '.lake/**/*.olean*'); print('Lean', LEAN, 'and Mathlib', mathlib, '' if mathlib == MATHLIB else '\nMathlib is another one than the known one')
    if 'keep' not in sys.argv: shutil.rmtree(to)
    if wrong: print(wrong)
    print('FAILED' if wrong else f'{len(STATEMENTS)} results proved'); sys.exit(bool(wrong))
