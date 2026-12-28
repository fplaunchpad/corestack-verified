"""Checks the proofs about ../bounds_spec.ml: python3 -I lean/check.py [keep] [NAME=PATH ...]. Takes no network.
Lean is the one in .elan of the home that the system has for this user, not of HOME, and has to have the known checksum. It gets no settings but
LEAN_PATH. No file but Defs.lean may define a name that is translated, or change how a text is read: see `refused`.
The definitions of ../../ground/ground_spec.ml and after them those of ../bounds_spec.ml are written in Lean by ../../ground/lean/translate.py as
Defs.lean. Bounds.lean speaks of those, with Ellipsoid.lean and Ground.lean of ../../ground/lean, and Results.lean says word for word what has to be
proved. The parts of Mathlib that .tools/mathlib-local has not built are unpacked from ~/.cache/mathlib to build/sites_lean/mathlib (about 3 GB),
and removed at the end unless `keep` is given. NAME=PATH takes another file for one of ours, and out=PATH another folder, for breaks.py."""
import hashlib, os, pathlib, pwd, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; ground = root/'native/ground'
built = root/'native/build/sites_lean'; to = built/'mathlib'
source = root/'.tools/mathlib-local/mathlib'; home = pathlib.Path(pwd.getpwuid(os.getuid()).pw_dir); cache = home/'.cache/mathlib'
version = (root/'.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = home/'.elan/toolchains'/version/'bin'; VOX = os.environ.get('VOX', root/'.tools/vox/_install/bin/ocamlopt')
# Lean, leantar, the libraries that they load, and the compiled files of Init, Std and Lean. For Mathlib another sum is said and is no error, as the
# cache takes in other versions.
LEAN, MATHLIB = 'bd867390babf59cabb29112ad34f3b004cf6c940f320cdc0f420e613f3fffa96', '6b8cc538f837fcea980a7a95d29c53d2921da09c20aae2cfc599888f43be86cf'
# The compiler reads bounds_spec.ml for translate.py. Another one than this needs OTHER_VOX=1, as in build.sh.
READER = '9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0'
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
def checksum(top, *patterns):
    """One sum for the names and the bytes of the files below `top`."""
    all_ = hashlib.sha256()
    for f in sorted({f for p in patterns for f in top.glob(p) if f.is_file()}):
        with open(f, 'rb') as h: all_.update(f'{f.relative_to(top)} {hashlib.file_digest(h, "sha256").hexdigest()}\n'.encode())
    return all_.hexdigest()
MADE = r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|local|scoped|public|meta)\s+)*(?:def|abbrev|theorem|lemma|opaque|structure|class|inductive|irreducible_def|alias)\s+([^\s:({\[]+)'
# Of the names that ground/lean gives to real numbers, these are the ends of translated names too. They stand in the space Ground and not in Ground.Vox.
OURS = {'Ground': {'angle', 'pixel', 'radius'}, 'Ellipsoid': {'zone'}}
def refused(name, text, names):
    """What in one of our files could make Results.lean speak of something else than the translated definitions."""
    # A sign that begins a comment inside a text in quotes would hide what stands behind it. So the only texts in quotes are those of these two notations.
    whole = re.sub(r'^local notation "(?:K|e2)" => [^"\n]*$', '', text, flags=re.M)
    text = re.sub(r'/-.*?-/|--[^\n]*', '', whole, flags=re.S)
    # An attribute can put another reader in the place of `theorem` and `example`, and the space Lean has the functions that change what is read.
    if m := re.search(r'"|@\s*\[|\b(?:Lean|Elab|Meta|run_\w+|by_elab|declare_\w+|register_\w+|builtin_\w+)\b', whole): return f'{name}.lean may not say {m[0]}'
    for m in re.finditer(MADE, text, re.M):
        if (last := m[1].split('.')[-1].strip('«»')) in names - OURS.get(name, set()): return f'{name}.lean defines {m[1]}, and {last} is a translated name'
    if m := re.search(r'\b(?:notation3?|infix[lr]?|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|instance|attribute|axiom|run_cmd|run_elab|initialize|unsafe|extern|implemented_by|csimp|set_option|delab|binder_predicate)\b|#eval', re.sub(r'\blocal notation "(?:K|e2)" =>', '', text)):
        return f'{name}.lean may not say {m[0]}'
    if name == 'Results' and re.search(r'^\s*(?:open|namespace|export|section|variable|universe|theorem|def)\b', text, re.M): return 'Results.lean opens or defines something'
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
    r = subprocess.run([tools/'lean', '-j2', '-o', f'{name}.olean', f'{name}.lean'], cwd=folder, capture_output=True, text=True, env={'PATH': '/usr/bin:/bin', 'HOME': str(home), 'LEAN_PATH': ':'.join(map(str, paths))})
    text = r.stdout+r.stderr; found = re.findall(r'depends on axioms: \[([^\]]*)\]', text)
    good = r.returncode == 0 and not re.search('error|sorry|warning', text) and len(found) >= axioms and all(set(re.split(r',\s*', f)) <= PLAIN for f in found)
    return '' if good else text or 'failed'
if __name__ == '__main__':
    other = {k: pathlib.Path(v) for k, _, v in (a.partition('=') for a in sys.argv[1:]) if v}
    if (sum_ := checksum(tools.parent, 'bin/lean', 'bin/leantar', 'lib/*.dylib', 'lib/lean/**/*.dylib', 'lib/lean/**/*.olean*', 'lib/lean/**/*.ir')) != LEAN: print(f'not the known Lean: {tools.parent} {sum_}\nFAILED'); sys.exit(1)
    if hashlib.sha256(pathlib.Path(VOX).read_bytes()).hexdigest() != READER and os.environ.get('OTHER_VOX') != '1': print(f'not the known compiler: {VOX}\nFAILED'); sys.exit(1)
    unpack(); (work := other.get('out', built/'lean')).parent.mkdir(parents=True, exist_ok=True)
    shutil.rmtree(work, ignore_errors=True); work.mkdir(parents=True)
    defs, wrong = translated(work, other.get('bounds_spec.ml', here.parent/'bounds_spec.ml'))
    if defs: (work/'Defs.lean').write_text(defs)
    for f, p in FILES.items(): shutil.copy(other.get(f'{f}.lean', p), work/f'{f}.lean')
    names = set(re.findall(r'^def (\S+)', defs or '', re.M))
    if not wrong and not {'aspect_is', 'aspect_sure', 'quarter_is', 'sine'} <= names: wrong = 'Defs.lean has not the definitions of bounds_spec.ml'
    for f in FILES: wrong = wrong or refused(f, (work/f'{f}.lean').read_text(), names)
    results = (work/'Results.lean').read_text().count('#print axioms')
    for step in ('Defs', *FILES): wrong = wrong or lean(work, step, results if step == 'Results' else 0)
    mathlib = checksum(to, '.lake/**/*.olean*'); print('Lean', LEAN, 'and Mathlib', mathlib, '' if mathlib == MATHLIB else '\nMathlib is another one than the known one')
    if 'keep' not in sys.argv: shutil.rmtree(to)
    if wrong: print(wrong)
    print('FAILED' if wrong else f'{results} results proved'); sys.exit(bool(wrong))
