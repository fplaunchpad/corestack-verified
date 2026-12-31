"""Checks the proofs about ../pi_spec.ml: python3 -I lean/check.py [keep] [NAME=PATH ...]. Takes no network.
Lean is the one in .elan of the home that the system has for this user, not of HOME, and has to have the known checksum. It gets no settings but
LEAN_PATH.
../../zones/lean/translate.py, which has to have the known checksum too, writes the definitions of ../pi_spec.ml in Lean as Defs.lean.
Asked.lean says of those, word for word, what has to be proved, and is compiled before the file of the proofs, Circle.lean. Results.lean joins the
two. Look.lean is a program that then reads the compiled files as data, gives them to the kernel of Lean again, and looks whether each statement has its
theorem, and by which axioms. So a file of the proofs that changes the language cannot change what is asked. `refused` is a second line before this one:
it lets no such change in.
The parts of Mathlib that .tools/mathlib-local has not built are unpacked from ~/.cache/mathlib to native/build/outline_figures/mathlib (about 3 GB), and
removed at the end unless `keep` is given. NAME=PATH takes another file for one of ours, out=PATH another folder and mathlib=PATH another place for the
unpacked parts, for breaks.py. A folder of mathlib=PATH is never removed."""
import hashlib, os, pathlib, pwd, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; zones = root/'native/zones'
built = root/'native/build/outline_figures'; to = built/'mathlib'
source = root/'.tools/mathlib-local/mathlib'; home = pathlib.Path(pwd.getpwuid(os.getuid()).pw_dir); cache = home/'.cache/mathlib'
version = (root/'.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = home/'.elan/toolchains'/version/'bin'
# Lean, leantar, the libraries that they load, and the compiled files of Init, Std and Lean. For Mathlib another sum is said and is no error, as the
# cache takes in other versions.
LEAN, MATHLIB = 'bd867390babf59cabb29112ad34f3b004cf6c940f320cdc0f420e613f3fffa96', '2dbebb62d804d615b25b8ea617170593887a8b7e75a66d5af6800803e781b932'
TRANSLATOR = 'f5f2b4cb12b4d60ee5dfb9eed59cfc7fb7713f68aca19ced8a377082843651a7'
# The names that the translator writes itself. No name of pi_spec.ml can be one of them, as each begins with a small letter.
WRITTEN = {'Int', 'Prop', 'Vox'}
STATEMENTS = ['Asked.pi_between', 'Asked.round_right']
FILES = {'Asked': here/'Asked.lean', 'Circle': here/'Circle.lean', 'Results': here/'Results.lean'}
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
def refused(name, text, names):
    """What in one of our files could change how a text is read, or give a translated name another meaning."""
    text = re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S)
    for m in re.finditer(MADE, text, re.M):
        if (last := m[1].split('.')[-1]) in names: return f'{name}.lean defines {m[1]}, and {last} is a name of the translated text'
    # A quote could hide a comment, or the end of one, from the line above.
    if m := re.search(r'["«#]|@\s*\[|\b(?:notation3?|infix[lr]?|prefix|postfix|macro\w*|syntax|\w*elab\w*|instance|attribute|axiom|run_\w+|declare_\w+|register_\w+|builtin_\w+|initialize|unsafe|extern|implemented_by|csimp|set_option|binder_predicate|Lean|Elab|Meta|IO)\b', text):
        return f'{name}.lean may not say {m[0]}'
    # In `def Asked.x` a plain `y` would be Asked.y when there is one, and not what Lean means by y.
    if name == 'Asked' and (own := next((x for m in re.finditer(MADE, text, re.M) if re.search(rf"(?<![\w.'])(?:{re.escape(x := m[1].split('.')[-1])})(?![\w'])", text)), None)): return f'Asked.lean defines {own} and says it without "Asked."'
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
    r = subprocess.run([sys.executable, '-I', zones/'lean/translate.py', spec], capture_output=True, text=True)
    return (r.stdout, '') if r.returncode == 0 else (None, 'not translated: ' + r.stderr)
def lean(folder, *words):
    """Runs Lean in the folder. Returns whether it is content, and what it says."""
    paths = [folder, to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
    r = subprocess.run([tools/'lean', '-j2', *words], cwd=folder, capture_output=True, text=True, env={'PATH': '/usr/bin:/bin', 'HOME': str(home), 'LEAN_PATH': ':'.join(map(str, paths))})
    return r.returncode == 0 and not re.search('error|sorry|warning', r.stdout+r.stderr), r.stdout+r.stderr or f'ended with {r.returncode}'
def compiled(folder, name):
    good, text = lean(folder, '-o', f'{name}.olean', f'{name}.lean'); return '' if good else text
def looked(folder):
    """What is wrong with the compiled files, by Look.lean. It has to find each of the statements above and no other."""
    shutil.copy(here/'Look.lean', folder/'Look.lean'); good, text = lean(folder, '--run', 'Look.lean', 'Defs', *FILES); print(text, end='')
    return '' if good and sorted(re.findall(r'^proved: (\S+) by', text, re.M)) == sorted(STATEMENTS) and len(text.splitlines()) == len(STATEMENTS) else 'not each statement of Asked.lean has its theorem'
def known_lean(): return checksum(tools.parent, 'bin/lean', 'bin/leantar', 'lib/*.dylib', 'lib/lean/**/*.dylib', 'lib/lean/**/*.olean*', 'lib/lean/**/*.ir')
if __name__ == '__main__':
    other = {k: pathlib.Path(v) for k, _, v in (a.partition('=') for a in sys.argv[1:]) if v}
    if odd := [a for a in sys.argv[1:] if a != 'keep' and a.partition('=')[0] not in ('out', 'mathlib', 'pi_spec.ml', *(f'{f}.lean' for f in FILES))]: print(f'not known: {odd}\nFAILED'); sys.exit(1)
    if (sum_ := known_lean()) != LEAN: print(f'not the known Lean: {tools.parent} {sum_}\nFAILED'); sys.exit(1)
    if hashlib.sha256((zones/'lean/translate.py').read_bytes()).hexdigest() != TRANSLATOR: print('native/zones/lean/translate.py has changed\nFAILED'); sys.exit(1)
    to = other.get('mathlib', to)
    unpack(); (work := other.get('out', built/'lean')).parent.mkdir(parents=True, exist_ok=True)
    shutil.rmtree(work, ignore_errors=True); work.mkdir(parents=True)
    defs, wrong = translated(work, other.get('pi_spec.ml', here.parent/'pi_spec.ml'))
    if defs: (work/'Defs.lean').write_text(defs)
    for f, p in FILES.items(): shutil.copy(other.get(f'{f}.lean', p), work/f'{f}.lean')
    names = set(re.findall(r'^def (\S+)', defs or '', re.M))
    if not wrong and not {'pi_low', 'pi_high', 'pi_unit', 'is_round'} <= names: wrong = 'Defs.lean has not the definitions of pi_spec.ml'
    for f in FILES: wrong = wrong or refused(f, (work/f'{f}.lean').read_text(), names | WRITTEN)
    asked = []
    for step in ('Defs', *FILES):
        wrong = wrong or compiled(work, step)
        if step == 'Asked': asked = [(work/f'{f}.olean').read_bytes() for f in ('Defs', 'Asked')] if not wrong else []
    # Lean can write files while it compiles. The statements and Lean itself have to be those from before the proofs.
    if not wrong and (asked != [(work/f'{f}.olean').read_bytes() for f in ('Defs', 'Asked')] or known_lean() != LEAN): wrong = 'a file of the proofs has changed the statements or Lean'
    wrong = wrong or looked(work)
    mathlib = checksum(to, '.lake/**/*.olean*'); print('Lean', LEAN, 'and Mathlib', mathlib, '' if mathlib == MATHLIB else '\nMathlib is another one than the known one')
    if 'keep' not in sys.argv and 'mathlib' not in other: shutil.rmtree(to)
    if wrong: print(wrong)
    print('FAILED' if wrong else f'{len(STATEMENTS)} results proved'); sys.exit(bool(wrong))
