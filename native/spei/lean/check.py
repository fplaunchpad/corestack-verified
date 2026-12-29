"""Checks the proofs about ../plain_month.ml, with ../curve_spec.ml and ../table_spec.ml: python3 -I lean/check.py [keep] [NAME=PATH ...]. Takes no network.
Lean is the one in .elan of the home that the system has for this user, not of HOME, and has to have the known checksum. It gets no settings but
LEAN_PATH. How the parts work together is that of ../../sites/lean/check.py, and its Look.lean is used unchanged, with a checksum.
The definitions of the three files are written in Lean by translate.py as Defs.lean. Asked.lean says of those, word for word, what has to be proved, and is
compiled before any file of the proofs. Numbers.lean, Parts.lean, Sine.lean, Normal.lean, Edge.lean, Curve.lean and Table.lean have the proofs, and Results.lean goes
from the five numbers of a list to the list, and joins them to the statements. Numbers.lean compares the table with the sums, in the kernel of Lean and without Mathlib. Look.lean is a program that then reads the
compiled files as data, gives them to the kernel of Lean again, and looks whether each statement has its theorem, and by which axioms. So a file of the
proofs that changes the language cannot change what is asked. `refused` is a second line before this one: it lets no such change in.
Look.lean knows the names of the statements and not what they say, so Asked.lean has the checksum of the text that was read.
The parts of Mathlib that .tools/mathlib-local has not built are unpacked from ~/.cache/mathlib to build/spei_lean/mathlib (about 3 GB), and removed
at the end unless `keep` is given. It does not begin with less than 8 GB free. NAME=PATH takes another file for one of ours, and out=PATH another folder,
for breaks.py."""
import hashlib, os, pathlib, pwd, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]
built = root/'native/build/spei_lean'; to = built/'mathlib'; look = root/'native/sites/lean/Look.lean'
source = root/'.tools/mathlib-local/mathlib'; home = pathlib.Path(pwd.getpwuid(os.getuid()).pw_dir); cache = home/'.cache/mathlib'
version = (root/'.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = home/'.elan/toolchains'/version/'bin'; VOX = os.environ.get('VOX', root/'.tools/vox/_install/bin/ocamlopt')
# Lean, leantar, the libraries that they load, and the compiled files of Init, Std and Lean. For Mathlib another sum is said and is no error, as the
# cache takes in other versions.
LEAN, MATHLIB = 'bd867390babf59cabb29112ad34f3b004cf6c940f320cdc0f420e613f3fffa96', 'bd42af1da86414efbcb85b866d4bf38ed93e57d50eb12d8e9e610a2c6bdccadc'
LOOK, READER2 = '72ebf810dbc8c2fe994087e05cfc060834824866961852294e10c869391f2f3c', '8adbbd0bff2ac4a326018ca3ad4146a509857289f86e1fb902658040d57f2894'
# The compiler reads two of the files for translate.py. Another one than this needs OTHER_VOX=1, as in build.sh.
READER = '9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0'
# The statements that were read. Another text is refused, also one that has these names and says less.
ASKED = '786f3d1fb0869747e7ff03e4aa8352ed4b70ac1d9726e0dc4bc545137d3f94c7'
STATEMENTS = ['Asked.' + s for s in 'normal_right curve_right index_right open_right'.split()]
FILES = {f: here/f'{f}.lean' for f in ('Asked', 'Numbers', 'Parts', 'Sine', 'Normal', 'Edge', 'Curve', 'Table', 'Results')}; PROOFS = ('Numbers', 'Parts', 'Sine', 'Normal', 'Edge', 'Curve', 'Table'); SPECS = ['curve_spec.ml', 'table_spec.ml', 'plain_month.ml']
def sum_of(path): return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()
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
def refused(name, text):
    """What in one of our files could change how a text is read."""
    text = re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S)
    # A quote could hide a comment, or the end of one, from the line above.
    if m := re.search(r'["«#]|@\s*\[|\b(?:notation3?|infix[lr]?|prefix|postfix|macro\w*|syntax|\w*elab\w*|instance|attribute|axiom|run_\w+|declare_\w+|register_\w+|builtin_\w+|initialize|unsafe|extern|implemented_by|csimp|set_option|binder_predicate|Lean|Elab|Meta|IO)\b', text):
        return f'{name}.lean may not say {m[0]}'
    if 'Spei.Vox.' in re.sub(r'\bunfold [^;\n]*|Spei\.Vox\.\w+ [^;\n]*', '', text) and name in PROOFS: return f'{name}.lean names a translated definition in full'
    if re.search(r'\bnamespace\s+(?!Spei\b)|\b(?:def|abbrev|theorem|lemma|structure|inductive|opaque)\s+(?:_root_|Vox|Spei|Asked|Real)\.', text) and name in PROOFS: return f'{name}.lean defines something in the space of another'
    if name in ('Asked', 'Results') and re.search(r'^\s*(?:open|namespace|export|section|variable|universe)\b', text, re.M): return f'{name}.lean opens something'
def needed():
    """The modules of Mathlib that our files import, with all that those import."""
    need, left = set(), [m for f in FILES.values() for m in imports(f)]
    while left:
        m = left.pop()
        if m not in need: need.add(m); left += imports(source/(m.replace('.', '/')+'.lean'))
    return need
def unpack():
    """Unpacks the modules that are needed. `done` holds their list, so a copy that was made for other imports is refused, and one without it is made again."""
    need = needed(); list_ = ''.join(m + '\n' for m in sorted(need))
    if (to/'done').exists():
        if (to/'done').read_text() != list_: sys.exit(f'{to} was unpacked for another list of modules: remove it')
        return
    if shutil.disk_usage(root).free < 8 * 10**9: sys.exit('less than 8 GB are free: Mathlib is not unpacked')
    # Several versions of a file can be in the cache: the newest is taken, and Lean checks that they fit.
    pick = {}
    for f in sorted(cache.glob('*.ltar'), key=lambda f: f.stat().st_mtime):
        with open(f, 'rb') as h: g = re.search(rb'\.lake/(build|packages/\w+/\.lake/build)/lib/lean/([\w/]+)\.trace', h.read(400))
        if g and (g[1] != b'build' or g[2].decode().replace('/', '.') in need): pick[g[1], g[2]] = str(f)
    shutil.rmtree(to, ignore_errors=True); to.mkdir(parents=True); files = list(pick.values()); print(len(files), 'archives', flush=True)
    for i in range(0, len(files), 400): subprocess.run([tools/'leantar', '--jobs', '2', '-C', to, '-d', *files[i:i+400]], check=True)
    (to/'done').write_text(list_)
def translated(paths):
    """The definitions in Lean, or None and the reason."""
    r = subprocess.run([sys.executable, '-I', '-B', here/'translate.py', VOX, *paths], capture_output=True, text=True)
    return (r.stdout, '') if r.returncode == 0 else (None, 'not translated: ' + r.stderr[-300:])
def lean(folder, *words):
    """Runs Lean in the folder. Returns whether it is content, and what it says."""
    paths = [folder, to/'.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
    r = subprocess.run([tools/'lean', '-j2', *words], cwd=folder, capture_output=True, text=True, env={'PATH': '/usr/bin:/bin', 'HOME': str(home), 'LEAN_PATH': ':'.join(map(str, paths))})
    return r.returncode == 0 and not re.search('error|sorry|warning', r.stdout+r.stderr), r.stdout+r.stderr or f'ended with {r.returncode}'
def compiled(folder, name):
    good, text = lean(folder, '-o', f'{name}.olean', f'{name}.lean'); return '' if good else text
def looked(folder):
    """What is wrong with the compiled files, by Look.lean. It has to find each of the statements above and no other."""
    shutil.copy(look, folder/'Look.lean'); good, text = lean(folder, '--run', 'Look.lean', 'Defs', *FILES); print(text, end='')
    return '' if good and sorted(re.findall(r'^proved: (\S+) by', text, re.M)) == sorted(STATEMENTS) and len(text.splitlines()) == len(STATEMENTS) else 'not each statement of Asked.lean has its theorem'
def known_lean(): return checksum(tools.parent, 'bin/lean', 'bin/leantar', 'lib/*.dylib', 'lib/lean/**/*.dylib', 'lib/lean/**/*.olean*', 'lib/lean/**/*.ir')
def check(other, work):
    """What is wrong with the proofs, with the files of `other` in the place of ours. Mathlib is there."""
    shutil.rmtree(work, ignore_errors=True); work.mkdir(parents=True)
    defs, wrong = translated([other.get(s, here.parent/s) for s in SPECS])
    if defs: (work/'Defs.lean').write_text(defs)
    for f, p in FILES.items(): shutil.copy(other.get(f'{f}.lean', p), work/f'{f}.lean')
    if sum_of(work/'Asked.lean') != ASKED: wrong = 'Asked.lean is another one than the text that was read'
    for f in FILES: wrong = wrong or refused(f, (work/f'{f}.lean').read_text())
    asked = []
    for step in ('Defs', *FILES):
        wrong = wrong or compiled(work, step)
        if step == 'Asked': asked = [(work/f'{f}.olean').read_bytes() for f in ('Defs', 'Asked')] if not wrong else []
    # Lean can write files while it compiles. The statements have to be those from before the proofs.
    if not wrong and asked != [(work/f'{f}.olean').read_bytes() for f in ('Defs', 'Asked')]: wrong = 'a file of the proofs has changed the statements'
    return wrong or looked(work)
if __name__ == '__main__':
    other = {k: pathlib.Path(v) for k, _, v in (a.partition('=') for a in sys.argv[1:]) if v}
    if (sum_ := known_lean()) != LEAN: print(f'not the known Lean: {tools.parent} {sum_}\nFAILED'); sys.exit(1)
    if sum_of(VOX) != READER and os.environ.get('OTHER_VOX') != '1': print(f'not the known compiler: {VOX}\nFAILED'); sys.exit(1)
    if sum_of(look) != LOOK or sum_of(root/'native/lean/vox2lean.py') != READER2: print('Look.lean or vox2lean.py is another one than the text that was read\nFAILED'); sys.exit(1)
    unpack(); wrong = check(other, other.get('out', built/'lean'))
    if not wrong and known_lean() != LEAN: wrong = 'a file of the proofs has changed Lean'
    mathlib = checksum(to, '.lake/**/*.olean*'); print('Lean', LEAN, 'and Mathlib', mathlib, '' if mathlib == MATHLIB else '\nMathlib is another one than the known one')
    if 'keep' not in sys.argv: shutil.rmtree(to)
    if wrong: print(wrong)
    print('FAILED' if wrong else f'{len(STATEMENTS)} results proved'); sys.exit(bool(wrong))
