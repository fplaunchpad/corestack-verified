"""Checks the proofs that the four conditions leave one list of edges: python3 -I lean/check.py [NAME=PATH ...]. Takes no network and unpacks nothing.
Lean is the one in .elan of the home that the system has for this user, not of HOME, and has to have the known checksum. It gets no settings but
LEAN_PATH. Mathlib is the part that .tools/mathlib-local has built.
translate.py writes the words of ../edge_plain.ml, and those on which they rest, in Lean as Words.lean. Asked.lean says with those what has to be proved, and is
compiled before the files of the proofs. Its conditions have the form of five laws of ../edge_laws.ml, and the text of what those laws say has to have the known
checksum: with another one the two have to be read beside each other again. Results.lean joins the statements and the proofs. ../../outline_figures/lean/Look.lean is a
program that then reads the compiled files as data, gives them to the kernel of Lean again, and looks whether each statement has its theorem, and by which axioms.
So a file of the proofs that changes the language cannot change what is asked. `refused` is a second line before this one: it lets no such change in.
NAME=PATH takes another file for one of ours, for mistakes.py, and out=PATH another folder. Prints `12 results proved`, or what is wrong and FAILED."""
import hashlib, os, pathlib, pwd, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; root = native.parent
local = root/'.tools/mathlib-local'; mathlib = local/'.lake/build/lib/lean'; home = pathlib.Path(pwd.getpwuid(os.getuid()).pw_dir)
tools = home/'.elan/toolchains'/(local/'lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')/'bin'
VOX = root/'.tools/vox/_install/bin/ocamlopt'
KNOWN = {VOX: '9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0', native/'lean/vox2lean.py': '8adbbd0bff2ac4a326018ca3ad4146a509857289f86e1fb902658040d57f2894', native/'outline_figures/lean/Look.lean': '72ebf810dbc8c2fe994087e05cfc060834824866961852294e10c869391f2f3c'}
# Lean, leantar, the libraries that they load, and the compiled files of Init, Std and Lean. For Mathlib another sum is said and is no error, as that
# folder can be built further.
LEAN, MATHLIB = 'bd867390babf59cabb29112ad34f3b004cf6c940f320cdc0f420e613f3fffa96', 'f9b0cadba6d64c6ac022173a41e548f632a79772494e62f1ddae0976e40c507b'
LAWS = '9fe281cf0e425caee24b2811f5ab8bbf6d27da9113616856296e8118ad84f58c'
STATEMENTS = ['one_set', 'one_list', 'point_inside', 'hole_meets', 'eight_meets', 'square_meets', 'nothing_meets', 'needs_turns', 'needs_ends', 'needs_apart', 'needs_length', 'needs_bent']
FILES = ['Asked', 'Plane', 'Level', 'Once', 'Same', 'Examples', 'Results']
def checksum(top, *patterns):
    """One sum for the names and the bytes of the files below `top`."""
    all_ = hashlib.sha256()
    for f in sorted({f for p in patterns for f in top.glob(p) if f.is_file()}):
        with open(f, 'rb') as h: all_.update(f'{f.relative_to(top)} {hashlib.file_digest(h, "sha256").hexdigest()}\n'.encode())
    return all_.hexdigest()
def known_lean(): return checksum(tools.parent, 'bin/lean', 'bin/leantar', 'lib/*.dylib', 'lib/lean/**/*.dylib', 'lib/lean/**/*.olean*', 'lib/lean/**/*.ir')
def laws(text):
    """What the five laws of edge_laws.ml say, from the name of each to the end of its result."""
    said = [re.findall(rf'^let \({n} @ total\).*?\}} =(?=\s)', text, re.M | re.S) for n in ('turns_told', 'begin_and_end', 'two_apart', 'has_length', 'bent')]
    return hashlib.sha256('\n'.join(l[0] for l in said).encode()).hexdigest() if all(len(l) == 1 for l in said) else 'not there once'
def refused(name, text):
    """What in one of our files could change how a text is read."""
    text = re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S).replace('set_option linter.all false\n', '')
    # A quote could hide a comment, or the end of one, from the line above.
    if m := re.search(r'["«#]|@\s*\[|\b(?:notation3?|infix[lr]?|prefix|postfix|macro\w*|syntax|\w*elab\w*|instance|attribute|axiom|sorry|native_decide|run_\w+|declare_\w+|register_\w+|builtin_\w+|initialize|unsafe|extern|implemented_by|csimp|set_option|binder_predicate|Lean|Elab|Meta|IO)\b', text):
        return f'{name}.lean may not say {m[0]}'
    if name in ('Asked', 'Results'):
        if re.search(r'^\s*(?:open|namespace|export|section|variable|universe)\b', text, re.M): return f'{name}.lean opens something'
        made = re.findall(r'^\s*(?:[a-z]+\s+)*?(?:def|abbrev|theorem|lemma|opaque|structure|class|inductive)\s+(\S+)', text, re.M)
        if odd := [x for x in made if not re.fullmatch(rf'{name}\.[a-z_]+', x)]: return f'{name}.lean defines {odd[0]}'
def lean(folder, *words):
    """Runs Lean in the folder. Returns whether it is content, and what it says."""
    r = subprocess.run([tools/'lean', '-j2', *words], cwd=folder, capture_output=True, text=True, env={'PATH': '/usr/bin:/bin', 'HOME': str(home), 'LEAN_PATH': f'{folder}:{mathlib}'})
    return r.returncode == 0 and not re.search('error|sorry|warning', r.stdout+r.stderr), r.stdout+r.stderr or f'ended with {r.returncode}'
def everything(work, other={}, say=print):
    """None when all is proved, and else what is wrong. `other` has other files for ours, by their names."""
    ml = {k: v for k, v in other.items() if k.endswith('.ml') and k != 'edge_laws.ml'}
    if laws(pathlib.Path(other.get('edge_laws.ml', here.parent/'edge_laws.ml')).read_text()) != LAWS: return 'the laws of edge_laws.ml say something else: read them beside Asked.lean'
    shutil.rmtree(work, ignore_errors=True); work.mkdir(parents=True)
    r = subprocess.run([sys.executable, '-I', other.get('translate.py', here/'translate.py'), VOX, *(f'{k}={v}' for k, v in ml.items())], capture_output=True, text=True)
    if r.returncode: return 'not translated: ' + (r.stderr.strip().split('\n') or [''])[-1]
    (work/'Words.lean').write_text(r.stdout)
    for f in FILES:
        shutil.copy(other.get(f'{f}.lean', here/f'{f}.lean'), work/f'{f}.lean')
        if wrong := refused(f, (work/f'{f}.lean').read_text()): return wrong
    asked = []
    for f in ('Words', *FILES):
        good, text = lean(work, '-o', f'{f}.olean', f'{f}.lean')
        if not good: return text
        if f == 'Asked': asked = [(work/f'{g}.olean').read_bytes() for g in ('Words', 'Asked')]
    # Lean can write files while it compiles. The statements have to be those from before the proofs.
    if asked != [(work/f'{g}.olean').read_bytes() for g in ('Words', 'Asked')]: return 'a file of the proofs has changed the statements'
    shutil.copy(native/'outline_figures/lean/Look.lean', work/'Look.lean'); good, text = lean(work, '--run', 'Look.lean', 'Words', *FILES); say(text)
    if not good or sorted(re.findall(r'^proved: (\S+) by', text, re.M)) != sorted(f'Asked.{s}' for s in STATEMENTS) or len(text.splitlines()) != len(STATEMENTS): return 'not each statement of Asked.lean has its theorem\n' + text
def strange():
    """What is another one than the known one among the tools."""
    for f, sum_ in KNOWN.items():
        if (s := hashlib.sha256(f.read_bytes()).hexdigest()) != sum_: return f'{f} is another one: {s}'
    if (s := known_lean()) != LEAN: return f'not the known Lean: {tools.parent} {s}'
if __name__ == '__main__':
    other = dict(a.partition('=')[::2] for a in sys.argv[1:]); names = [f'{f}.lean' for f in FILES] + ['translate.py', 'edge_laws.ml', 'edge_plain.ml', 'edge_spec.ml', 'shapes/shape_spec.ml', 'shapes/sort_laws.ml', 'overlaps/area_spec.ml', 'out']
    wrong = f'not known: {odd}' if (odd := [k for k, v in other.items() if k not in names or not v]) else strange()
    work = pathlib.Path(other.pop('out', native/'build/repaired_outlines_proof')).resolve()
    wrong = wrong or everything(work, other) or strange()
    print('Lean', LEAN, 'and Mathlib', s := checksum(mathlib, 'Mathlib/**/*.olean*'), '' if s == MATHLIB else '\nMathlib is another one than the known one')
    if wrong: print(wrong)
    print('FAILED' if wrong else f'{len(STATEMENTS)} results proved'); sys.exit(bool(wrong))
