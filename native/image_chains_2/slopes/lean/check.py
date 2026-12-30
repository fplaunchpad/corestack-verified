"""Checks the proofs about ../cosine_spec.ml: python3 -I lean/check.py [keep] [NAME=PATH ...]. Takes no network.
It is check.py of native/image_values, used unchanged, with other files: Defs.lean is written from cosine_spec.ml, Asked.lean has the statements of this folder, and Cosine.lean the
proofs. How the parts work together, and what each guards, is said there. The translator of that folder is used unchanged too. It takes any files, and names its own two in the first line
of what it writes. Each file that is taken over has to have the checksum of the text that was read."""
import hashlib, os, pathlib, shutil, subprocess, sys, types
here = pathlib.Path(__file__).resolve().parent; root = here.parents[3]; old = root/'native/image_values'
READ = {'native/image_values/lean/check.py': 'eb779f1b4f9c56cbe582dd01d8e497d2afdf336053b39fefbf6b0128c1f0d703', 'native/image_values/lean/translate.py': '5b6394cf0f5032b1ae2cbe3e267f41e53145154f0127831f925858cc60e5093e', 'native/lean/vox2lean.py': '8adbbd0bff2ac4a326018ca3ad4146a509857289f86e1fb902658040d57f2894'}
ASKED = '31314087b927ab755d4616d3cbf0926640b60ee58bf1ebee957924cfc3c8acf1'
def sum_of(path): return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()
wrong_ = [f for f, s in READ.items() if sum_of(root/f) != s]
if wrong_: sys.exit(f'another text than the one that was read: {wrong_}\nFAILED')
c = types.ModuleType('check'); c.__file__ = str(old/'lean/check.py'); exec(compile((old/'lean/check.py').read_text(), c.__file__, 'exec'), c.__dict__)
c.built = root/'native/build/image_chains_2_lean'; c.to = c.built/'mathlib'; c.ASKED = ASKED
c.MATHLIB = 'fb951420a3c89acb374a047aedf6a2f7efc38f2b412208f626f1f0a8f58d096d'      # the parts of Mathlib that these proofs name
c.STATEMENTS = ['Asked.' + s for s in 'steep_right flat_right open_near no_fraction closer_decides never_equal'.split()]
c.FILES = {f: here/f'{f}.lean' for f in ('Asked', 'Cosine', 'Results')}; c.SPECS = [str(here.parent/'cosine_spec.ml')]
def translated(paths):
    r = subprocess.run([sys.executable, '-I', '-B', old/'lean/translate.py', c.VOX, *paths], capture_output=True, text=True)
    first = 'from tanh_spec.ml and root_plain.ml'
    if r.returncode or r.stdout.count(first) != 1: return None, 'not translated: ' + r.stderr[-300:]
    return r.stdout.replace(first, 'from cosine_spec.ml'), ''
c.translated = translated
# The rules for a file of proofs hold for Cosine.lean as they do there for Tanh.lean.
first_refused = c.refused
c.refused = lambda name, text: first_refused('Tanh' if name == 'Cosine' else name, text)
if __name__ == '__main__':
    other = {k: pathlib.Path(v) for k, _, v in (a.partition('=') for a in sys.argv[1:]) if v}
    if strange := set(other) - {'cosine_spec.ml', 'out', *(f'{f}.lean' for f in c.FILES)}: sys.exit(f'no file of this check: {sorted(strange)}\nFAILED')
    if 'cosine_spec.ml' in other: other[c.SPECS[0]] = other['cosine_spec.ml']
    if (sum_ := c.known_lean()) != c.LEAN: print(f'not the known Lean: {c.tools.parent} {sum_}\nFAILED'); sys.exit(1)
    if sum_of(c.VOX) != c.READER and os.environ.get('OTHER_VOX') != '1': print(f'not the known compiler: {c.VOX}\nFAILED'); sys.exit(1)
    if sum_of(c.look) != c.LOOK: print('Look.lean is another one than the text that was read\nFAILED'); sys.exit(1)
    c.unpack(); wrong = c.check(other, other.get('out', c.built/'lean'))
    if not wrong and c.known_lean() != c.LEAN: wrong = 'a file of the proofs has changed Lean'
    mathlib = c.checksum(c.to, '.lake/**/*.olean*'); print('Lean', c.LEAN, 'and Mathlib', mathlib, '' if mathlib == c.MATHLIB else '\nMathlib is another one than the known one')
    if 'keep' not in sys.argv: shutil.rmtree(c.to)
    if wrong: print(wrong)
    print('FAILED' if wrong else f'{len(c.STATEMENTS)} results proved'); sys.exit(bool(wrong))
