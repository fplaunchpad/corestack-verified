"""Checks the proofs about ../values/pair_spec.ml: python3 -I lean/check.py [keep] [NAME=PATH ...]. Takes no network.
It is check.py of native/image_values, used unchanged, with other files: Defs.lean is written from tanh_spec.ml, root_plain.ml, which Tanh.lean speaks of too, and pair_spec.ml, Asked.lean has the statements
of this folder, Tanh.lean is that of native/image_values, and Pair.lean has the new proofs. How the parts work together, and what each guards, is said there.
Each file that is taken over has to have the checksum of the text that was read."""
import hashlib, os, pathlib, shutil, subprocess, sys, types
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; old = root/'native/image_values'
READ = {'native/image_values/lean/check.py': 'eb779f1b4f9c56cbe582dd01d8e497d2afdf336053b39fefbf6b0128c1f0d703', 'native/image_values/lean/translate.py': '5b6394cf0f5032b1ae2cbe3e267f41e53145154f0127831f925858cc60e5093e', 'native/image_values/lean/Tanh.lean': '2b192d830c33f8f373f95501de0a0f5bc07bab8c5cdbd95d285b7ad5e7788c56',
  'native/image_values/tanh_spec.ml': '475f941c7e1426e607c559a1545e623a6a1c830df6cc563f47f19728184e1177', 'native/image_values/root_plain.ml': '5eba49e03468c8f0f4327a4494f50e8e79d5ae3cdab6f864ff7eef0f04fb1c68', 'native/lean/vox2lean.py': '8adbbd0bff2ac4a326018ca3ad4146a509857289f86e1fb902658040d57f2894', 'native/image_chains/lean/translate.py': 'db94b409cdac6344477aa0abdd9fab8d1010b8c661f9bdbbd8be0cdfba07930b'}
ASKED = '100949366ee5a47d1c5e9fd7ff210e4b382113459bb705136c375d62d2ebc599'
def sum_of(path): return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()
wrong_ = [f for f, s in READ.items() if sum_of(root/f) != s]
if wrong_: sys.exit(f'another text than the one that was read: {wrong_}\nFAILED')
c = types.ModuleType('check'); c.__file__ = str(old/'lean/check.py'); exec(compile((old/'lean/check.py').read_text(), c.__file__, 'exec'), c.__dict__)
c.built = root/'native/build/image_chains_lean'; c.to = c.built/'mathlib'; c.ASKED = ASKED
c.STATEMENTS = ['Asked.' + s for s in 'pair_between pair_right pair_open pair_of_one order_kept'.split()]
c.FILES = {'Asked': here/'Asked.lean', 'Tanh': old/'lean/Tanh.lean', 'Pair': here/'Pair.lean', 'Results': here/'Results.lean'}
c.SPECS = [str(old/'tanh_spec.ml'), str(old/'root_plain.ml'), str(here.parent/'values/pair_spec.ml')]
def translated(paths):
    r = subprocess.run([sys.executable, '-I', '-B', here/'translate.py', c.VOX, *paths], capture_output=True, text=True)
    return (r.stdout, '') if r.returncode == 0 else (None, 'not translated: ' + r.stderr[-300:])
c.translated = translated
# The rules for a file of proofs hold for Pair.lean as they do for Tanh.lean.
first_refused = c.refused
c.refused = lambda name, text: first_refused('Tanh' if name == 'Pair' else name, text)
if __name__ == '__main__':
    other = {k: pathlib.Path(v) for k, _, v in (a.partition('=') for a in sys.argv[1:]) if v}
    if strange := set(other) - {'pair_spec.ml', 'out', *(f'{f}.lean' for f in c.FILES)}: sys.exit(f'no file of this check: {sorted(strange)}\nFAILED')
    if 'pair_spec.ml' in other: other[c.SPECS[2]] = other['pair_spec.ml']
    if (sum_ := c.known_lean()) != c.LEAN: print(f'not the known Lean: {c.tools.parent} {sum_}\nFAILED'); sys.exit(1)
    if sum_of(c.VOX) != c.READER and os.environ.get('OTHER_VOX') != '1': print(f'not the known compiler: {c.VOX}\nFAILED'); sys.exit(1)
    if sum_of(c.look) != c.LOOK: print('Look.lean is another one than the text that was read\nFAILED'); sys.exit(1)
    c.unpack(); wrong = c.check(other, other.get('out', c.built/'lean'))
    if not wrong and c.known_lean() != c.LEAN: wrong = 'a file of the proofs has changed Lean'
    mathlib = c.checksum(c.to, '.lake/**/*.olean*'); print('Lean', c.LEAN, 'and Mathlib', mathlib, '' if mathlib == c.MATHLIB else '\nMathlib is another one than the known one')
    if 'keep' not in sys.argv: shutil.rmtree(c.to)
    if wrong: print(wrong)
    print('FAILED' if wrong else f'{len(c.STATEMENTS)} results proved'); sys.exit(bool(wrong))
