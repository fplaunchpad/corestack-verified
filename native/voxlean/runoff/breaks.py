"""Apply one change at a time to the runoff stage with the day's runoff from Lean. Each has
to be rejected by the check named here: Lean's proofs about the function (lean), the
contracts (contract), Vox, or the proofs that the program is the equation (link)."""
import concurrent.futures, os, pathlib, shutil, subprocess, sys, tempfile
here = pathlib.Path(__file__).parent.resolve(); native = here/'../..'; spec = native/'../spec'
OCAMLOPT = os.environ['OCAMLOPT']            # the compiler of ../README.md
VOX = os.environ.get('VOX', str(native/'../.tools/vox/_install/bin/ocamlopt'))   # only parses
# Lean for the contracts is the one on PATH, and for the link the one of ../../../spec.
ALL = {'divides by p + 6s/5 as in Earth Engine': 3}      # changed in more than one place
B = {
 'nothing changed': (None, 'DayRunoff.lean', '', ''),
 # The laws hold for this one too, so only the link to the equation rejects it.
 'divides by p + 6s/5 as in Earth Engine': ('link', 'DayRunoff.lean', '(5 * p + 4 * s)', '(5 * p + 6 * s)'),
 'rounds a day down once more': ('lean', 'DayRunoff.lean', '/ (5 * (5 * p + 4 * s))\n\n/-- No more', '/ (5 * (5 * p + 4 * s)) - 1\n\n/-- No more'),
 'loses rain just above s/5': ('lean', 'DayRunoff.lean', 'if 5 * p ≤ s then 0', 'if 5 * p ≤ s + 5 then 0'),
 'does not square': ('lean', 'DayRunoff.lean', 'else (5 * p - s) * (5 * p - s) /', 'else (5 * p - s) /'),
 'claims a law that is false': ('lean', 'DayRunoff.lean', 'theorem scs_le (p s : Nat) : scs p s ≤ p', 'theorem scs_le (p s : Nat) : scs p s < p'),
 'swaps the ranges of rain and retention': ('vox', 'Contracts.lean', '[2000000, 10000000]', '[10000000, 2000000]'),
 'takes a range with results that do not fit': ('contract', 'Contracts.lean', '[2000000,', '[5000000000000000000,'),
 'leaves out a law': ('vox', 'Contracts.lean', 'using scs_le, ', 'using '),
 'swaps rain and retention': ('vox', 'day.ml', '  Contract.scs p s\n', '  Contract.scs s p\n'),
 'allows more rain than the contract': ('vox', 'arith.ml', 'type depth = {p : int | 0 <= p && p <= 2_000_000}', 'type depth = {p : int | 0 <= p && p <= 3_000_000}'),
 'swaps rain and retention in the definition too': ('vox', 'day.ml', 'then Contract.scs p s else 0', 'then Contract.scs s p else 0'),
 'gives 0 for the largest rain': ('vox', 'day.ml', 'if 0 <= p && p <= 2_000_000 && 0 <= s', 'if 0 <= p && p < 2_000_000 && 0 <= s'),
 'adds 1 to the runoff': ('vox', 'day.ml', '  Contract.scs p s\n', '  Contract.scs p s + 1\n'),
 'drops the wrong day': ('vox', 'kernel.ml', 'let oldest = rain_of rain (d - 5) in', 'let oldest = rain_of rain (d - 4) in'),
 'swaps dry and wet': ('vox', 'kernel.ml', 'then Day.runoff p dry', 'then Day.runoff p wet'),
 'takes the area of the next unit': ('vox', 'kernel.ml', 'let c = part a i in', 'let c = part a (i + 1) in'),
 'makes 35 mm average in the definition and the code': ('link', 'spec.ml', 'p5 <= 35_000', 'p5 < 35_000'),
}
STAGE = ('arith', 'day', 'spec', 'laws', 'kernel', 'table', 'runoff_entry')
SAYS = {'lean': ('DayRunoff.lean:',), 'contract': ('Contracts.lean:',), 'vox': ('could not be proved', 'Unbound value Contract.'), 'link': ('LeanLink.lean:',)}

def sh(args, cwd, **env):
    r = subprocess.run([str(a) for a in args], cwd=cwd, capture_output=True, text=True, stdin=subprocess.DEVNULL, env={**os.environ, **env})
    return None if r.returncode == 0 else r.stdout + r.stderr

def check(t):
    """The first check that fails, and what it says."""
    for m, src in (('VoxContract', t), ('DayRunoff', t), ('Contracts', t)):
        if e := sh(['lean', '-o', t/'ol'/f'{m}.olean', f'{m}.lean'], src, LEAN_PATH=str(t/'ol')):
            return ('contract' if m == 'Contracts' else 'lean'), e
    flags = ['-extension', 'refinement_types', '-extension', 'small_numbers', '-warn-error', '+228']
    if e := sh([OCAMLOPT, *flags, '-c', 'DayRunoff.lean', 'contract.mli', 'contract.ml', *(f'{x}.ml' for x in STAGE)], t): return 'vox', e
    # The proofs of spec/Envspec/LeanLink.lean, with this function and this specification.
    r = subprocess.run([sys.executable, str(native/'lean/vox2lean.py'), '--contract', 'DayRunoff', VOX, 'Envspec.Vox.LeanRunoff',
        *(str(t/f'{x}.ml') for x in ('arith', 'day', 'spec'))], capture_output=True, text=True)
    if r.returncode: return 'link', r.stderr
    k = t/'link'; (k/'Envspec').mkdir(parents=True); shutil.copy(t/'DayRunoff.lean', k)
    (k/'Envspec/VoxLeanRunoff.lean').write_text(r.stdout); shutil.copy(spec/'Envspec/LeanLink.lean', k/'Envspec')
    # Lean looks for a module in the first directory that has its root, so the other ones are linked there.
    for o in (spec/'.lake/build/lib/lean/Envspec').glob('*.olean*'):
        if o.name.split('.')[0] not in ('VoxLeanRunoff', 'LeanLink'): (k/'Envspec'/o.name).symlink_to(o.resolve())
    for m in ('DayRunoff', 'Envspec/VoxLeanRunoff', 'Envspec/LeanLink'):
        if e := sh(['lake', 'env', 'sh', '-c', 'cd "$0" && LEAN_PATH=. exec lean -o "$1.olean" "$1.lean"', k, m], spec, PATH=f'{pathlib.Path.home()}/.elan/bin:' + os.environ['PATH']): return 'link', e
    return None, ''

def run(item):
    name, (want, file, a, b) = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t).resolve(); (t/'ol').mkdir()
        for f in STAGE: shutil.copy(native/'runoff'/f'{f}.ml', t)
        for f in (here/'day.ml', here/'Contracts.lean', here/'../VoxContract.lean', spec/'DayRunoff.lean'): shutil.copy(f, t)
        s = (t/file).read_text(); assert not a or s.count(a) == ALL.get(name, 1), (name, s.count(a))
        if a: (t/file).write_text(s.replace(a, b))
        if name.endswith('and the code'):
            s = (t/'kernel.ml').read_text(); assert s.count('total <= 35_000') == 2; (t/'kernel.ml').write_text(s.replace('total <= 35_000', 'total < 35_000'))
        got, out = check(t)
        return name, got == want and (got is None or any(x in out for x in SAYS[got])), got, out
bad = 0
with concurrent.futures.ThreadPoolExecutor(4) as pool:
    for name, ok, got, out in pool.map(run, B.items()):
        bad += not ok; print('ok ' if ok else 'BAD', got or 'accepted', '|', name, '' if ok else out[-600:], flush=True)
print(len(B) - 1, 'changes,', bad, 'with the wrong result'); sys.exit(bad > 0)
