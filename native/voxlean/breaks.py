"""Changes to the Lean file, the contracts or the Vox code. Each has to stop the build, with the given message."""
import os, pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).parent.resolve(); FILES = ['Runoff.lean', 'Contracts.lean', 'VoxContract.lean', 'main.ml']
L, C, M = 'Runoff.lean', 'Contracts.lean', 'main.ml'
LE = 'theorem runoff_le (p s : Nat) : runoff p s ≤ p := by'; USE = 'using runoff_le, runoff_mono'
add = lambda text, n: [(L, None, text), (C, USE, f'{USE}, {n}')]
CASES = {
 'nothing': ([], None),
 'the function changes, the theorem fails': ([(L, '5 * p + 4 * s))', '5 * p - 4 * s))')], 'error'),
 'a weaker theorem': ([(L, None, 'theorem weak (p s : Nat) : runoff p s ≤ 2000000 + 1 ∨ True := Or.inr trivial'), (C, USE, USE+', weak')], 'no translation'),
 'the lemma says less than Vox needs': ([(L, LE, 'theorem runoff_nn (p s : Nat) : 0 ≤ runoff p s := Nat.zero_le _\ntheorem runoff_le (p s : Nat) : runoff p s ≤ p := by'), (C, USE, 'using runoff_nn, runoff_mono'), (M, 'runoff_le p s', 'runoff_nn p s')], 'could not be proved'),
 'a lemma is not used': ([(M, '  ghost_ (runoff_mono p q s);\n', '')], 'could not be proved'),
 'rain out of range': ([(M, 'p <= 2_000_000', 'p <= 2_000_001')], 'could not be proved'),
 'sorry': (add('theorem t (p s : Nat) : p < runoff p s := sorry', 't'), 'sorryAx'),
 'an axiom': (add('axiom a (p s : Nat) : p < runoff p s\ntheorem t (p s : Nat) : p < runoff p s := a p s', 't'), 'depends on the axiom'),
 'a proof by running code': (add('theorem t (p s : Nat) : runoff p s ≤ p := by\n  have h : runoff 7 3 = 4 := by native_decide\n  exact (fun _ => runoff_le p s) h', 't'), 'requires trusting'),
 'other compiled code': ([(L, '/-- Runoff of', 'def other (p s : Nat) : Nat := p + s + 1\n/-- Runoff of'), (L, 'def runoff (p', '@[implemented_by other] def runoff (p')], 'is not its definition'),
 'other compiled code below': ([(L, '/-- Runoff of', 'def other (p : Nat) : Nat := p + 1\n@[implemented_by other] def five (p : Nat) : Nat := 5 * p\n/-- Runoff of'), (L, 'if 5 * p ≤ s then', 'if five p ≤ s then'), (L, 'unfold runoff', 'unfold runoff five')], 'is not its definition'),
 'arithmetic that could wrap': (add('theorem t (p s : Nat) : runoff p s ≤ p + 4611686018427387903 := Nat.le_trans (runoff_le p s) (Nat.le_add_right ..)', 't'), 'no translation'),
 'a number that does not fit': (add('theorem t (p s : Nat) : 4611686018427387904 ≤ 4611686018427387904 := Nat.le_refl _', 't'), 'does not fit'),
 'a variable without a range': (add('theorem t (p s k : Nat) (h : p ≤ k) : runoff p s ≤ k := Nat.le_trans (runoff_le p s) h', 't'), 'has no range'),
 'integers': (add('theorem t (p s : Int) (h : p ≤ s) : p ≤ s := h', 't'), 'no translation'),
 'another meaning of ≤': (add('def odd : LE Nat := ⟨fun a b => b ≤ a⟩\ntheorem t (p s : Nat) : @LE.le Nat odd p (runoff p s) := runoff_le p s', 't'), 'unknown'),
 'results that do not fit': ([(L, None, 'def big (p s : Nat) : Nat := p * 4611686018427387904 + s'), (C, USE, USE + '\nvox_contract big [2, 2] fits (fun p s _ _ => by unfold big; omega) using')], 'omega could not'),
 'a wrong proof that results fit': ([(C, '(by omega)', '(by decide)')], 'error'),
}
def run(item):
    name, (edits, want) = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in FILES: shutil.copy(here/f, t)
        for f, a, b in edits:
            s = (t/f).read_text()
            if a is None: s += '\n' + b + '\n'
            else:
                if a not in s: return name, 'EDIT DID NOT APPLY', a
                s = s.replace(a, b)
            (t/f).write_text(s)
        r = subprocess.run(['sh', str(here/'build.sh'), str(t)], capture_output=True, text=True); out = r.stdout + r.stderr
        ran = (t/'trial').exists()
        good = ran and 'stays 43077, extra 15577' in out if want is None else not ran and want in out
        line = next((l for l in out.split('\n') if 'rror' in l), out.strip()[-90:])
        return name, 'as expected' if good else 'WRONG', line[:150]
with ThreadPoolExecutor(3) as ex: rs = list(ex.map(run, CASES.items()))
for r in rs: print(*r, sep=' | ')
bad = sum(r[1] != 'as expected' for r in rs); print(f'{len(rs)} cases, {bad} wrong'); sys.exit(bad > 0)
