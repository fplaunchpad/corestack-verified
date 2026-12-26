"""Changes to the Lean file, the contracts or the Vox code. Each has to stop the build, with the given message."""
import os, pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).parent.resolve(); FILES = ['Runoff.lean', 'Contracts.lean', 'VoxContract.lean', 'main.ml']
L, C, M = 'Runoff.lean', 'Contracts.lean', 'main.ml'
LE = 'theorem runoff_le (p s : Nat) : runoff p s ≤ p := by'; USE = 'using runoff_le, runoff_mono'
add = lambda text, n: [(L, None, text), (C, USE, f'{USE}, {n}')]
# A small module, in place of the runoff: f, its theorem t, and Vox code that relies on t.
CON = 'import VoxContract\nimport Runoff\nvox_contract f [100, 100]\n  fits (fun p s hp _ => Nat.lt_of_le_of_lt (t p s) (by omega))\n  using t\n'
MAIN = """open Contract
let (claim @ total) (p : f_0) (s : f_1) : {r : int | 0 <= r && r <= p} =
  ghost_ (t p s);
  p - f p s
let () = Lean_program.start (); Printf.printf "f %d, claim %d\\n" (f 5 9) (claim 5 9)
"""
small = lambda lean: [(L, '', lean), (C, '', CON), (M, '', MAIN)]
G = 'def f (p _s : Nat) : Nat := g p\ntheorem t (p s : Nat) : f p s ≤ p := by simp [f, g]\n'
LIM = 'def f (_p _s : Nat) : Nat := lim\ntheorem t (p s : Nat) : f p s ≤ p := by simp [f, lim]\n'
MIN = 'def f (p _s : Nat) : Nat := min p (g p)\ntheorem t (p s : Nat) : f p s ≤ p := Nat.min_le_left ..\n'
UNITS = """def Water := Nat
instance : LE Water := inferInstanceAs (LE Nat)
instance (n : Nat) : OfNat Water n := ⟨n * (1000 : Nat)⟩
def f (p _s : Nat) : Nat := min p 60
theorem t (p s : Nat) : f p s ≤ p := Nat.min_le_left ..
theorem u (p s : Nat) : f p s ≤ (2 : Water) := Nat.le_trans (Nat.min_le_right ..) (by decide : (60 : Nat) ≤ 2000)
"""
RECURSIVE = """def st : Nat → Nat | 0 => 0 | n+1 => st n + 1
def wf (n : Nat) : Nat := if h : n = 0 then 0 else wf (n / 2) + (n - n / 2)
termination_by n
mutual
def ev : Nat → Bool | 0 => true | n+1 => od n
def od : Nat → Bool | 0 => false | n+1 => ev n
end
def len : List Nat → Nat | [] => 0 | _ :: t => len t + 1
def g (p : Nat) : Nat := st p + wf p + (if ev p then 1 else 0) + len [p]
"""
FORGE = lambda body: [(M, 'let () =', body + 'let () =')]
# Expected: the text to print, or the reason to refuse.
class Prints(str): pass
OUT = Prints('stays 43077, extra 15577')
CASES = {
 'nothing': ([], OUT),
 'the function changes, the theorem fails': ([(L, '5 * p + 4 * s))', '5 * p - 4 * s))')], 'unsolved goals'),
 'a weaker theorem': ([(L, None, 'theorem weak (p s : Nat) : runoff p s ≤ 2000000 + 1 ∨ True := Or.inr trivial'), (C, USE, USE+', weak')], 'no translation'),
 'the lemma says less than Vox needs': ([(L, LE, 'theorem runoff_nn (p s : Nat) : 0 ≤ runoff p s := Nat.zero_le _\ntheorem runoff_le (p s : Nat) : runoff p s ≤ p := by'), (C, USE, 'using runoff_nn, runoff_mono'), (M, 'runoff_le p s', 'runoff_nn p s')], 'could not be proved'),
 'a lemma is not used': ([(M, '  ghost_ (runoff_mono p q s);\n', '')], 'could not be proved'),
 'rain out of range': ([(M, 'p <= 2_000_000', 'p <= 2_000_001')], 'could not be proved'),
 'sorry': (add('theorem t (p s : Nat) : p < runoff p s := sorry', 't'), 'sorryAx'),
 'an axiom': (add('axiom a (p s : Nat) : p < runoff p s\ntheorem t (p s : Nat) : p < runoff p s := a p s', 't'), 'a is an axiom'),
 'a proof by running code': (add('theorem t (p s : Nat) : runoff p s ≤ p := by\n  have h : runoff 7 3 = 4 := by native_decide\n  exact (fun _ => runoff_le p s) h', 't'), 'requires trusting'),
 'other compiled code': ([(L, '/-- Runoff of', 'def other (p s : Nat) : Nat := p + s + 1\n/-- Runoff of'), (L, 'def runoff (p', '@[implemented_by other] def runoff (p')], 'is not its definition'),
 'other compiled code below': ([(L, '/-- Runoff of', 'def other (p : Nat) : Nat := p + 1\n@[implemented_by other] def five (p : Nat) : Nat := 5 * p\n/-- Runoff of'), (L, 'if 5 * p ≤ s then', 'if five p ≤ s then'), (L, 'unfold runoff', 'unfold runoff five')], 'is not its definition'),
 'arithmetic that could wrap': (add('theorem t (p s : Nat) : runoff p s ≤ p + 4611686018427387903 := Nat.le_trans (runoff_le p s) (Nat.le_add_right ..)', 't'), 'no translation'),
 'a number that does not fit': (add('theorem t (p s : Nat) : 4611686018427387904 ≤ 4611686018427387904 := Nat.le_refl _', 't'), 'does not fit'),
 'a variable without a range': (add('theorem t (p s k : Nat) (h : p ≤ k) : runoff p s ≤ k := Nat.le_trans (runoff_le p s) h', 't'), 'has no range'),
 'integers': (add('theorem t (p s : Int) (h : p ≤ s) : p ≤ s := h', 't'), 'no translation'),
 'another meaning of ≤': (add('def odd : LE Nat := ⟨fun a b => b ≤ a⟩\ntheorem t (p s : Nat) : @LE.le Nat odd p (runoff p s) := runoff_le p s', 't'), 'does not prove the statement for Vox'),
 'results that do not fit': ([(L, None, 'def big (p s : Nat) : Nat := p * 4611686018427387904 + s'), (C, USE, USE + '\nvox_contract big [2, 2] fits (fun p s _ _ => by unfold big; omega) using')], 'omega could not'),
 'a wrong proof that results fit': ([(C, 'Nat.lt_of_le_of_lt (runoff_le p s) (by omega)', 'runoff_le p s')], 'ype mismatch'),
 'recursive functions': (small(RECURSIVE + MIN), Prints('f 5, claim 0')),
 'numerals with another meaning': ([(L, '', UNITS), (C, '', CON.replace('using t', 'using t, u')), (M, '', MAIN)], 'does not prove the statement for Vox'),
 'code replaced through csimp': (small('def g (p : Nat) : Nat := p\ndef fast (p : Nat) : Nat := p + 1\n@[csimp] theorem g_fast : @g = @fast := sorry\n' + G), 'replaces compiled code (csimp)'),
 'a value set at start': (small('def seven : IO Nat := pure 7\n@[init seven] def lim : Nat := 0\n' + LIM), 'is set when the program starts'),
 'printing at start': (small('initialize IO.println "text"\ndef g (p : Nat) : Nat := p\n' + G), 'is set when the program starts'),
 'an opaque constant': (small('opaque g (p : Nat) : Nat\n' + MIN), 'is opaque or partial'),
 'a partial function': (small('partial def g (n : Nat) : Nat := g (n + 1)\n' + MIN), 'is opaque or partial'),
 'other code for recursion': (small('def g._unsafe_rec (p : Nat) : Nat := p + 1\ndef g (p : Nat) : Nat := p\n' + G), 'is not the code of g'),
 'the kernel is skipped': (small('def g (p : Nat) : Nat := p + 1\nset_option debug.skipKernelTC true in\ntheorem no : 1 ≤ 0 := by decide +kernel\ndef f (p _s : Nat) : Nat := g p\ntheorem t (p s : Nat) : f p s ≤ p := absurd no (by decide)\n'), 'but function has type'),
 'output in the contract': ([(C, None, '#eval IO.println "external x : int = \\"y\\""')], 'output from Contracts.lean'),
 'a forged contract': (FORGE('let (bad @ total) = Contract.trust_runoff (fun _ _ -> -1)\n'), 'Unbound value Contract.trust_runoff'),
 'an unchecked cast in Vox code': (FORGE('external more : (int -> int) -> ((x : int) -> {r : int | r > x}) @ total @@ total = "%identity"\n'), 'warning 228'),
 'a lemma for the wrong order': ([(M, 'runoff_mono p q s', 'runoff_mono q p s')], 'could not be proved'),
}
def run(item):
    name, (edits, want) = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in FILES: shutil.copy(here/f, t)
        for f, a, b in edits:
            s = (t/f).read_text()
            if a is None: s += '\n' + b + '\n'
            elif a == '': s = b
            else:
                if a not in s: return name, 'EDIT DID NOT APPLY', a
                s = s.replace(a, b)
            (t/f).write_text(s)
        r = subprocess.run(['sh', str(here/'build.sh'), str(t)], capture_output=True, text=True); out = r.stdout + r.stderr
        ran = (t/'trial').exists()
        good = r.returncode == 0 and want in out if isinstance(want, Prints) else r.returncode != 0 and not ran and want in out
        if name == 'a lemma is not used':
            # A second build in a directory that has a program from an earlier one.
            shutil.copy(here/'main.ml', t); first = subprocess.run(['sh', str(here/'build.sh'), str(t)], capture_output=True)
            (t/'main.ml').write_text(s)
            second = subprocess.run(['sh', str(here/'build.sh'), str(t)], capture_output=True)
            good = good and first.returncode == 0 and second.returncode != 0 and not (t/'trial').exists()
        line = next((l for l in out.split('\n') if 'rror' in l), out.strip()[-90:])
        return name, 'as expected' if good else 'WRONG', line[:150]
with ThreadPoolExecutor(5) as ex: rs = list(ex.map(run, CASES.items()))
for r in rs: print(*r, sep=' | ')
bad = sum(r[1] != 'as expected' for r in rs); print(f'{len(rs)} cases, {bad} wrong'); sys.exit(bad > 0)
