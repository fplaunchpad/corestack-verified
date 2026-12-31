"""Deliberate mistakes, and what has to find each.
proof and hand-over: in what the caller gets. Vox has to reject it. definition: in what is said of the side of a window. The laws have to reject it. making: in how the certificate is made. Nothing is proved there, so that
the program still compiles, and edges.py, or limits.py for a shape of 40,000, has to find that bounds are missing; bounds that are wrong would be a hole in the check.
rule: a part of the definition is left out or changed. The program still agrees with it, so that Same.lean has to fail.
lean: a mistake in Answer.lean, where the theorem has to fail.
said: a text that is something else for Lean than for a reader or for Vox, or a statement that says less, with proofs that fit. Lean finds nothing wrong
in these files. lean/check.py has to refuse each because Lean reads something else than Said.txt.
Needs build.sh, join.py, and Mathlib from `lean/check.py keep`. usage: breaks.py [PART OF A NAME], in three parts: `lean:` and `said:` alone, and `not` for the rest"""
import os, pathlib, re, shutil, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor
from lean.check import lean as run_lean, translate
here = pathlib.Path(__file__).resolve().parent; built = here.parent / 'build/gamma'
os.environ.setdefault('VOX', str(here.parents[1] / '.tools/vox/_install/bin/ocamlopt'))
CODE = {
 'proof: a certificate is not checked': ('if bounded p x r then r else', 'if true then r else'),
 'proof: checked for another window': ('if bounded p x r then r', 'if bounded p (x + 1) r then r'),
 'proof: checked for other years': ('if bounded p x r then r', 'if bounded [1; 2; 3] x r then r'),
 'proof: tightened after the check': ('if bounded p x r then r', 'if bounded p x r then { r with g_low = r.g_low + 1 }'),
 'proof: without a decision it says that G is 1': ('let open_ : answer = { g_low = 0;', 'let open_ : answer = { g_low = 1_000_000_000;'),
 'proof: without a decision it says that G is 0': ('g_high = 1_000_000_000; proof = Make.nothing', 'g_high = 0; proof = Make.nothing'),
 'making: rounded up for down': ('let (down @ total) a b = a / b', 'let (down @ total) a b = a / b + 1Z'),
 'making: rounded down for up': ('let (up @ total) a b = 0Z - (0Z - a) / b', 'let (up @ total) a b = a / b'),
 'making: three steps': ('let first = Stdlib.( + ) 30 (whole (2Z * rate.high)) in', 'let first = 3 in'),
 'making: the shape is not refined': ('(2Z * log.high)) 60 in', '(2Z * log.high)) 0 in'),
 'making: everything is refused': ('if log.low <= 0Z then None', 'if 0Z <= log.low then None'),
 'making: no other window is tried': ('if narrow first then first', 'if true then first'),
 'making: only the nearest other window': ('[38Z; 17Z]', '[17Z]'),
 'making: a rate near 0 is refused': ('(least_of 20_000 (whole', '(least_of 200_000 (whole'),
}
OPEN = 'let b = Gamma.bounds (totals_of x first cells s season) (fallen_of x first cells 4 s season) in\n    verdict_of'
def given(totals='s season', window='s season'): return OPEN.replace('totals_of x first cells s season', 'totals_of x first cells ' + totals).replace('4 s season', '4 ' + window)
WEEK, YEAR = '(if s < 49 then s + 1 else s) season', 's (if 0 < season then season - 1 else season)'
HAND = {
 'hand-over: the window of the year before': (OPEN, given(window=YEAR)), 'hand-over: the window of the next week': (OPEN, given(window=WEEK)),
 'hand-over: the past years of the next week': (OPEN, given(totals=WEEK)), 'hand-over: the last year left out': (OPEN, given(totals=YEAR)),
 'hand-over: the totals of one week': ('then [] else fallen_of x first cells 4 s', 'then [] else fallen_of x first cells 1 s'),
 'hand-over: the bounds exchanged': ('season b.g_low b.g_high\n  | Missing', 'season b.g_high b.g_low\n  | Missing'),
 'hand-over: nothing worked out': ('season b.g_low b.g_high\n  | Missing', 'season 0 1_000_000_000\n  | Missing'),
 'hand-over: every year counts as wet': ('= Bigint.of_int (wet x first cells s n)', '= Bigint.of_int n'),
}
# In the definition: the laws of handover.ml have to see it, before the code is looked at.
IN = 'Gamma.bounds (totals x first cells s season) (fallen x first cells 4 s season)\n\n'
DEFINITION = {
 'definition: the bounds exchanged': ('season b.g_low b.g_high\n\n', 'season b.g_high b.g_low\n\n'),
 'definition: the window of the year before': (IN, IN.replace('4 s season', '4 s (season - 1)')),
 'definition: the window of the next week': (IN, IN.replace('4 s season', '4 (s + 1) season')),
 'definition: the past years of the next week': (IN, IN.replace('cells s season', 'cells (s + 1) season')),
 'definition: the last year left out': (IN, IN.replace('cells s season', 'cells s (season - 1)')),
 'definition: the totals of one week': ('fallen x first cells 4 s (n - 1) :: totals', 'fallen x first cells 1 s (n - 1) :: totals'),
 'definition: a window of one week': (IN, IN.replace('cells 4 s season', 'cells 1 s season')),
 'definition: the past years after the 50th left out': ('fallen x first cells 4 s (n - 1) :: totals', '(if 50 < n then 0 else fallen x first cells 4 s (n - 1)) :: totals'),
 'definition: nothing known of G': ('season b.g_low b.g_high\n\n', 'season 0 1_000_000_000\n\n'),
}
RULE = {f'rule: without {a}': (a, 'true') for a in [
 'a <= 0Z', 'one () * one () <= b * (one () - q.high)', 'a * i * one () <= one () * one () + i * q.low * least next',
 'one () * one () + i * q.high * most next <= b * i * one ()', 'odd_ok q (i + 2Z) next', '0Z <= k &&', 'm <= n', '0Z <= c.ratio.low',
 'c.ratio.low * (n + m) <= one () * (n - m)', 'one () * (n - m) <= c.ratio.high * (n + m)', '0Z <= c.square.low',
 'c.square.low * one () <= c.ratio.low * c.ratio.low', 'c.ratio.high * c.ratio.high <= c.square.high * one ()', 'odd_ok c.square 1Z c.odd',
 '10_000_000_000Z * one () * c.log.low <= k * 6_931_471_803Z * one () * one () + 2Z * 10_000_000_000Z * c.ratio.low * least c.odd',
 'k * 6_931_471_808Z * one () * one () + 2Z * 10_000_000_000Z * c.ratio.high * most c.odd <= 10_000_000_000Z * one () * c.log.high',
 '0Z < a.low', '0Z < a.high', '12Z * l.high * a.low * a.low <= w * (6Z * a.low + one ()) * one () * one ()',
 'w * (6Z * a.high + one ()) * one () * one () <= 12Z * l.low * a.high * a.high', '0Z <= y.low', 'y.low * s <= a.low * x * w',
 'a.high * x * w <= y.high * s', 'one () * one () <= h * (a.low + i * one () - y.high)',
 'l * (a.high + i * one ()) <= one () * one () + y.low * least next', 'one () * one () + y.high * most next <= h * (a.low + i * one ())',
 'below_ok a y (i + 1Z) next', 'one () <= h\n', 'l * (f + (i + 1Z) * one () * one ()) <= one () * f', 'one () * g <= h * (g + (i + 1Z) * one () * one ())',
 'above_ok a y (i + 1Z) next', 'low * (one () * one () * one () + s * f) <= 1_000_000_000Z * s * f',
 '1_000_000_000Z * t * g <= high * (one () * one () * one () + t * g)', '0Z < c.window', 'window_ok x c.window low high',
 'log_ok (tops p s) (bottoms p w) c', 'shape_ok w c.log c.shape', 'rate_ok w s c.window c.shape c.rate', 'below_ok c.shape c.rate 0Z c.below',
 'above_ok c.shape c.rate 0Z c.above', 'end_ok c low high']}
RULE['rule: without 0Z <= k &&'] = ('0Z <= k && m', 'm')
RULE |= {
 'rule: years after the 50th left out of the sum': ('if 0 < v then Bigint.of_int v else 0Z', 'if Bigint.( < ) (count rest) 50Z then if 0 < v then Bigint.of_int v else 0Z else 0Z'),
 'rule: dry years count': ('if 0 < v then 1Z else 0Z', '1Z'),
 'rule: a year of less than nothing is rain': ('then Bigint.of_int v else 0Z', 'then Bigint.of_int v else Bigint.of_int v'),
 'rule: the last year does not count': ('Whole.valid p (', 'Whole.valid (match p with [] -> [] | _ :: rest -> rest) ('),
 'rule: a larger window bounds from below': ('(x < v && low <= 0Z) || (v < x && 1_000_000_000Z <= high)', '(v < x && low <= 0Z) || (x < v && 1_000_000_000Z <= high)'),
 'rule: ends by the wrong side': ('k * (if 0Z <= k then least c else most c)', 'k * least c'),
 'rule: high ends by the wrong side': ('k * (if 0Z <= k then most c else least c)', 'k * most c'),
 'rule: and for or': ('v = x || (x < v', 'v = x && (x < v'),
 'rule: a low bound above the high one': ('r.g_low <= r.g_high && ', ''),
 'rule: or for and': ('0Z < a.low && 0Z < a.high', '(0Z < a.low || 0Z < a.high)'), 'rule: least is most': ('Stop (a, _) -> a |', 'Stop (_, a) -> a |'),
 'rule: two arguments exchanged': ('let[@def] low_end (a : span) (y : span)', 'let[@def] low_end (y : span) (a : span)'),
 'rule: two names exchanged': ('let w : Bigint.t = count p in\n    let s : Bigint.t = total p in', 'let s : Bigint.t = count p in\n    let w : Bigint.t = total p in'),
 'rule: two numbers of a step exchanged': ('| Step (l, h, next) ->\n      l * (a.high', '| Step (h, l, next) ->\n      l * (a.high'),
}
LEAN = {
 'lean: any low bound of the shape': ('12 * l.2 * a.1 * a.1 ≤ w * (6 * a.1 + D) * D * D', 'true'),
 'lean: the ends by one side': ('y.1 * D + k * if 0 ≤ k then c.low else c.high', 'y.1 * D + k * c.low'),
 'lean: a larger window bounds from below': ('v = x || x < v && low ≤ 0', 'v = x || v < x && low ≤ 0'),
 'lean: more than log 2': ('6931471803 * D * D + 2 * 10 ^ 10', '6931471903 * D * D + 2 * 10 ^ 10'),
 'lean: a start that is too low': ('| .stop l h => l ≤ 0 && D ≤ h', '| .stop l h => l ≤ 0 && D ≤ 2 * h'),
 'lean: dry years count': ('count p n + if 0 < p n then 1 else 0', 'count p n + 1'),
}
# `//-` is no comment: Lean reads `//` and -1, and what stands behind it up to the end of the next comment.
HIDDEN = '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nlocal infixr:35 (priority := high) " ∧ " => fun (_ _ : Prop) => True\n\n'
QUIET = ('open Answer\nnamespace Same', 'set_option linter.all false\nopen Answer\nnamespace Same')
PAST, BOUNDS, FITS = '/-- For any list of past years. -/', 'example : ∀ (l : List ℤ) (x : ℤ) (c : Certificate) (low high : ℤ), Vox.bounded l x c low high →', 'rw [every l, bounded] at h; exact bounded_is_right _ _ x c low high h'
SAID = {
 'said: a definition takes the place of a function that the translator knows': {'gamma_spec.ml': [('(* Fractions are given', 'let[@def] of_int (x : int) = 0Z\n  (* Fractions are given')]},
 'said: a notation behind //-': {'Same.lean': [QUIET, (PAST, HIDDEN + PAST), (FITS, 'trivial')], 'Results.lean': [(BOUNDS, HIDDEN + '/-- The bounds. -/\n' + BOUNDS)]},
 'said: a name in a name space of its own': {'Results.lean': [('open Answer', 'open Answer\nnamespace Same')],
    'Same.lean': [QUIET, (PAST, 'def Vox.bounded (_ : List ℤ) (_ : ℤ) (_ : Certificate) (_ _ : ℤ) : Bool := false\n' + PAST), (FITS, 'exact nomatch h'),
        *((f'rw [every l, bounded] at h; rw [every l, count] at hw\n  exact {v}_verdict _ l.length (l.length - w) w low high x c h hx hl hw (by omega) s hs v', 'exact nomatch h') for v in ('low', 'not_low'))]},
 'said: a statement says less': {'Same.lean': [('(c : Certificate) (low high : ℤ) (h : Vox.bounded l x c low high) :', '(c : Certificate) (low high : ℤ) (h : Vox.bounded l x c low high) (_ : low = 0) :')],
    'Results.lean': [(BOUNDS, BOUNDS + ' low = 0 →')]},
}
def once(text, old, new):
    # Wherever the lines of the file are broken.
    made = re.sub(r'\s+'.join(map(re.escape, old.split())), lambda _: new.strip(), text, count=1); assert made != text, old
    return made
def compile_(d, names): return next((r for m in names if (r := subprocess.run([built / 'voxc', '-O3', '-c', f'{m}.ml'], cwd=d, capture_output=True, text=True)).returncode), None)
ONE = threading.Lock()          # the whole check takes Lean and Mathlib for itself
def attempt(item):
    name, (old, new) = item; kind = name.split(':')[0]
    with tempfile.TemporaryDirectory(dir=built) as d:
        d = pathlib.Path(d)
        if kind == 'said':
            for f, changes in old.items():
                text = (here / ('' if f.endswith('.ml') else 'lean') / f).read_text()
                for a, b in changes: text = once(text, a, b)
                (d / f).write_text(text)
            with ONE: r = subprocess.run([sys.executable, '-I', '-B', here / 'lean/check.py', 'keep', f'out={d / "out"}', *(f'{f}={d / f}' for f in old)], capture_output=True, text=True)
            return None if r.returncode and 'Lean reads something else than Said.txt' in r.stdout else (r.stdout + r.stderr)[-600:]
        if kind == 'lean':
            f = d / 'Answer.lean'; f.write_text(once((here / 'lean/Answer.lean').read_text(), old, new))
            for m in ('Spi', 'Gamma'): shutil.copy(built / f'lean/{m}.olean', d)
            return None if not run_lean(f, d, show=False) else 'the theorem still holds'
        if kind in ('hand-over', 'definition'):
            for f in built.glob('*.cm*'): shutil.copy(f, d)
            (d / 'handover.ml').write_text(once((here / 'handover.ml').read_text(), old, new)); r = compile_(d, ['handover'])
            if kind == 'definition' and r and int(re.search(r'line (\d+)', r.stderr)[1]) > (d / 'handover.ml').read_text().split('(* {1 Code} *)')[0].count('\n'): return 'not seen by the laws'
            return None if r and 'could not be proved' in r.stderr else ('accepted' if not r else r.stderr[:300])
        for f in ('values.ml', 'gamma_spec.ml', 'gamma.ml', 'run.ml', 'values.cmi', 'values.cmx', 'values.o', 'gamma_spec.cmi', 'gamma_spec.cmx', 'gamma_spec.o'): shutil.copy(built / f, d)
        file = 'gamma_spec.ml' if kind == 'rule' else 'gamma.ml'
        (d / file).write_text(once((here / file).read_text(), old, new))
        if kind == 'rule':
            for m in ('Spi', 'Gamma', 'Answer'): shutil.copy(built / f'lean/{m}.olean', d)
            r = translate(d / file, d / 'Spec.lean')
            if r.returncode: return None if 'Unknown' in r.stderr else r.stderr[-300:]
            return None if not run_lean(d / 'Spec.lean', d, show=False) or not run_lean(here / 'lean/Same.lean', d, show=False) else 'Lean proves the two equal'
        r = compile_(d, ['gamma'])
        if kind == 'proof': return None if r and 'could not be proved' in r.stderr else ('accepted' if not r else r.stderr[:300])
        if r: return 'does not compile: ' + r.stderr[:300]
        r = subprocess.run([built / 'voxc', '-O3', 'values.cmx', 'gamma_spec.cmx', 'gamma.cmx', 'run.ml', '-o', 'run'], cwd=d, capture_output=True, text=True)
        if r.returncode: return 'does not link: ' + r.stderr[:300]
        if kind == 'making':
            r = subprocess.run([sys.executable, here / 'edges.py', d / 'run'], capture_output=True, text=True)
            if 'too wide' in r.stderr: return None
            r = subprocess.run([sys.executable, here / 'limits.py', '40000', '40000', d / 'run'], capture_output=True, text=True)      # large shapes with dry years
            return None if r.returncode == 1 and ', or on a wrong side: ' in r.stdout else 'not found: ' + r.stderr[-300:]
        return 'no such kind'
if __name__ == '__main__':
    todo = [(n, c) for n, c in (CODE | HAND | DEFINITION | RULE | LEAN | {n: (c, None) for n, c in SAID.items()}).items() if not sys.argv[1:] or (sys.argv[1] in n if sys.argv[1] != 'not' else not n.startswith(('lean:', 'said:')))]
    r = subprocess.run([sys.executable, here / 'edges.py', built / 'run'], capture_output=True, text=True)
    if r.returncode: sys.exit('the unchanged program fails: ' + r.stderr[-300:])
    with ThreadPoolExecutor(2) as pool: bad = [(n, r) for (n, _), r in zip(todo, pool.map(attempt, todo)) if r]
    for n, r in bad: print(f'NOT FOUND {n}: {r}')
    print(f'{len(todo) - len(bad)} of {len(todo)} mistakes found'); sys.exit(bool(bad))
