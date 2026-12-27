"""Deliberate mistakes, and what has to find each.
proof and hand-over: in what the caller gets. Vox has to reject it. making: in how the certificate is made. Nothing is proved there, so that
the program still compiles, and edges.py has to find that bounds are missing; bounds that are wrong would be a hole in the check.
rule: a part of the definition is left out or changed. The program still agrees with it, so that lean/same.py has to find it in the text,
and join.py by a certificate on which the mistaken definition and Lean disagree. NO_TEXT and NO_CASE say where only one of them can.
lean: a mistake in Answer.lean, where the theorem has to fail.
Needs build.sh, join.py, and Mathlib from `lean/check.py keep`. usage: breaks.py [PART OF A NAME], in two parts: `lean:` alone, and `not` for the rest"""
import os, pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from lean.check import lean as run_lean
here = pathlib.Path(__file__).resolve().parent; built = here.parent / 'build/gamma'
os.environ.setdefault('VOX', str(here.parents[1] / '.tools/vox/_install/bin/ocamlopt'))
CODE = {
 'proof: a certificate is not checked': ('if bounded p x r then r else', 'if true then r else'),
 'proof: checked for another window': ('if bounded p x r then r', 'if bounded p (x + 1) r then r'),
 'proof: checked for other years': ('if bounded p x r then r', 'if bounded [: 1; 2; 3 :] x r then r'),
 'proof: tightened after the check': ('if bounded p x r then r', 'if bounded p x r then { r with g_low = r.g_low + 1 }'),
 'proof: without a decision it says that G is 1': ('let open_ : answer = { g_low = 0;', 'let open_ : answer = { g_low = 1_000_000_000;'),
 'proof: without a decision it says that G is 0': ('g_high = 1_000_000_000; proof = Make.nothing', 'g_high = 0; proof = Make.nothing'),
 'making: rounded up for down': ('let down a b = a / b', 'let down a b = a / b + 1Z'),
 'making: rounded down for up': ('let up a b = 0Z - (0Z - a) / b', 'let up a b = a / b'),
 'making: three steps': ('whole (2Z * rate.high)', 'min 3 (whole (2Z * rate.high))) |> (fun _ -> 3'),
 'making: the shape is not refined': ('(2Z * log.high)) 60 in', '(2Z * log.high)) 0 in'),
 'making: everything is refused': ('if log.low <= 0Z then None', 'if 0Z <= log.low then None'),
 'making: no other window is tried': ('| Some (_, low, high) when', '| Some _ -> first | None when true -> first\n    | Some (_, low, high) when'),
}
HAND = {
 'hand-over: the window of the year before': ('let now = fallen_of x first cells 4 s season in\n  let g', 'let now = fallen_of x first cells 4 s (season - 1) in\n  let g'),
 'hand-over: the totals of one week': ('let v = fallen_of x first cells 4 s m in', 'let v = fallen_of x first cells 1 s m in'),
 'hand-over: years in the other order': ('let q = Iarray.append p [: v :] in', 'let q = Iarray.append [: v :] p in'),
 'hand-over: the bounds exchanged': ('season b.g_low b.g_high in', 'season b.g_high b.g_low in'),
 'hand-over: the season counts as a past year': ('let totals = totals x first cells s season in', 'let totals = totals x first cells s (if season < 200 then season + 1 else season) in'),
 'hand-over: every year counts as wet': ('count p n = Bigint.of_int (wet x first cells s n) &&', 'count p n = Bigint.of_int n &&'),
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
 'log_ok (tops p s n) (bottoms p w n) c', 'shape_ok w c.log c.shape', 'rate_ok w s c.window c.shape c.rate', 'below_ok c.shape c.rate 0Z c.below',
 'above_ok c.shape c.rate 0Z c.above', 'end_ok c low high']}
RULE['rule: without 0Z <= k &&'] = ('0Z <= k && m', 'm')
RULE |= {
 'rule: dry years count': ('if 0 < item p (n - 1) then 1Z else 0Z', '1Z'),
 'rule: a year of less than nothing is rain': ('then Bigint.of_int (item p (n - 1)) else 0Z', 'then Bigint.of_int (item p (n - 1)) else Bigint.of_int (item p (n - 1))'),
 'rule: the last year does not count': ('Whole.valid p (Iarray.length p)', 'Whole.valid p (Iarray.length p - 1)'),
 'rule: a larger window bounds from below': ('(x < v && low <= 0Z) || (v < x && 1_000_000_000Z <= high)', '(v < x && low <= 0Z) || (x < v && 1_000_000_000Z <= high)'),
 'rule: ends by the wrong side': ('k * (if 0Z <= k then least c else most c)', 'k * least c'),
 'rule: high ends by the wrong side': ('k * (if 0Z <= k then most c else least c)', 'k * most c'),
 'rule: and for or': ('v = x || (x < v', 'v = x && (x < v'),
 'rule: a low bound above the high one': ('r.g_low <= r.g_high && ', ''),
}
# Written differently in the two languages, or the same words nested in another way: only running both can tell.
NO_TEXT = {'rule: dry years count', 'rule: a year of less than nothing is rain', 'rule: and for or'}
# No line of join.py breaks this condition alone: only the text can tell.
NO_CASE = {f'rule: without {a}' for a in ('0Z <= k &&', 'm <= n', '0Z <= c.ratio.low', '0Z <= c.square.low', '0Z < a.low', '0Z <= y.low', '0Z < c.window')} | {'rule: a low bound above the high one'}
LEAN = {
 'lean: any low bound of the shape': ('12 * l.2 * a.1 * a.1 ≤ w * (6 * a.1 + D) * D * D', 'true'),
 'lean: the ends by one side': ('y.1 * D + k * if 0 ≤ k then c.low else c.high', 'y.1 * D + k * c.low'),
 'lean: a larger window bounds from below': ('v = x || x < v && low ≤ 0', 'v = x || v < x && low ≤ 0'),
 'lean: more than log 2': ('6931471803 * D * D + 2 * 10 ^ 10', '6931471903 * D * D + 2 * 10 ^ 10'),
 'lean: a start that is too low': ('| .stop l h => l ≤ 0 && D ≤ h', '| .stop l h => l ≤ 0 && D ≤ 2 * h'),
 'lean: dry years count': ('count p n + if 0 < p n then 1 else 0', 'count p n + 1'),
}
def once(text, old, new):
    assert old in text and old != new, old
    return text.replace(old, new, 1)
def compile_(d, names): return next((r for m in names if (r := subprocess.run([built / 'voxc', '-O3', '-c', f'{m}.ml'], cwd=d, capture_output=True, text=True)).returncode), None)
def attempt(item):
    name, (old, new) = item; kind = name.split(':')[0]
    with tempfile.TemporaryDirectory(dir=built) as d:
        d = pathlib.Path(d)
        if kind == 'lean':
            f = d / 'Answer.lean'; f.write_text(once((here / 'lean/Answer.lean').read_text(), old, new))
            for m in ('Spi', 'Gamma'): shutil.copy(built / f'lean/{m}.olean', d)
            return None if not run_lean(f, d, show=False) else 'the theorem still holds'
        if kind == 'hand-over':
            for f in built.glob('*.cm*'): shutil.copy(f, d)
            (d / 'handover.ml').write_text(once((here / 'handover.ml').read_text(), old, new)); r = compile_(d, ['handover'])
            return None if r and 'could not be proved' in r.stderr else ('accepted' if not r else r.stderr[:300])
        for f in ('values.ml', 'gamma_spec.ml', 'gamma.ml', 'run.ml', 'values.cmi', 'values.cmx', 'values.o', 'gamma_spec.cmi', 'gamma_spec.cmx', 'gamma_spec.o'): shutil.copy(built / f, d)
        file = 'gamma_spec.ml' if kind == 'rule' else 'gamma.ml'
        (d / file).write_text(once((here / file).read_text(), old, new))
        if kind == 'rule':
            r = subprocess.run([sys.executable, here / 'lean/same.py', d / file], capture_output=True, text=True)
            if (name in NO_TEXT) != (r.returncode == 0): return 'the text is the same' if r.returncode == 0 else 'the text differs after all'
            if name in NO_CASE: return None
        r = compile_(d, ['gamma'] if kind != 'rule' else ['gamma_spec', 'gamma'])
        if kind == 'proof': return None if r and 'could not be proved' in r.stderr else ('accepted' if not r else r.stderr[:300])
        if r: return 'does not compile: ' + r.stderr[:300]
        r = subprocess.run([built / 'voxc', '-O3', 'values.cmx', 'gamma_spec.cmx', 'gamma.cmx', 'run.ml', '-o', 'run'], cwd=d, capture_output=True, text=True)
        if r.returncode: return 'does not link: ' + r.stderr[:300]
        if kind == 'making':
            r = subprocess.run([sys.executable, here / 'edges.py', d / 'run'], capture_output=True, text=True)
            return None if 'too wide' in r.stderr else 'not found: ' + r.stderr[-300:]
        got = subprocess.run([d / 'run', 'check'], stdin=open(built / 'join.txt'), capture_output=True, text=True).stdout.split()
        return None if got != (built / 'join.answers').read_text().split() else 'the certificates do not see it'
if __name__ == '__main__':
    todo = [(n, c) for n, c in (CODE | HAND | RULE | LEAN).items() if not sys.argv[1:] or (sys.argv[1] in n if sys.argv[1] != 'not' else not n.startswith('lean:'))]
    with ThreadPoolExecutor(2 if sys.argv[1:] == ['lean:'] else 3) as pool: bad = [(n, r) for (n, _), r in zip(todo, pool.map(attempt, todo)) if r]
    for n, r in bad: print(f'NOT FOUND {n}: {r}')
    print(f'{len(todo) - len(bad)} of {len(todo)} mistakes found'); sys.exit(bool(bad))
