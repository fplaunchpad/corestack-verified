"""Apply one deliberate mistake at a time to the proved files. Vox has to reject each. Run build.sh first.

B has one change each. PAIRS make the same mistake in the definition and in the program, so that the
program still satisfies the definition: only a law can reject them, and the file of that law is given.
TESTED are such pairs that no law can reject, as they change a number that the rule only states: Vox
accepts them, and the examples of edges.ml have to fail."""
import pathlib, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).parent.resolve(); out = here.parent/'build'/'deforestation'
FILES = 'risk_spec spreading lines threshold classes tables stage risk laws meaning totals'.split()
B = [
 ('nothing changed', 'risk', 'open Values', 'open Values'),
 # inputs
 ('accepts a distance of 24 m with forest', 'threshold', '25 <= distance', '24 <= distance'),
 ('accepts any distance without forest', 'threshold', 'if state = 0 then distance = 0', 'if state = 0 then true'),
 ('reads the distance of an unknown state', 'threshold', 'else state = -1', 'else state = -1 && distance = 0'),
 ('reads the division outside', 'threshold', '  v = 0\n  ||', '  (v = 0 && get m.division i >= 0)\n  ||'),
 ('accepts division 1000', 'threshold', 'g <= 999', 'g <= 1000'),
 ('compares the years with a difference that wraps', 'threshold', '0 < d && d <= 100', 'd <= 100'),
 ('accepts more pixels', 'threshold', 'm.inside <= 16_777_216', 'm.inside <= 16_777_217'),
 ('accepts ahead = 0', 'threshold', '1 <= m.ahead', '0 <= m.ahead'),
 # losses and threshold
 ('counts an unknown state as lost', 'threshold', 'get after i = 0 &&', 'get after i <= 0 &&'),
 ('counts losses outside', 'threshold', 'get inside i = 1 && get after', 'get after'),
 ('takes the largest distance', 'threshold', 'd < c then d', 'd > c then d'),
 ('forgets that there was no distance before', 'threshold', 'if a = 0 || d < c', 'if d < c'),
 ('asks for more than 99.5%', 'threshold', '1000 * sum >= 995 * all', '1000 * sum > 995 * all'),
 ('asks for 99%', 'threshold', '1000 * sum >= 995 * all', '1000 * sum >= 990 * all'),
 ('takes the upper middle of the bin', 'threshold', '25 * k + 12', '25 * k + 13'),
 ('bins start at 25 and not at the smallest', 'threshold', 'get m.d1 i - low) 25', 'get m.d1 i - 25) 25'),
 ('bins from the losses of the last period', 'threshold', 'if is_lost m.inside m.s1 m.s3 i then Int', 'if is_lost m.inside m.s2 m.s3 i then Int'),
 ('has room for too few bins', 'threshold', '4_000', '3_999'),
 # classes
 ('takes the power 28', 'classes', '(raise (Bigint.of_int d) 29)', '(raise (Bigint.of_int d) 28)'),
 ('limits not reached by equality', 'classes', 'if p >= h then i', 'if p > h then i'),
 ('swaps the two powers of a limit', 'classes', '(raise (Bigint.of_int far) (29 - i)) (raise 25Z i)', '(raise (Bigint.of_int far) i) (raise 25Z (29 - i))'),
 ('class 2 at N', 'classes', 'if d >= far then begin', 'if d > far then begin'),
 ('no + 1 in the class', 'classes', '1 l + 1 in', '1 l in'),
 # regions
 ('takes the distance of the prediction for the table', 'tables', 'let d = get s.near i', 'let d = get s.near_now i'),
 ('takes the distance of the first year for the prediction', 'tables', 'let d = get s.near_now i', 'let d = get s.near i'),
 ('counts pixels of an unknown later state', 'tables', 'v = 0 || v = 1) then', 'v = 0 || v = 1 || v = -1) then'),
 ('puts division 0 with the class before', 'tables', '1000 * (c - 1) + g in', '999 * (c - 1) + g in'),
 ('one division too few in the sum of a class', 'tables', 'if g = 1000 then v', 'if g = 999 then v'),
 ('adds counted pixels as lost ones', 'tables', 'v + lost_at t (region c g)', 'v + all_at t (region c g)'),
 ('a rate of 0 is no rate', 'tables', 'let a = all_at t r in', 'let a = lost_at t r in'),
 ('the lower class in a tie', 'tables', 'if a - c <= c - b then a else b', 'if a - c < c - b then a else b'),
 ('gap 2 takes the nearest', 'tables', 'if b = 0 || s.choice = 2 then a', 'if b = 0 then a'),
 ('gap 2 has no answer below', 'tables', 'if a = 0 then b else', 'if a = 0 then (if s.choice = 2 then 0 else b) else'),
 ('gap 0 takes the nearest', 'tables', 'if s.choice = 0 then 0\n', 'if s.choice > 2 then 0\n'),
 ('skips the sum of the own class', 'tables', 'if known s k own then own else', 'if own = 0 then own else'),
 ('says that the rate comes from the class itself', 'tables', 'origin = c; hit = class_lost_at', 'origin = own; hit = class_lost_at'),
 # spreading
 ('a region at P exactly is not full', 'spreading', 'top <= Bigint.mul w yn', 'top < Bigint.mul w yn'),
 ('stops after the first round', 'spreading', 'if after.f = f then', 'if true then'),
 ('forgets what the full regions took', 'spreading', 'let r = Bigint.sub t (Bigint.mul 625_000_000Z f) in\n    ghost_ (next', 'let r = t in\n    ghost_ (next'),
 ('weighs without the pixels', 'spreading', 'o = Bigint.add (Bigint.mul h.count h.w) o', 'o = Bigint.add h.w o'),
 ('takes the last denominator for all', 'spreading', 'let e = Bigint.mul d a in', 'let e = a in'),
 ('rounds up', 'spreading', '= 1 then low\n', '= 1 then high\n'),
 ('lets a pixel have more than P', 'spreading', 'if Bigint.mul 625_000_000Z bottom <= top then begin', 'if Bigint.mul 625_000_001Z bottom <= top then begin'),
 # stage
 ('leaves regions without a loss out of the table', 'stage', 'let a = all_at t q in', 'let a = lost_at t q in'),
 ('turns the list round', 'stage', 'make_spots t q ({ in_class = c + 1; in_division = q - 1000 * c; pixels = n } :: rest)', 'make_spots t q (rest @ [{ in_class = c + 1; in_division = q - 1000 * c; pixels = n }])'),
 ('refuses an amount that is all the room', 'stage', 'if room p < Bigint.of_int total then', 'if room p <= Bigint.of_int total then'),
 ('says no room for no rate', 'stage', 'answer = No_rate }', 'answer = No_room }'),
 ('0 for a state that is not known', 'stage', 'if w = 0 then 0 else -1) else -1', 'if w = 0 then 0 else 0) else -1'),
 ('0 outside', 'stage', 'if w = 0 then 0 else -1) else -1', 'if w = 0 then 0 else -1) else 0'),
 ('rest without the pixels at the end', 'stage', 'rest = total - sum', 'rest = 0'),
 ('subtracts the -1 of a pixel', 'stage', '(if 0 < w then a + w else a)', '(a + w)'),
 # the whole
 ('the test spreads the loss of all years', 'risk', 'let t = seen m later in', 'let t = seen m all in'),
 ('divides by the years ahead', 'risk', 'Bigint.of_int m.ahead)) (Bigint.of_int l)', 'Bigint.of_int m.ahead)) (Bigint.of_int m.ahead)'),
 ('one year too few', 'risk', 'Bigint.sub (Bigint.of_int m.year3) (Bigint.of_int m.year1)', 'Bigint.sub (Bigint.of_int m.year3) (Bigint.of_int m.year2)'),
 ('refuses when nothing was lost in the last period', 'risk', 'if all = 0 then', 'if later = 0 then'),
 ('gives the test twice', 'risk', 'let r = Risk { threshold; test; application } in', 'let r = Risk { threshold; test; application = test } in'),
 # the definition
 ('definition: the lower class in a tie', 'risk_spec', 'up - c <= c - down', 'up - c < c - down'),
 ('definition: bins of 24 m', 'risk_spec', 'item m.d1 i - low) 25', 'item m.d1 i - low) 24'),
 ('definition: N at the upper end', 'risk_spec', 't.low + 25 * t.k + 12', 't.low + 25 * t.k + 25'),
 ('definition: the exact density has no limit', 'risk_spec', 'then Real.of_bigint 625_000_000Z else y', 'then y else y'),
 ('definition: all pixels count as room', 'risk_spec', 'if 0 < h.l then', 'if 0 <= h.l then'),
 ('definition: the densities may add up to less', 'risk_spec', 'exact_sum x p === Real.of_bigint (Bigint.of_int t))', 'Real.le (exact_sum x p) (Real.of_bigint (Bigint.of_int t)))'),
 ('definition: a density need not be rounded down', 'risk_spec', 'Real.lt y (Real.of_bigint (Bigint.add (Bigint.of_int d) 1Z))', 'Real.lt y (Real.of_bigint (Bigint.add (Bigint.of_int d) 2Z))'),
 # laws that are not true
 ('law: rest is always 0', 'laws', '(p.rest = 0 || p.rest < movable s (Iarray.length s.within))', '(p.rest = 0)'),
 ('law: a pixel has a density of another division', 'totals', 'has_density c g (item p.densities i)', 'has_density c (g + 1) (item p.densities i)'),
 ('law: the steps between the limits are 24 / N', 'classes', '= Bigint.mul (limit far i) 25Z}', '= Bigint.mul (limit far i) 24Z}'),
 ('law: fewer than 99.5% are enough', 'totals', '199 * all && 200', '200 * all && 200'),
 ('law: a pixel gets less than P', 'laws', '&& item p.densities i <= 625_000_000\n', '&& item p.densities i < 625_000_000\n'),
]
# A change is (file, old, new), or with 'all' at the end for every place in the file.
PAIRS = [
 ('the application learns from the second period', 'totals', [('risk_spec', 'before = m.s1; after = m.s3; near = m.d1', 'before = m.s2; after = m.s3; near = m.d2'),
   ('risk', 'counted_def m.inside m.s1 m.s3 (n - 1)', 'counted_def m.inside m.s2 m.s3 (n - 1)')]),
 ('the test learns from both periods', 'totals', [('risk_spec', 'after = m.s2; near = m.d1', 'after = m.s3; near = m.d1'),
   ('risk', 'counted_def m.inside m.s1 m.s2 (n - 1)', 'counted_def m.inside m.s1 m.s3 (n - 1)')]),
 ('the test starts from the first year', 'totals', [('risk_spec', 'now = m.s2; near_now = m.d2', 'now = m.s1; near_now = m.d1')]),
 ('the test takes the column inside for the division', 'totals', [('risk_spec', 'part = m.division; before = m.s1; after = m.s2', 'part = m.inside; before = m.s1; after = m.s2')]),
 ('the application never refuses a class', 'totals', [('risk_spec', 'now = m.s3; near_now = m.d3;\n  limit = far; choice = m.gap', 'now = m.s3; near_now = m.d3;\n  limit = far; choice = (if m.gap = 0 then 1 else m.gap)')]),
 ('the test takes the nearest class for the next higher', 'totals', [('risk_spec', 'choice = m.gap', 'choice = (if m.gap = 2 then 1 else m.gap)')]),
 ('the test spreads the loss of all years', 'totals', [('risk_spec', 'losses m.inside m.s2 m.s3 (size m)', 'losses m.inside m.s1 m.s3 (size m)'),
   ('risk', 'l = losses m.inside m.s2 m.s3 (size m)', 'l = losses m.inside m.s1 m.s3 (size m)'), ('risk', 'Threshold.losses_range m.inside m.s2 m.s3', 'Threshold.losses_range m.inside m.s1 m.s3'), ('risk', 'seen m later', 'seen m all')]),
 ('the years ahead are forgotten', 'totals', [('risk_spec', '(Bigint.mul 625_000_000Z (Bigint.of_int m.ahead))', '625_000_000Z'), ('risk', '(Bigint.mul 625_000_000Z (Bigint.of_int m.ahead))', '625_000_000Z')]),
 ('a state that is not known counts as forest that stayed', 'totals', [('risk_spec', '(item after i = 0 || item after i = 1)', '(item after i = 0 || item after i = 1 || item after i = -1)'),
   ('tables', 'v = 0 || v = 1) then', 'v = 0 || v = 1 || v = -1) then')]),
 ('99% of the losses are enough', 'totals', [('risk_spec', '995 *', '990 *'), ('threshold', '995 *', '990 *')]),
 ('N is the upper middle of the bin', 'totals', [('risk_spec', '25 * t.k + 12', '25 * t.k + 13'), ('threshold', '25 * k + 12', '25 * k + 13')]),
 ('a class has 999 divisions', 'totals', [('tables', 's c 1000', 's c 999', 'all'), ('tables', '(j + 1) 1000', '(j + 1) 999', 'all'), ('tables', 'g = 1000 then v', 'g = 999 then v', 'all'), 
   ('tables', 'g <= 1000}', 'g <= 999}', 'all'), ('tables', 'in 1000 - g', 'in 999 - g', 'all'), ('tables', '(instead s c) 1000', '(instead s c) 999', 'all'), ('risk_spec', 's c 1000', 's c 999', 'all')]),
 ('the own class is passed over', 'totals', [('risk_spec', 'if in_table s (class_in r) then class_in r else instead', 'instead'), ('tables', 'if known s k own then own else instead_at', 'instead_at')]),
 ('the limits are uneven', 'classes', [('risk_spec', '(29 - i)) (power 25Z i)', '(28 - i)) (power 25Z i)'), ('classes', '(29 - i)) (power 25Z i)', '(28 - i)) (power 25Z i)'), ('classes', '(29 - i)) (raise 25Z i)', '(if i > 28 then 0 else 28 - i)) (raise 25Z i)'),
   ('classes', 'let rec (raise @ total)', 'let (no_power @ total) (x : Bigint.t) : {u : unit | power x (-1) = 1Z && power x 0 = 1Z} = ghost_ (power_def x (-1); power_def x 0)\n\nlet rec (raise @ total)'),
   ('classes', '    ghost_ (limit_def far i);\n', '    ghost_ (limit_def far i; no_power (Bigint.of_int far));\n'), ('classes', 'power_def (Bigint.of_int far) 0;', 'power_def (Bigint.of_int far) (-1);')]),
 ('the last region of the prediction is not listed', 'meaning', [('risk_spec', 'let[@def] rec spots (s : stage) (r : int) : spot list =\n  if r < 30_000', 'let[@def] rec spots (s : stage) (r : int) : spot list =\n  if r < 29_999'),
   ('stage', 'spots_def s 30_000', 'spots_def s 29_999'), ('stage', 'make_spots t 30_000', 'make_spots t 29_999'),
   ('stage', '(make_spots @ total) (t : tally) (r : from)', '(make_spots @ total) (t : tally) (r : {r : int | 0 <= r && r <= 29_999})')]),
]
TESTED = [
 ('years up to 101', [('risk_spec', '<= 100Z', '<= 101Z'), ('threshold', 'd <= 100)', 'd <= 101)')]),
 ('distances below 100,000', [('risk_spec', 'distance <= 100_000', 'distance <= 99_999'), ('threshold', 'then 25 <= distance && distance <= 100_000', 'then 25 <= distance && distance <= 99_999')]),
 ('distances from 26', [('risk_spec', '25 <= distance', '26 <= distance'), ('threshold', 'then 25 <= distance', 'then 26 <= distance')]),
 ('no division 999', [('risk_spec', 'item m.division i <= 999', 'item m.division i <= 998'), ('threshold', 'g <= 999', 'g <= 998')]),
 ('ahead up to 99', [('risk_spec', 'm.ahead <= 100', 'm.ahead <= 99'), ('threshold', 'm.ahead <= 100', 'm.ahead <= 99')]),
 ('one pixel fewer', [('risk_spec', 'size m <= 16_777_216', 'size m <= 16_777_215'), ('threshold', 'm.inside <= 16_777_216', 'm.inside <= 16_777_215')]),
]
def place(path, said):
    """The definition or law at which Vox stopped."""
    at = int(re.search(r'line(?:s)? (\d+)', said)[1])
    return re.findall(r'^(?:let|and)[^\n(]*?(?:rec )?\(?(\w+)(?: @|[ :])', '\n'.join(path.read_text().split('\n')[:at]), re.M)[-1]
def attempt(name, edits, tested=False):
    voxc = here.parent/'areas'/'voxc'; first = min(FILES.index(e[0]) for e in edits)
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t)
        for x in out.iterdir():
            if x.suffix in ('.cmi', '.cmx', '.o') and x.stem not in FILES[first:] + ['run', 'edges']: shutil.copy(x, t)
        for x in FILES[first:]:
            s = (here/f'{x}.ml').read_text()
            for f, a, b, *every in edits:
                if f != x: continue
                if a not in s: return name, 'NOT FOUND', f'{a} in {x}'
                s = s.replace(a, b) if every else s.replace(a, b, 1)
            (t/f'{x}.ml').write_text(s)
            r = subprocess.run([voxc, '-c', f'{x}.ml'], cwd=t, capture_output=True, text=True); said = r.stdout + r.stderr
            if r.returncode: return (name, 'rejected', f'in {x}, {place(t/(x + ".ml"), said)}') if 'could not be proved' in said else (name, 'OTHER ERROR', said[:400])
        if not tested: return name, 'ACCEPTED', ''
        shutil.copy(here/'edges.ml', t)
        r = subprocess.run([voxc, *(f'{x}.cmx' for x in BEFORE + FILES), 'edges.ml', '-o', 'edges'], cwd=t, capture_output=True, text=True)
        if r.returncode: return name, 'OTHER ERROR', (r.stdout + r.stderr)[:400]
        r = subprocess.run([t/'edges'], capture_output=True, text=True)
        return (name, 'found by the examples', (r.stdout + r.stderr).splitlines()[0]) if r.returncode else (name, 'ACCEPTED', '')
BEFORE = 'vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_real values fill by_key'.split()
one = lambda c: attempt(c[0], [(c[1], c[2], c[3], *(['all'] if c[2] == '4_000' else []))])
pair = lambda c: attempt('both: ' + c[0], c[2]); tested = lambda c: attempt('both: ' + c[0], c[1], True)
with ThreadPoolExecutor(2) as pool:
    results = list(pool.map(one, B)); both = list(pool.map(pair, PAIRS)); numbers = list(pool.map(tested, TESTED))
for name, what, where in results + both + numbers: print(what, '|', name, '|', where)
bad = [r for r in results if r[1] != ('ACCEPTED' if r[0] == 'nothing changed' else 'rejected')]
bad += [r for r, c in zip(both, PAIRS) if r[1] != 'rejected' or not r[2].startswith(f'in {c[1]},')] + [r for r in numbers if r[1] != 'found by the examples']
print(len(B) - 1, 'mistakes,', len(PAIRS), 'in definition and program,', len(TESTED), 'in a stated number;', len(bad), 'not as they should be')
for r in bad: print('  ', *r)
sys.exit(bool(bad))
