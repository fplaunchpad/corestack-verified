"""Apply one deliberate mistake at a time to the proved files. Vox has to reject each. Run build.sh first.
breaks.py [WORDS] runs only those with WORDS in their name."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).parent.resolve(); out = here.parent/'build'/'deforestation'
FILES = 'risk_spec spreading lines threshold classes tables stage risk laws meaning plain says reading'.split()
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
 ('law: a pixel gets less than P', 'laws', '&& item p.densities i <= 625_000_000\n', '&& item p.densities i < 625_000_000\n'),
]
# The same mistake in the definition and in the code. Only a law on the values of the input can tell.
# (name, [(file, old, new)]): every occurrence is changed.
TWICE = [
 ('forest from 26 m', [('risk_spec', '25 <= distance', '26 <= distance'), ('threshold', '25 <= distance', '26 <= distance')]),
 ('distances to 99,999 m', [('risk_spec', 'distance <= 100_000', 'distance <= 99_999'), ('threshold', 'distance <= 100_000', 'distance <= 99_999')]),
 ('divisions to 998', [('risk_spec', 'item m.division i <= 999', 'item m.division i <= 998'), ('threshold', 'g <= 999', 'g <= 998')]),
 ('one pixel fewer', [('risk_spec', 'size m <= 16_777_216', 'size m <= 16_777_215'), ('threshold', 'm.inside <= 16_777_216', 'm.inside <= 16_777_215')]),
 ('99 years', [('risk_spec', '<= 100Z', '<= 99Z'), ('threshold', 'd <= 100)', 'd <= 99)')]),
 ('two equal years', [('risk_spec', 'a < b && b < c', 'a <= b && b < c'), ('threshold', 'a < b && b < c', 'a <= b && b < c')]),
 ('gap 2 is refused', [('risk_spec', 'm.gap <= 2', 'm.gap <= 1'), ('threshold', 'm.gap <= 2', 'm.gap <= 1')]),
 ('ahead to 99', [('risk_spec', 'm.ahead <= 100', 'm.ahead <= 99'), ('threshold', 'm.ahead <= 100', 'm.ahead <= 99')]),
 ('not known is -2', [('risk_spec', 'state = -1', 'state = -2'), ('threshold', 'state = -1', 'state = -2')]),
 ('99.4% of the losses', [('risk_spec', '995 *', '994 *'), ('threshold', '995 *', '994 *')]),
 ('more than 99.5%', [('risk_spec', '>= 995', '> 995'), ('threshold', '>= 995', '> 995')]),
 ('N one metre farther', [('risk_spec', 't.k + 12', 't.k + 13'), ('threshold', 'k + 12', 'k + 13')]),
 ('bins of 26 m', [('risk_spec', '- low) 25', '- low) 26'), ('risk_spec', '25 * t.k', '26 * t.k'), ('threshold', '- low) 25', '- low) 26'), ('threshold', '25 * k', '26 * k')]),
 ('limits to 26 m', [('risk_spec', 'power 25Z', 'power 26Z'), ('classes', 'power 25Z', 'power 26Z'), ('classes', 'raise 25Z', 'raise 26Z')]),
 ('limits as if with 30 classes below N', [('risk_spec', '(29 - i)', '(30 - i)'), ('classes', '(29 - i)', '(30 - i)')]),
 ('the class of a limit is the one before', [('risk_spec', '29 >= Bigint.mul', '29 > Bigint.mul'), ('classes', 'if p >= h', 'if p > h')]),
 ('999 divisions in the sum of a class', [('risk_spec', 's c 1000', 's c 999'), ('tables', 's c 1000', 's c 999'), ('tables', '(j + 1) 1000', '(j + 1) 999'), ('tables', 'g <= 1000', 'g <= 999'), ('tables', 'if g = 1000', 'if g = 999'), ('tables', 'in 1000 - g', 'in 999 - g')]),
 ('the lower class in a tie', [('risk_spec', 'up - c <= c - down', 'up - c < c - down'), ('tables', 'a - c <= c - b', 'a - c < c - b')]),
 ('gap 1 and 2 are swapped', [('risk_spec', 's.choice = 2', 's.choice = 1'), ('tables', 's.choice = 2', 's.choice = 1')]),
 ('class 30 never stands in', [('risk_spec', 'if 30 < c then', 'if 29 < c then'), ('tables', 'if c = 31 then 0', 'if c >= 30 then 0')]),
 ('the table without regions of one pixel', [('risk_spec', 'if 1 <= all_of s r then\n      {', 'if 2 <= all_of s r then\n      {'), ('stage', 'if 1 <= a then', 'if 2 <= a then')]),
 ('the prediction without regions of one pixel', [('risk_spec', 'if 1 <= pixels_of s r then\n      { in_class', 'if 2 <= pixels_of s r then\n      { in_class'), ('stage', 'if 1 <= n then begin\n      let c', 'if 2 <= n then begin\n      let c')]),
 ('all the room is too much', [('risk_spec', 'room (shares s 0) < Bigint', 'room (shares s 0) <= Bigint'), ('stage', 'room p < Bigint', 'room p <= Bigint')]),
 ('P is one more', [(f, '625_000_000', '625_000_001') for f in ('risk_spec', 'spreading', 'stage', 'risk', 'laws', 'meaning')]
   + [('risk', '1_048_576_000_000_000_000Z', '1_048_577_000_000_000_000Z')]),
 ('years from the second to the third', [('risk_spec', 'm.year3) (Bigint.of_int m.year1)', 'm.year3) (Bigint.of_int m.year2)'), ('risk', 'm.year3) (Bigint.of_int m.year1)', 'm.year3) (Bigint.of_int m.year2)')]),
 ('the test spreads the loss of all years', [('risk_spec', '(losses m.inside m.s2 m.s3 (size m))', '(losses m.inside m.s1 m.s3 (size m))'), ('risk', 'm.s2 m.s3', 'm.s1 m.s3'), ('risk', 'seen m later', 'seen m all')]),
 ('0 where the state is not known', [('risk_spec', 'else d = -1)', 'else d = 0)'), ('stage', 'else -1', 'else 0')]),
 ('counted pixels as lost ones in the rate of a class', [('risk_spec', 'hit = class_lost s c 1000', 'hit = class_all s c 1000'), ('tables', 'hit = class_lost_at s k c', 'hit = class_all_at s k c')]),
 ('only lost pixels are counted', [('risk_spec', 'item after i = 0 || item after i = 1', 'item after i = 0 || item after i = 2'), ('tables', 'v = 0 || v = 1) then', 'v = 0 || v = 2) then')]),
 ('the largest distance', [('risk_spec', 'item m.d1 (n - 1) < least', 'item m.d1 (n - 1) > least'), ('threshold', 'd < c then d', 'd > c then d')]),
 ('one column may have any length', [('risk_spec', 'Iarray.length m.d3 = size m', 'Iarray.length m.d2 = size m')]),
 # the stages are built by the definition, and the code uses it: one change is the same mistake twice
 ('the test learns to the third year', [('risk_spec', 'before = m.s1; after = m.s2;', 'before = m.s1; after = m.s3;')]),
 ('the application learns to the second year', [('risk_spec', 'before = m.s1; after = m.s3;', 'before = m.s1; after = m.s2;')]),
 ('the test starts from the third year', [('risk_spec', 'now = m.s2; near_now = m.d2', 'now = m.s3; near_now = m.d3')]),
 ('the application starts from the second year', [('risk_spec', 'now = m.s3; near_now = m.d3', 'now = m.s2; near_now = m.d2')]),
 ('every gap is the nearest', [('risk_spec', 'choice = m.gap', 'choice = 1')]),
]
EDITS = [(name, [(f, a, b, 0 if a == '4_000' else 1)]) for name, f, a, b in B] + [('twice: ' + name, [(f, a, b, 0) for f, a, b in e]) for name, e in TWICE]

def run(case):
    name, edits = case
    first = min(FILES.index(f) for f, *_ in edits)
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t)
        for x in out.iterdir():
            if x.suffix in ('.cmi', '.cmx') and x.stem not in FILES[first:]: shutil.copy(x, t)
        for x in FILES[first:]: shutil.copy(here/f'{x}.ml', t)
        for f, a, b, many in edits:
            s = (t/f'{f}.ml').read_text()
            if a not in s: return name, 'NOT FOUND', f'{f}: {a}'
            (t/f'{f}.ml').write_text(s.replace(a, b, many) if many else s.replace(a, b))
        for x in FILES[first:]:
            r = subprocess.run([here.parent/'areas'/'voxc', '-c', f'{x}.ml'], cwd=t, capture_output=True, text=True); said = r.stdout + r.stderr
            if r.returncode: return name, 'rejected' if 'could not be proved' in said else 'OTHER ERROR', f'in {x}' if 'could not be proved' in said else said[:400]
    return name, 'ACCEPTED', ''
EDITS = [e for e in EDITS if len(sys.argv) < 2 or sys.argv[1] in e[0]]
want = lambda name: 'ACCEPTED' if name == 'nothing changed' else 'rejected'
with ThreadPoolExecutor(2) as pool: results = list(pool.map(run, EDITS))
for name, what, where in results: print(what, '|', name, '|', where)
bad = [r for r in results if r[1] != want(r[0])]
print(sum(r[0] != 'nothing changed' for r in results), 'mistakes,', len(bad), 'not as they should be')
sys.exit(bool(bad))
