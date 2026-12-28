"""Apply one deliberate mistake at a time to the proved files. Vox has to reject each. Run build.sh first."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).parent.resolve(); out = here.parent/'build'/'deforestation'
FILES = 'risk_spec spreading lines threshold classes tables stage risk laws meaning'.split()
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
def run(case):
    name, f, a, b = case
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t)
        for x in out.iterdir():
            if x.suffix in ('.cmi', '.cmx') and x.stem not in FILES[FILES.index(f):]: shutil.copy(x, t)
        s = (here/f'{f}.ml').read_text()
        if a not in s: return name, 'NOT FOUND', ''
        (t/f'{f}.ml').write_text(s.replace(a, b) if a == '4_000' else s.replace(a, b, 1))
        for x in FILES[FILES.index(f):]:
            if x != f: shutil.copy(here/f'{x}.ml', t)
            r = subprocess.run([here.parent/'areas'/'voxc', '-c', f'{x}.ml'], cwd=t, capture_output=True, text=True); said = r.stdout + r.stderr
            if r.returncode: return name, 'rejected' if 'could not be proved' in said else 'OTHER ERROR', f'in {x}' if 'could not be proved' in said else said[:400]
    return name, 'ACCEPTED', ''
want = lambda name: 'ACCEPTED' if name == 'nothing changed' else 'rejected'
with ThreadPoolExecutor(2) as pool: results = list(pool.map(run, B))
for name, what, where in results: print(what, '|', name, '|', where)
bad = [r for r in results if r[1] != want(r[0])]
print(len(results) - 1, 'mistakes,', len(bad), 'not as they should be')
sys.exit(bool(bad))
