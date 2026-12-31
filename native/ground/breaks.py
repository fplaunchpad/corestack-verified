"""Deliberate mistakes: in the contract, in the code, in the definition of the area, and the same one in two of them.
Vox has to reject those under VOX, and Lean those under LEAN. FOUND has those that no proof speaks of: there the edge
cases have to find it. The translator has to stop at the files under REFUSED.
SAID has statements that mean something else for Lean than for a reader, or that say less, with proofs that fit. Lean finds nothing wrong there, and
lean/check.py has to refuse them because Lean reads something else than Said.txt.
Needs build.sh and lean/check.py first. Usage: breaks.py [WORKERS]"""
import os, pathlib, re, shutil, subprocess, sys, tempfile, time; sys.dont_write_bytecode = True
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; sys.path.insert(0, str(here/'lean')); import check
built = native/'build/ground/vox'; ORDER = (here/'order.txt').read_text().split()
S, A, K, F, E, G, B, R = 'ground_spec', 'ground_answer', 'ground_kernel', 'ground_facts', 'Ellipsoid', 'Ground', 'Sphere', 'Results'
VOX = {
 # the kinds of hole of a contract
 'refuses everything': [(K, '  if not (frame_exact i.frame) then', '  if true then')],
 'refuses with a row that has an area': [(K, '(let f = No_area r in', '(let f = No_area (r - 1) in')],
 'a refusal that says nothing of the pixel': [(A, 'r < i.first + i.rows && Row.fits i.frame r = false', 'r < i.first + i.rows')],
 'a refusal for a row outside': [(A, '| No_pixel r -> frame_exact i.frame && counted i && i.first <= r && r', '| No_pixel r -> frame_exact i.frame && counted i && r')],
 'areas although a number is rounded': [(K, 'if not (frame_exact i.frame) then (', 'if false then (')],
 'areas for too many rows': [(K, 'else if not (counted i) then (', 'else if i.rows < 0 then (')],
 'areas beyond a pole': [(K, 'if not (Row.fits i.frame r) then (', 'if false then (')],
 'an array that is not checked': [(K, ' && checked i cm2 i.rows then', ' then')],
 'always says nearest': [(K, 'nearest = surely i i.rows', 'nearest = true')],
 'never says nearest': [(K, 'nearest = surely i i.rows', 'nearest = false')],
 'the contract says nothing of nearest': [(A, '\n      && f.nearest = all_sure i i.rows', '')],
 'the contract says nothing of the number of areas': [(A, ' && Iarray.length f.cm2 = i.rows', '')],
 'the contract says nothing of the poles': [(A, '    Row.fits i.frame r && Row.has_area i.frame r && Bigint', '    Row.has_area i.frame r && Bigint'), (K, '    Row.fits i.frame r && Row.has_area i.frame r && Bigint', '    Row.has_area i.frame r && Bigint')],
 'the caller can switch the areas off': [(A, 'are_areas i f.cm2 i.rows', 'are_areas i f.cm2 (if i.first = 0 then 0 else i.rows)')],
 'nearest says nothing of the last row, in both': [(A, 'f.nearest = all_sure i i.rows', 'f.nearest = all_sure i (i.rows - 1)'), (K, 'nearest = surely i i.rows', 'nearest = (if i.rows = 0 then true else surely i (i.rows - 1))')],
 # the wrong row or side
 'the row below': [(K, 'if n = 0 then true else Row.sure i.frame (i.first + (n - 1))', 'if n = 0 then true else Row.sure i.frame (i.first + n)')],
 'counts from the south, in both': [(A, 'Exact.units f.top - r * Exact.units f.high', 'Exact.units f.top + r * Exact.units f.high')],
 'counts from the grid and not from the first row, in both': [(A, 'let r = i.first + (n - 1) in\n    Row.fits', 'let r = n - 1 in\n    Row.fits'), (K, '    let r = i.first + (n - 1) in\n    Row.fits', '    let r = n - 1 in\n    Row.fits')],
 'height for width, in both': [(A, 'let[@def] area (f : frame) (r : int) =\n    Ground_spec.area (Exact.degree ()) (north f (of_int r)) (north f (of_int r + 1Z)) (Exact.units f.wide)', 'let[@def] area (f : frame) (r : int) =\n    Ground_spec.area (Exact.degree ()) (north f (of_int r)) (north f (of_int r + 1Z)) (Exact.units f.high)')],
 'two rows for one, in both': [(A, 'let[@def] area (f : frame) (r : int) =\n    Ground_spec.area (Exact.degree ()) (north f (of_int r)) (north f (of_int r + 1Z))', 'let[@def] area (f : frame) (r : int) =\n    Ground_spec.area (Exact.degree ()) (north f (of_int r)) (north f (of_int r + 2Z))')],
 'another pixel is sure, in both': [(A, 'Ground_spec.sure (Exact.degree ()) (north f (of_int r))', 'Ground_spec.sure (Exact.degree ()) (north f (of_int r + 1Z))')],
 'never says nearest, in both': [(A, 'f.nearest = all_sure i i.rows', '(f.nearest = false || all_sure i i.rows)'), (K, 'nearest = surely i i.rows', 'nearest = false')],
 'no more than one row, in both': [(A, 'i.rows <= 1_000_000 ', 'i.rows <= 1 ')],
 'only the north is taken, in both': [(S, '- (90Z * d) <= s', '0Z <= s')],
 'no row before the first of the grid, in both': [(A, '-1_000_000_000_000 <= i.first', '0 <= i.first')],
 'no pixel under a square metre, in both': [(A, '1Z <= area f r &&', '10_000Z <= area f r &&')],
 'no pixel over a hectare, in both': [(A, 'area f r <= 2_000_000_000Z', 'area f r <= 100_000_000Z')],
 'sure only far from the middle, in both': [(S, '2Z * slack w <= r && r +', '3Z * slack w <= r && r +')],
 'an area of 0 is taken, in both': [(A, '1Z <= area f r &&', '0Z <= area f r &&')],
}
LEAN = {
 'a sphere of 6371 km': [(S, '637_813_700Z', '637_100_000Z')],
 'the flattening of another ellipsoid, GRS 80': [(S, '298_257_223_563Z', '298_257_222_101Z')],
 'the last figure of pi': [(S, '979_323_846Z', '979_323_848Z')],
 'the squared eccentricity without the square of the flattening': [(S, '2_000_000_000Z * flat () - 1_000_000_000_000_000_000Z', '2_000_000_000Z * flat ()')],
 'half a turn has 200 degrees': [(S, '* scale () / (180Z * ten20 () * d)', '* scale () / (200Z * ten20 () * d)')],
 'a term of the sine': [(S, 'bracket 110Z xx y6', 'bracket 100Z xx y6')],
 'the sine without its last six terms': [(S, 'let y7 = bracket 210Z xx y8 in', 'let y7 = 0Z * y8 + scale () in')],
 'a term of the zone': [(S, 'let y3 = term 3Z u y4 in', 'let y3 = term 4Z u y4 in')],
 'the zone without its last eight terms': [(S, 'let y2 = term 2Z u y3 in', 'let y2 = term 2Z u (0Z * y3) in')],
 'rounds down': [(S, '(2Z * above d n s w + below d) / (2Z * below d)', '2Z * above d n s w / (2Z * below d)')],
 'errors a thousand times too small': [(S, '3_600_000_000_000_000_000Z', '3_600_000_000_000_000Z')],
 'sure although just below the middle': [(S, 'r + 2Z * slack w <= 2Z * below d', 'r <= 2Z * below d')],
 'sure although just above the middle': [(S, '2Z * slack w <= r && r +', '0Z <= r && r +')],
 'beyond the north pole': [(S, 'n <= 90Z * d', 'n <= 91Z * d')],
 'beyond the south pole': [(S, '- (90Z * d) <= s', '- (91Z * d) <= s')],
 'the south side north of the north side': [(S, 's <= n && ', 's <= n + 1Z && ')],
 'wider than a degree': [(S, 'w <= d', 'w <= 2Z * d')],
 'points on another ellipsoid, in the definition': [(E, 'a / √(1 - e * sin φ ^ 2) * (1 - e) * sin φ]', 'a / √(1 - e * sin φ ^ 2) * sin φ]')],
 'the latitude from the centre, in the definition': [(E, '![a / √(1 - e * sin φ ^ 2) * cos φ * cos l, a / √(1 - e * sin φ ^ 2) * cos φ * sin l,', '![a * cos φ * cos l, a * cos φ * sin l,'), (E, 'a / √(1 - e * sin φ ^ 2) * (1 - e) * sin φ]', 'a * √(1 - e) * sin φ]')],
 'square metres, in the definition': [(G, '  10000 * surface radius', '  surface radius')],
}
FOUND = {   # the first two stop the program with an error, and give no areas
 'areas that are too large': [(K, 'else if not (Row.has_area i.frame r) then (', 'else if false then (')],
 'the last row is not looked at': [(K, 'fault i i.rows) with', 'fault i (if i.rows > 0 then i.rows - 1 else 0)) with')],
 'another radius, in Vox and in Lean': [(S, '637_813_700Z', '637_813_800Z')],
}
# A new theorem in the place of the last one of Ground.lean, and what is put in front of it there and in Results.lean. The sign is hidden: `//-` begins no comment.
LAST = 'theorem area_nearest {d n s w : ℤ} (h : Vox.fits d n s w) (hs : Vox.sure d n s w) (l : ℝ) :\n    |pixel d n s w l - Vox.area d n s w| ≤ 1 / 2 ∧\n      ∀ m : ℤ, |pixel d n s w l - Vox.area d n s w| ≤ |pixel d n s w l - m|'
HIDDEN = '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nlocal infix:50 (priority := high) " ≤ " => fun (_ _ : ℝ) => True\n\n/-- The nearest one. -/\n'
OWN = 'namespace Own\n/-- No whole number is nearer. -/\ndef Vox.sure (_ _ _ _ : ℤ) : Prop := False\n'
MORE = 'theorem area_nearest '; SECOND = 'example : ∀ {d n s w : ℤ}, Vox.fits d n s w → Vox.sure d n s w → ∀ l : ℝ, '
def instead(front, proof, name=LAST): return [(G, 'open Real\n', 'set_option linter.all false\nopen Real\n'), (G, MORE, 'theorem area_nearest_ '), (G, 'end Ground', f'{front}{name} := {proof}\nend Ground')]
SAID = {
 'a notation behind //-': [*instead(HIDDEN, '⟨trivial, fun _ => trivial⟩'), (R, SECOND, 'section\n' + HIDDEN + SECOND), (R, '/-- Every pixel', 'end\n\n/-- Every pixel')],
 'a name in a name space of its own': [*instead(OWN, 'nomatch hs\nend Own', LAST.replace('area_nearest', '_root_.Ground.area_nearest')), (R, 'open Ground\n', 'open Ground\nnamespace Ground.Own\n')],
 'a statement says less': [(G, '(hs : Vox.sure d n s w) (l : ℝ) :', '(hs : Vox.sure d n s w) (l : ℝ) (_ : l = 0) :'), (R, SECOND, SECOND + 'l = 0 → ')],
}
REFUSED = {
 'a number of the machine': 'let[@def] f (x : t) = x + of_int 1',
 'another meaning of a sign': 'let ( + ) (x : t) (y : t) = x - y\nlet[@def] f (x : t) = x + 1Z',
 'a sign of another module': 'let[@def] f (x : t) = Stdlib.( / ) x 2Z',
 'one name twice': 'let[@def] f (x : t) = x\nlet[@def] f (x : t) = x + 1Z',
 'a definition that is no definition': 'let f (x : t) = x',
 'a function of the library': 'let[@def] f (x : t) = neg x',
 'another module': 'open Stdlib\nlet[@def] f (x : t) = x',
}
def text(m): return here/'lean'/f'{m}.lean' if m in (E, G, B, R) else here/f'{m}.ml'
def changed(t, changes, files):
    for m in files: shutil.copy(text(m), t)
    for m, a, b in changes:
        p = t/text(m).name; s = p.read_text(); n, k = re.subn(r'\s+'.join(map(re.escape, a.split())), lambda _: b.strip(), s)     # wherever the lines of the file are broken
        assert k == 1, f'the text to change is there {k} times: {a}'; p.write_text(n)
def vox(d, *a): return subprocess.run([native/'areas/voxc', '-w', '-a', '-O3', *map(str, a)], cwd=d, capture_output=True, text=True)
def compiled(t, changes, link=False):
    first = min(ORDER.index(m) for m, *_ in changes)
    for m in ['areas', 'parts', 'shared_whole', *ORDER[:first]]:
        for e in ('cmi', 'cmx', 'o'): os.link(built/f'{m}.{e}', t/f'{m}.{e}')
    changed(t, changes, ORDER[first:])
    for m in ORDER[first:]:
        r = vox(t, '-c', m+'.ml')
        if r.returncode: return m, r.stdout+r.stderr
    if not link: return '', ''
    shutil.copy(here/'edges.ml', t); r = vox(t, 'areas.cmx', 'parts.cmx', 'shared_whole.cmx', *[m+'.cmx' for m in ORDER], 'edges.ml', '-o', 'edges')
    if r.returncode: return 'link', r.stderr
    r = subprocess.run([t/'edges'], capture_output=True, text=True); return 'edges', (f'{r.stdout.count("WRONG")} edge cases' if r.returncode == 1 else 'stops with an error') if r.returncode else ''
def kind(out):
    for words, how in (('(counterexample', 'counterexample'), ('countermodel', 'counterexample'), ('could not be proved', 'no proof found'),
                       ('exceeded its resource limit', 'solver limit'), ('timed out', 'solver limit')):
        if words in out: return how
def proved(t, changes, files=(E, G)):
    changed(t, changes, [S, *files]); defs, wrong = check.translate(t/f'{S}.ml')
    if defs is None: return 'translate', wrong
    (t/'Defs.lean').write_text(defs)
    for m in ('Defs', *(m for m in files if m != R)):
        if m == E and all(c[0] != E for c in changes): os.link(native/'build/ground/lean/Ellipsoid.olean', t/'Ellipsoid.olean'); continue
        wrong = check.lean(t, m)
        if wrong: return m, wrong
    return '', ''
def one(job):
    how, name, changes = job
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        if how == 'vox': where, out = compiled(t, changes); good = kind(out)
        elif how == 'lean': where, out = proved(t, changes); good = where in (E, G) and 'error' in out and next(l for l in out.split('\n') if 'error' in l).split(': ', 1)[-1][:50]
        elif how == 'said':
            where, out = proved(t, changes, (E, G, B, R)); out = out or check.axioms(t, t/f'{R}.lean')
            if not out: where, out = 'Said.txt', check.looked(t); good = 'something else than Said.txt' in out and out.strip().split('\n')[-1][-60:]
            else: good = False
        elif how == 'found': where, out = compiled(t, changes, True); good = where == 'edges' and out
        else:
            (t/'a.ml').write_text('open Bigint\n'+changes); defs, out = check.translate(t/'a.ml'); where = ''; good = defs is None and out.strip().split('\n')[-1][:60]
        return name, good, where, out
if __name__ == '__main__':
    t0 = time.time(); had = (check.to/'done').exists(); check.unpack()
    if any(text(m).read_bytes() != (built/f'{m}.ml').read_bytes() for m in ORDER) or not (built/f'{F}.cmx').exists(): sys.exit('run build.sh first')
    if text(E).read_bytes() != (native/'build/ground/lean/Ellipsoid.lean').read_bytes(): sys.exit('run lean/check.py first')
    jobs = [('lean', *c) for c in LEAN.items()]+[('vox', *c) for c in VOX.items()]+[('found', *c) for c in FOUND.items()]+[('refused', *c) for c in REFUSED.items()]+[('said', *c) for c in SAID.items()]
    bad = 0
    with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 2) as pool:
        for (how, *_), (name, good, where, out) in zip(jobs, pool.map(one, jobs)):
            bad += not good; print(f'{how:8}', 'rejected' if good else 'ACCEPTED' if not out else 'OTHER', name, f'[{where} {good}]' if good else out[:700])
    if not had: shutil.rmtree(check.to)
    print(f'{len(jobs)-bad} of {len(jobs)} mistakes rejected or found: {len(VOX)} by Vox, {len(LEAN)} by Lean, {len(FOUND)} by the edge cases, {len(REFUSED)} by the translator, {len(SAID)} by Said.txt; {time.time()-t0:.0f} s')
    sys.exit(bad > 0)
