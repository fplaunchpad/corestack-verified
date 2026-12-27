"""Deliberate mistakes. Vox has to reject each in CHANGES, with a proof that fails. Those in LEFT are accepted,
because it is not proved that there is an answer: edges.ml has to notice them. Those in RUNNER are for the part that is not proved, and compare.py with
made-up grids has to notice them. Needs build.sh first.
usage: breaks.py [PART OF A NAME] [FOLDER OF THE BUILD]"""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; root = next(p for p in here.parents if (p/'native/areas').is_dir())
built = pathlib.Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else root/'native/build/regrid'
FILES = ['grid_spec', 'grid_laws', 'place', 'regrid', 'most', 'triple', 'terrain_from']
G, L, P, R, M, T, F = FILES
OPEN = 'Place.is_good m.target.rows && Place.is_good m.target.cols && Iarray.length m.outline = m.target.rows.size'
CHANGES = {
 # the code alone
 'code: the next source pixel': (P, '      j\n  end', '      j + 1\n  end'),
 'code: the corner in place of the centre': (P, '  let p = Twice.centre t i in\n  ghost_ (good_def s; outside_def', '  let p = Twice.start t i in\n  ghost_ (good_def s; outside_def'),
 'code: a line goes to the other pixel': (P, 'match e with First -> p | Last -> p - 1Z\n', 'match e with First -> p - 1Z | Last -> p\n'),
 'code: the edges are not looked at': (P, '  if not (is_reached e s 0 p) || is_reached e s s.size p then -1\n', '  if not (is_reached e s 0 p) then -1\n'),
 'code: a cut one too late': (P, '    q + 1Z\n', '    q + 2Z\n'),
 'code: a cut beyond the end': (P, 'if k <= s.size then k else s.size', 'k'),
 'code: every list passes': (P, 'is_under e s t (n - 1) (get p (n - 1)) && check_under', 'check_under'),
 'code: every list of cuts passes': (P, 'is_cut e s t (n - 1) (get c (n - 1)) && check_cut', 'check_cut'),
 'code: a list of any length': (P, 'Iarray.length p = t.size && check_under', 'check_under'),
 'code: a grid with a step of 0': (P, '  0Z < a.step && 0 <= a.size\n', '  0Z <= a.step && 0 <= a.size\n'),
 'code: rows and columns exchanged': (R, 'value from y x)', 'value from x y)'),
 'code: the outline is not looked at': (R, 'Kernel.code (value outline r i <> 15)', 'Kernel.code true'),
 'code: the map is not checked': (R, '&& check_fits map m.target && check_rows m.from m.outline row_of col_of map m.target.cols.size m.target.rows.size', '&& check_fits map m.target'),
 'code: the list of rows for the columns': (R, 'Place.check_placed e m.source.cols m.target.cols col_of\n      && check_fits map', 'Place.check_placed e m.source.cols m.target.cols row_of\n      && check_fits map'),
 'code: the size of the source is not checked': (R, '  if check_fits m.from m.source && check_fits m.outline m.target then\n    if', '  if check_fits m.outline m.target then\n    if'),
 'code: everything is refused': (R, '  if check_fits m.from m.source && check_fits m.outline m.target then\n    if', '  if false then\n    if'),
 'code: other values from the next column': (R, 'then Values.get v x else missing\n    end else', 'then Values.get v (x + 1) else missing\n    end else'),
 'code: the last row has no vote': (M, 'if a < b then tally_rows z g a (b - 1) c d (tally z g (b - 1) c d t) else t', 'if a + 1 < b then tally_rows z g a (b - 1) c d (tally z g (b - 1) c d t) else t'),
 'code: the votes of the next code': (M, 'then tally_rows z (Values.get order k)', 'then tally_rows z (Values.get order (k + 1))'),
 'code: any list of codes': (M, '&& Values.get order (n - 1) <= 14 && check_codes', '&& check_codes'),
 'code: the map of most is not checked': (M, '&& check_fits map m.target && check_rows m order row_cuts col_cuts map m.target.cols.size m.target.rows.size', '&& check_fits map m.target'),
 'code: the landforms are used on their own grid twice': (F, 'target = l.cover; outline = l.a } in ghost_ (for_cover_def l)', 'target = window; outline = l.own_outline } in ghost_ (for_cover_def l)'),
 # the definition alone
 'definition: the corner': (G, '2Z * a.origin + (2Z * of_int i + 1Z) * a.step', '2Z * a.origin + (2Z * of_int i) * a.step'),
 'definition: a pixel without its end': (G, 'reached e a j p && not (reached e a (j + 1) p)', 'reached e a j p'),
 'definition: a grid may have a step of 0': (G, 'good (a : axis) = 0Z < a.step', 'good (a : axis) = 0Z <= a.step'),
 'definition: beyond the end is not outside': (G, 'not (reached e a 0 p) || reached e a a.size p', 'not (reached e a 0 p)'),
 # both together
 'both: the corner in place of the centre': [(G, '(2Z * of_int i + 1Z) * a.step', '(2Z * of_int i) * a.step'), (P, 'p - 2Z * a.origin - a.step) / (2Z * a.step)', 'p - 2Z * a.origin) / (2Z * a.step)'), (P, '2Z * n * a.step - a.step <= p', '2Z * n * a.step - 2Z * a.step <= p'), (P, '2Z * n * a.step + a.step}', '2Z * n * a.step}')],
 'both: pixels half a step off': [(G, 'start (a : axis) (j : int) = 2Z * a.origin + 2Z', 'start (a : axis) (j : int) = 2Z * a.origin - a.step + 2Z'), (P, '(p - 2Z * a.origin) / (2Z * a.step)', '(p - 2Z * a.origin + a.step) / (2Z * a.step)'), (P, '{q : place | 2Z * a.origin + 2Z * q * a.step <= p && p < 2Z * a.origin + 2Z * q * a.step + 2Z * a.step}', '{q : place | 2Z * a.origin - a.step + 2Z * q * a.step <= p && p < 2Z * a.origin + 2Z * q * a.step + a.step}')],
 'both: first and last exchanged': [(G, 'First -> Twice.start a j <= p | Last -> Twice.start a j < p', 'First -> Twice.start a j < p | Last -> Twice.start a j <= p'), (P, 'First -> Twice.start a j <= p | Last -> Twice.start a j < p', 'First -> Twice.start a j < p | Last -> Twice.start a j <= p'), (P, 'First -> p | Last -> p - 1Z', 'ONE', 2), (P, 'First -> p - 1Z | Last -> p', 'First -> p | Last -> p - 1Z', 2), (P, 'ONE', 'First -> p - 1Z | Last -> p', 2)],
 'both: the first pixel of the source is left out': [(G, 'else 0 <= j && j < s.size && inside', 'else 0 < j && j < s.size && inside'), (P, 'else 0 <= j && j < s.size && is_reached', 'else 0 < j && j < s.size && is_reached')],
 'both: rows of another length fit': [(R, '&& even z g.cols.size g.rows.size\n\n(* {1 The rule}', '\n\n(* {1 The rule}'), (R, '&& check_even z g.cols.size g.rows.size', '')],
 'both: the outline is forgotten': [(R, 'meaning (shown <> 15) found', 'meaning true found'), (R, 'Kernel.code (value outline r i <> 15)', 'Kernel.code true')],
 'both: a refused map keeps its lists': [(R, '    && Iarray.length o.map = 0 && Iarray.length o.row_of = 0', '    && Iarray.length o.row_of = 0'), (R, 'status = 2; row_of = no_places; col_of = no_places; map = nothing', 'status = 2; row_of; col_of = no_places; map')],
 'both: the first column has no vote': [(M, 'if 0 <= c && c < d then row_votes z g r c (d - 1) + (if at z r (d - 1) = g', 'if 0 <= c && c < d then row_votes z g r c (d - 1) + (if c < d - 1 && at z r (d - 1) = g'), (M, '(if value z r (d - 1) = g then t + 1', '(if c < d - 1 && value z r (d - 1) = g then t + 1')],
 'both: the row above is taken': [(R, 'carried (at outline r i) (at from (Values.item row_of r)', 'carried (at outline r i) (at from (Values.item row_of (r - 1))'), (R, '(at from y x));\n  Kernel', '(at from (Values.item row_of (r - 1)) x));\n  Kernel'), (R, '(value from y x)', '(value from (Values.get row_of (r - 1)) x)')],
 # laws that claim too much
 'law: a drift of a whole target pixel does no harm': (L, 'small (t : axis) (d : place) = d < t.step && - t.step < d', 'small (t : axis) (d : place) = d < 2Z * t.step && - 2Z * t.step < d'),
 'law: the shift may be a pixel': (L, '{d : place | Bigint.neg a.step < d && d < a.step})\n    (j', '{d : place | Bigint.neg a.step < d && d <= Bigint.mul 2Z a.step})\n    (j'),
 'law: a source pixel has the area of three': (T, 'let nine : int = 3 * (', 'let nine : int = ('),
 'law: at most a quarter away': (L, '<= s.step && Bigint.sub (Twice.centre s j) p <= s.step', '< s.step && Bigint.sub (Twice.centre s j) p < s.step'),
 # by two reviewers
 'both: a row has one vote at most': [(M, 'row_votes z g r c (d - 1) + (if at z r (d - 1) = g then 1 else 0) else 0', '(let v : int = row_votes z g r c (d - 1) in if at z r (d - 1) = g && v = 0 then 1 else v) else 0'), (M, 'if c < d then tally z g r c (d - 1) (if value z r (d - 1) = g then t + 1 else t) else t', 'if c < d then begin let v = tally z g r c (d - 1) t in if value z r (d - 1) = g && v = t then t + 1 else v end else t')],
 'both: only the row with the most votes counts': [(M, 'votes z g a (b - 1) c d + row_votes z g (b - 1) c d else 0', '(let v : int = votes z g a (b - 1) c d in let u : int = row_votes z g (b - 1) c d in if v < u then u else v) else 0'), (M, 'if a < b then tally_rows z g a (b - 1) c d (tally z g (b - 1) c d t) else t', 'if a < b then begin let v = tally_rows z g a (b - 1) c d 0 in let u = tally z g (b - 1) c d 0 in t + (if v < u then u else v) end else t')],
 'both: a single source pixel gives no data': [(M, '  if w < 0 then 14 else Values.item order w', '  if w < 0 || (b - a = 1 && d - c = 1) then 14 else Values.item order w'), (M, '  if w < 0 then 14 else Values.get order w', '  if w < 0 || (b - a = 1 && d - c = 1) then 14 else Values.get order w')],
 'both: many rows need more votes than columns': [(M, 'if w < 0 then 14 else Values.item order w', 'if w < 0 then 14 else if 3 < b - a && votes z (Values.item order w) a b c d <= d - c then 14 else Values.item order w'), (M, 'if w < 0 then 14 else Values.get order w', 'if w < 0 then 14 else begin ghost_ (votes_for_def z order a b c d w); if 3 < b - a && f w <= d - c then 14 else Values.get order w end')],
 'both: a source of more than 100 rows is refused': [(R, 'accepted (m : input) = fits m.from', 'accepted (m : input) = m.source.rows.size <= 100 && fits m.from'), (R, 'if check_fits m.from', 'if m.source.rows.size <= 100 && check_fits m.from', 2), (M, 'if check_fits m.from', 'if m.source.rows.size <= 100 && check_fits m.from', 2)],
 'both: a source of one row is refused': [(R, 'accepted (m : input) = fits m.from', 'accepted (m : input) = 1 < m.source.rows.size && fits m.from'), (R, 'if check_fits m.from', 'if 1 < m.source.rows.size && check_fits m.from', 2), (M, 'if check_fits m.from', 'if 1 < m.source.rows.size && check_fits m.from', 2)],
 'both: a grid needs two pixels': [(G, '= 0Z < a.step && 0 <= a.size', '= 0Z < a.step && 2 <= a.size'), (P, '  0Z < a.step && 0 <= a.size', '  0Z < a.step && 2 <= a.size')],
 'both: a step of one unit is refused': [(G, '= 0Z < a.step && 0 <= a.size', '= 1Z < a.step && 0 <= a.size'), (P, '  0Z < a.step && 0 <= a.size', '  1Z < a.step && 0 <= a.size')],
 'both: the list may not have 14': [(M, 'Values.item order (n - 1) <= 14 &&', 'Values.item order (n - 1) <= 13 &&'), (M, 'Values.get order (n - 1) <= 14 &&', 'Values.get order (n - 1) <= 13 &&')],
 'both: the rows of the outline may have any length': [(R, '= fits m.from m.source && fits m.outline m.target', '= fits m.from m.source && good m.target.rows && good m.target.cols && Iarray.length m.outline = m.target.rows.size'), (R, 'check_fits m.outline m.target', OPEN, 2), (M, 'check_fits m.outline m.target', OPEN, 2)],
 'both: status 2 comes with the map': [(R, '&& Iarray.length o.map = 0 && Iarray.length o.row_of = 0 && Iarray.length o.col_of = 0\n\n(* {1 What is accepted}', '&& (o.status = 2 || Iarray.length o.map = 0)\n\n(* {1 What is accepted}'), (R, '{ status = 2; row_of = no_places; col_of = no_places; map = nothing }', '{ status = 2; row_of; col_of; map }')],
 'both: 0 in a sheet is missing': [(R, 'then Values.item v i else missing', 'then (if Values.item v i = 0 then missing else Values.item v i) else missing'), (R, 'then Values.get v x else missing', 'then (let g = Values.get v x in if g = 0 then missing else g) else missing')],
 'both: the next column of a sheet': [(R, 'then Values.item v i else missing', 'then Values.item v (i + 1) else missing'), (R, 'then Values.get v x else missing', 'then Values.get v (x + 1) else missing')],
 'both: above a sheet its first row counts': [(R, 'let[@def] cell (missing : int) (z : sheet) (r : int) (i : int) =\n', 'let[@def] cell (missing : int) (z : sheet) (r0 : int) (i : int) =\n  let r : int = if r0 < 0 then 0 else r0 in\n'), (R, 'if 0 <= y && y < Iarray.length z then begin\n      let v = Iarray.Refined.get z y in', 'let y1 = if y < 0 then 0 else y in\n    if y1 < Iarray.length z then begin\n      let v = Iarray.Refined.get z y1 in')],
 'both: a window one pixel short': (L, 'step = a.step; size }', 'step = a.step; size = Stdlib.( - ) size 1 }'),
 'both: no grids are three by three': (T, 'near m.source.cols m.target.cols 3 0\n', 'near m.source.cols m.target.cols 3 0 && m.source.rows.size < 0\n'),
 'both: the first and the last year exchanged': [(F, 'relief = relief.map; a = l.a; b = l.b; c = l.c; ground', 'relief = relief.map; a = l.c; b = l.b; c = l.a; ground'), (F, 'a = l.a; b = l.b; c = l.c;\n', 'a = l.c; b = l.b; c = l.a;\n')],
 'both: the terrain is counted on the 10 m grid': (F, 'forms = own.map; forms_ground = l.own_ground;', 'forms = relief.map; forms_ground = l.ground;', 2),
 'both: the own window is moved with last': [(F, '    Regrid.right e (for_own l) o.moved_own', '    Regrid.right Last (for_own l) o.moved_own'), (F, 'let own = regrid e', 'let own = regrid Last')],
 'code: a refused site has label 3': (F, 'terrain = none; plains = seven; slopes = seven } in', 'terrain = { none with label = 3 }; plains = seven; slopes = seven } in'),
 'code: nothing is given for size 0': (F, 'if own.status = 0 && relief.status = 0 then begin', 'if own.status = 0 && relief.status = 0 && 0 < size then begin'),
 # the two windows
 'code: windows of any two places': (F, 'if is_joined l window then begin', 'if true then begin'),
 'both: windows of any two places': [(F, 'p - q <= 2Z * step && q - p <= 2Z * step', '0Z <= step || p <= q'), (F, 'let twice = Bigint.mul 2Z step in Bigint.sub p q <= twice && Bigint.sub q p <= twice', '0Z <= step || p <= q')],
 'both: only the beginning of the windows is compared': [(F, 'Ends.near s.step (Twice.start o 0) (Twice.start t 0) && Ends.near s.step (Twice.start o o.size) (Twice.start t t.size)\n\n', 'Ends.near s.step (Twice.start o 0) (Twice.start t 0)\n\n'), (F, '(Twice.start t 0) && is_near s.step (Twice.start o o.size) (Twice.start t t.size)', '(Twice.start t 0)')],
 'both: no two windows are of one place': [(F, 'p - q <= 2Z * step && q - p <= 2Z * step\n', 'p - q <= 2Z * step && q - p <= 2Z * step && step < 0Z\n'), (F, 'Bigint.sub q p <= twice\n', 'Bigint.sub q p <= twice && step < 0Z\n')],
 'both: the own window may leave the source': [(F, '0 <= first && 0 <= s.size && first <= s.size - size', '0 <= first && 0 <= s.size'), (F, 'l.top <= l.source.rows.size - g.rows.size\n', 'true\n'), (F, 'l.left <= l.source.cols.size - g.cols.size\n', 'true\n')],
 # each value that is filled in
 'code: the map is filled in with the wrong rows': (R, 'wanted_of m.from m.outline y col_of', 'wanted_of m.from m.outline r col_of'),
 'code: a list is filled in with the next pixels': (R, '= Place.under_of e s t i in', '= Place.under_of e s t (i + 1) in'),
 'code: the cuts are always those of first': (M, '= Place.cut_of e s t j in', '= Place.cut_of First s t j in'),
}
# The answer is then status 2, or the program stops. edges.ml notices each.
LEFT = {
 'the filling goes wrong at pixel 7': (R, 'iarray) n f\n', 'iarray) n (fun i -> if i = 7 then f 6 else f i)\n'),
 'the source rows are looked up with the columns': (R, 'let row_of = sources e m.source.rows m.target.rows in', 'let row_of = sources e m.source.cols m.target.cols in'),
 'the source columns are always cut with first': (M, 'let col_cuts = cuts e m.source.cols', 'let col_cuts = cuts First m.source.cols'),
 'no map with more than 5 columns': (R, 'let map = Input.rows m.target.rows.size (fun r ->', 'let map = Input.rows (if 5 < m.target.cols.size then 0 else m.target.rows.size) (fun r ->'),
 'regrid stops when the target has more rows': (R, 'right e m o && (o.status = 1) = not (accepted m)} =\n  if check_fits', 'right e m o && (o.status = 1) = not (accepted m)} =\n  if m.target.rows.size > m.source.rows.size then failwith "finer" else if check_fits'),
 'sure_sources always stops': (R, 'if Place.check_placed e s t l then l else', 'if Place.check_placed e s t l && t.size < 0 then l else'),
}
RUNNER = {
 'south is up': ('origin = Bigint.neg v.(1)', 'origin = v.(1)'),
 'width and height of a pixel exchanged': ('step = v.(3); size = l.h', 'step = v.(2); size = l.h'),
 'rows and columns exchanged': ('size = l.h }; cols', 'size = l.w }; cols'),
 'a float loses its last bits': ('Float.ldexp m 53) and e = e - 53', 'Float.ldexp m 30) and e = e - 30'),
 'the unit is that of the source': ('Bigint.one [a; b] in', 'Bigint.one [a] in'),
 'first and last exchanged': ('"first" -> First | "last" -> Last', '"first" -> Last | "last" -> First'),
 'no data is written as outside': ("14 -> '\\255' | 15 -> '\\254'", "14 -> '\\254' | 15 -> '\\255'"),
 'a refused map is written': ('if status <> 0 then failwith (sprintf', 'if status > 2 then failwith (sprintf'),
 'any code': ('if not (1 <= v && v <= 13 || v >= 254)', 'if v < 0'),
 'the outline of the last year': ('map_of bytes w 0', 'map_of bytes w (List.length years - 1)'),
 'the row of a window is its column': ('Grid_laws.Window.window g.cols w.col', 'Grid_laws.Window.window g.cols w.row'),
 'a sheet loses its upper bits': ('Int32.to_int (String.get_int32_le s (4 * (r * l.w + i)))', 'String.get_int16_le s (4 * (r * l.w + i))'),
 'the column in place of the value': ('map rows cols r i).value', 'map rows cols r i).x'),
 'a long source gives empty lists': ('failwith "a source of more than 10^12 pixels in a direction"', 'print_endline "\\n"'),
 'an outline is not read': ('if name = "-" then Input', 'if name <> "" then Input'),
}
def one(item, tried=False):
    name, change = item; parts = [] if change is None else change if isinstance(change, list) else [change]
    first = min((FILES.index(p[0]) for p in parts), default=0)      # the files before it are as they were built
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in FILES[first:]: shutil.copy(f, t)
        for f in FILES: shutil.copy(here/f'{f}.ml', t)
        for part, a, b, *times in parts:
            p = t/f'{part}.ml'; s = p.read_text()
            if s.count(a) != (times or [1])[0]: return name, 1, f'the text to change is there {s.count(a)} times: {a}'
            p.write_text(s.replace(a, b))
        for f in FILES[first:]:
            r = subprocess.run([str(root/'native/areas/voxc'), '-c', f + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, f + ': ' + r.stdout + r.stderr
        return name, 0, edges(t) if tried else ''
def edges(t):
    """What edges.ml says of the changed program."""
    shutil.copy(here/'edges.ml', t); names = [n + '.cmx' for n in (built/'names').read_text().split() if '/' not in n]
    r = subprocess.run([str(root/'native/areas/voxc'), '-O3', *names, 'edges.ml', '-o', 'edges'], cwd=t, capture_output=True, text=True)
    if r.returncode: return 'does not link: ' + r.stderr
    r = subprocess.run(['./edges'], cwd=t, capture_output=True, text=True); lines = (r.stdout + r.stderr).split('\n')
    return 'WRONG ' + ' | '.join(l for l in lines if l)[-300:] if r.returncode else ''
def runner(item):
    """Builds the runner with one mistake. Whether compare.py stops with a difference, and what it says."""
    name, (a, b) = item; text = (here/'run.ml').read_text()
    if text.count(a) != 1: return name, None, f'the text to change is there {text.count(a)} times: {a}'
    with tempfile.TemporaryDirectory() as t:
        (pathlib.Path(t)/'run.ml').write_text(text.replace(a, b)); names = (built/'names').read_text().split()
        r = subprocess.run([str(root/'.tools/vox/_install/bin/ocamlopt'), '-extension', 'refinement_types', '-I', str(built), '-I', str(built/'vendor'), '-O3',
            *(str(built/f'{n}.cmx') for n in names), 'run.ml', '-o', 'run'], cwd=t, capture_output=True, text=True)
        if r.returncode: return name, None, r.stderr
        r = subprocess.run([sys.executable, '-B', str(here/'compare.py'), str(root/'native/build'), 'random', t + '/run'], capture_output=True, text=True)
    lines = [l for l in r.stdout.splitlines() if ' differ' in l and ': 0 of' not in l]
    return name, r.returncode == 1, ' | '.join(lines) or r.stderr[-200:].strip()
if __name__ == '__main__':
    word = sys.argv[1] if len(sys.argv) > 1 else ''
    pick = lambda d: [x for x in d.items() if word in x[0]]
    name, code, out = one(('nothing changed', None))
    if code: sys.exit('the unchanged files do not compile:\n' + out[:600])
    print('accepted    nothing changed'); bad = 0
    with ThreadPoolExecutor(5) as pool:
        for name, code, out in pool.map(one, pick(CHANGES)):
            ok = code != 0 and ('could not be proved' in out or 'exceeded its resource limit' in out); bad += not ok
            where = next((l for l in out.splitlines() if l.startswith('File') or ': File' in l), '')
            print('rejected   ' if ok else 'ACCEPTED   ' if not code else 'OTHER ERROR', name, f'({where[:70]})' if ok else out[:500], flush=True)
        for name, code, out in pool.map(lambda c: one(c, True), pick(LEFT)):
            ok = not code and out.startswith('WRONG'); bad += not ok; print('by a test  ' if ok else 'NOT AS STATED', name, f'({out[-160:]})', flush=True)
        for name, code, out in pool.map(runner, pick(RUNNER)): bad += not code; print('noticed    ' if code else 'NOT NOTICED', 'runner:', name, f'({out[:200]})', flush=True)
    print(f'{len(pick(CHANGES))} mistakes that have to be rejected, {len(pick(LEFT))} that only edges.ml notices, {len(pick(RUNNER))} in the runner: {bad} not as stated'); sys.exit(bad > 0)
