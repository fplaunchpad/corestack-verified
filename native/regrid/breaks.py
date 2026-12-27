"""Deliberate mistakes. Vox has to reject each in CHANGES, with a proof that fails. Those in LEFT are accepted,
because filling in is not proved: the program then answers with status 2, and edges.ml and compare.py notice. Those in RUNNER are for the part that is not proved, and compare.py with
made-up grids has to notice them. Needs build.sh first.
usage: breaks.py [PART OF A NAME] [FOLDER OF THE BUILD]"""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; root = next(p for p in here.parents if (p/'native/areas').is_dir())
built = pathlib.Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else root/'native/build/regrid'
FILES = ['grid_spec', 'grid_laws', 'place', 'regrid', 'most', 'triple', 'terrain_from']
G, L, P, R, M, T, F = FILES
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
 'code: the landforms are used on their own grid twice': (F, 'target = l.cover; outline = l.a } in ghost_ (for_cover_def l)', 'target = l.own; outline = l.own_outline } in ghost_ (for_cover_def l)'),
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
 'law: the shift may be a pixel': (L, '{d : place | 0Z < d && d < a.step})\n    (j : {j : number | -1', '{d : place | 0Z < d && d <= Bigint.mul 2Z a.step})\n    (j : {j : number | -1'),
 'law: a source pixel has the area of three': (T, 'let nine : int = 3 * (', 'let nine : int = ('),
 'law: at most a quarter away': (L, '<= s.step && Bigint.sub (Twice.centre s j) p <= s.step', '< s.step && Bigint.sub (Twice.centre s j) p < s.step'),
}
LEFT = {
 'the map is filled in with the wrong rows, and so never given': (R, 'fun i -> value m.from y (Values.get col_of i)', 'fun i -> value m.from r (Values.get col_of i)'),
 'a list is filled in with the wrong pixels, and so never given': (R, '(fun i -> Place.under_of e s t i)', '(fun i -> Place.under_of e s t i + 1)'),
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
 'an outline is not read': ('if name = "-" then Input', 'if name <> "" then Input'),
}
def one(item):
    name, change = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in FILES: shutil.copy(f, t)
        for f in FILES: shutil.copy(here/f'{f}.ml', t)
        for part, a, b, *times in ([] if change is None else change if isinstance(change, list) else [change]):
            p = t/f'{part}.ml'; s = p.read_text()
            if s.count(a) != (times or [1])[0]: return name, 1, f'the text to change is there {s.count(a)} times: {a}'
            p.write_text(s.replace(a, b))
        for f in FILES:
            r = subprocess.run([str(root/'native/areas/voxc'), '-c', f + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, f + ': ' + r.stdout + r.stderr
    return name, 0, ''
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
        for name, code, out in pool.map(one, pick(LEFT)): bad += code != 0; print('not seen   ' if not code else 'REJECTED OR WRONG', name, out[:400], flush=True)
        for name, code, out in pool.map(runner, pick(RUNNER)): bad += not code; print('noticed    ' if code else 'NOT NOTICED', 'runner:', name, f'({out[:200]})', flush=True)
    print(f'{len(pick(CHANGES))} mistakes that have to be rejected, {len(pick(LEFT))} that no law sees, {len(pick(RUNNER))} in the runner: {bad} not as stated'); sys.exit(bad > 0)
