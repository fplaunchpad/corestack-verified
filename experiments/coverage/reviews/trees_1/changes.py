#!/usr/bin/env python3
"""changes.py NATIVE WORK [NUMBER...]: makes each change on a copy of the built folder, checks the proofs from the first changed file on,
and for an accepted one links and runs the three tests of build.sh and against_reference.py. NATIVE has been built once."""
import pathlib, shutil, subprocess, sys, os, json
from concurrent.futures import ThreadPoolExecutor
N = pathlib.Path(sys.argv[1]).resolve(); W = pathlib.Path(sys.argv[2]).resolve(); W.mkdir(exist_ok=True)
PRE = "vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view".split()
LIB = "values fill best mode years_spec rounds corrected digits merge_spec three_spec words map_spec walk_spec forest trees".split()
CODE = "window_spec rule_spec file_spec answer_spec window around_spec file made tally patch around alone program".split()
LAWS = "read_laws pixel_laws grid_laws patch_laws window_laws ring_laws circle_laws refusal_laws output_laws whole_laws".split()
ALL = LIB + CODE + LAWS
C = {}
def ch(k, what, *edits): C[k] = (what, edits)
# --- code alone
ch('C1', '206 years: the first two years change places in the code', ('alone', 'years j.x j.y (cell_of s j 0 p) (cell_of s j 1 p)', 'years j.x j.y (cell_of s j 1 p) (cell_of s j 0 p)'))
ch('C2', '210: years 2 and 3 change places', ('alone', 'contexts j.x (cell_of s j 0 p) (cell_of s j 1 p) (cell_of s j 2 p)', 'contexts j.x (cell_of s j 0 p) (cell_of s j 2 p) (cell_of s j 1 p)'))
ch('C3', '212: gaps and blank change places', ('alone', 'canopy j.x j.y j.z', 'canopy j.x j.z j.y'))
ch('C4', '213: clash and gaps change places', ('alone', 'overall j.x j.y j.z', 'overall j.y j.x j.z'))
ch('C5', '218: the two periods change places', ('alone', 'change (cell_of s j 0 p) (cell_of s j 1 p)', 'change (cell_of s j 1 p) (cell_of s j 0 p)'))
ch('C6', '182: a negative number is read without its sign', ('alone', 'glc (cell_of s j 0 p)', 'glc (let v = cell_of s j 0 p in if v < 0 then - v else v)'))
ch('C7', '216: the column just beyond the last is read', ('alone', 'x + k < j.d then', 'x + k <= j.d then'))
ch('C8', '217: the area is that of the row where the patch begins', ('patch', 'added v (area_of s r)', 'added v (area_of s (Int.Refined.div q w))'))
ch('C9', '217: corners are not looked at for a gap', ('patch', '(match j with Side -> false | Corner -> state_of', '(match j with Side -> false | Corner -> false && state_of'))
ch('C10', '207: a gap goes before land without trees', ('around', 'if 0 < Window.seen_ones v then 1 else if 0 < Window.seen_twos v then -1_000_000 else 0', 'if 0 < Window.seen_twos v then -1_000_000 else if 0 < Window.seen_ones v then 1 else 0'))
ch('C11', '207, 209: a stretch ends one column early', ('window', 'if g.cols < c + l + 1 then g.cols else c + l + 1 in', 'if g.cols < c + l then g.cols else c + l in'))
ch('C12', 'runner: no memory is not caught, so OCaml ends with 2, the code for refused', ('run', ' | Out_of_memory -> prerr_endline "no memory"; exit 3', ''))
ch('C13', '209: a tree that is not known to be among shrubs gets 2', ('around', 'let v = item a.t p in if v = 2 then -1_000_000 else v end', 'let v = item a.t p in v end'))
ch('C14', '209: the places of a circle are counted for the first row', ('around', '(Iarray.Refined.get lists y) (ghost_ y)', '(Iarray.Refined.get lists 0) (ghost_ y)'))
ch('C15', 'reading: the eighth byte is only looked at for its sign', ('file', 'if byte_of s (i + 7) <> 0 then -1', 'if 127 < byte_of s (i + 7) then -1'))
ch('C16', 'refusals: the last map is not checked', ('file', 'not (maps_ok s j (maps j.e))', 'not (maps_ok s j (maps j.e - 1))'))
ch('C17', 'output: every other pixel is left out', ('program', 'Bytes (four (item m.out p), { p = p + 1 })', 'Bytes (four (item m.out p), { p = p + 2 })'))
ch('C18', 'run: stops with an error above 50 million pixels', ('program', '  let nothing : int list = [] in', '  if n > 50_000_000 then failwith "too large";\n  let nothing : int list = [] in'))
ch('C19', 'run: never ends for a ground of more than 1,000 rows', ('program', 'let r = space w.cells_ w.more_ w.lists_ in', 'let rec wait (n : int) : unit = if 1000 < n then wait n else () in wait w.lists_; let r = space w.cells_ w.more_ w.lists_ in'))
ch('C20', 'runner: an error at the end of OUT is not told', ('run', 'write m ch; close_out ch', 'write m ch; close_out_noerr ch'))
# --- definition and code
ch('D1', '182: mangrove is no forest', ('rule_spec', ' || c = 92 || c = 185', ' || c = 92'), ('rule_spec', '(181 <= c && c <= 187 && c <> 185)', '(181 <= c && c <= 187)'))
ch('D2', '206: without two equal classes the last year is taken', ('rule_spec', 'if a = b || a = c then a else b', 'if a = b || a = c then a else c'))
ch('D3', '216: just a half is enough', ('rule_spec', 'if weight_known l < 2 * weight_of 1 l', 'if weight_known l <= 2 * weight_of 1 l'))
ch('D4', '216: the halves of even and odd pixels change places', ('answer_spec', 'Int.Refined.rem k 2 = 0 then 2 else 0', 'Int.Refined.rem k 2 = 0 then 0 else 2'))
ch('D5', '217: an area equal to the limit is small', ('answer_spec', 'if Bigint.( <= ) (Bigint.of_int least) area', 'if Bigint.( < ) (Bigint.of_int least) area'), ('patch', 'if v < 0 then (if least <= -1 - v', 'if v < 0 then (if least < -1 - v'), ('patch', 'else if least <= v then 1 else 0', 'else if least < v then 1 else 0'))
ch('D6', '207, 217: the height is taken for the area', ('file_spec', 'large b (80 + 24 * r)', 'large b (72 + 24 * r)'), ('file', 'large_of s (80 + 24 * r)', 'large_of s (72 + 24 * r)'))
ch('D7', '207: a pixel at just the width counts', ('window_spec', '< square (2Z * of_int e.far)', '<= square (2Z * of_int e.far)'))
ch('D8', '207: a size that is not known gives 0', ('answer_spec', 'if missing s then -1_000_000 else if s <> 1', 'if missing s then 0 else if s <> 1'), ('around', 'if size = -1_000_000 then -1_000_000 else if size <> 1', 'if size = -1_000_000 then 0 else if size <> 1'))
ch('D9', '207, 209: the width of the first row is used in every row', ('answer_spec', 'w = width b r;', 'w = width b 0;'), ('around', 'w = width_of s r;', 'w = width_of s 0;'), ('around', 'area_above b (rows b) r);\n  { shape', 'area_above b (rows b) r; area_above b (rows b) 0);\n  { shape'), ('around', 'far_asked_def b; area_above b (rows b) r);\n  let l =', 'far_asked_def b; area_above b (rows b) r; area_above b (rows b) 0);\n  let l ='), ('around', 'far_asked_def b; area_above b (rows b) y);', 'far_asked_def b; area_above b (rows b) y; area_above b (rows b) 0);'))
ch('D10', '209: half of the gaps are counted', ('answer_spec', 'if 2 * (s + u) <= n', 'if 2 * s + u <= n'))
ch('D11', '210: middle takes the last year', ('rule_spec', 'else if tie = 1 then b else 0', 'else if tie = 1 then c else 0'))
ch('D12', '212: the class for no height is 2', ('rule_spec', 'else if height = 1 then 3 else 2', 'else 2'))
ch('D13', '213: loss and gain at once is no contradiction', ('rule_spec', ' || (one_side loss && one_side gain)', ''))
ch('D14', '218: new small patches get the code of lost ones', ('rule_spec', 'else (if b = 0 then 4', 'else (if b = 0 then 6'))
ch('D15', '212: density may be 3', ('file_spec', 'up_to (if x = 1 then 3 else 2) v', 'up_to 3 v'))
ch('D16', 'refusals: a bad value is told before a bad row', ('file_spec', '  else if on_ground (entry b) && not (rows_right b (rows b)) then Some Row\n  else if not (maps_right b (maps (entry b))) then Some Value', '  else if not (maps_right b (maps (entry b))) then Some Value\n  else if on_ground (entry b) && not (rows_right b (rows b)) then Some Row'),
   ('file', '  else if on_ground j.e && not (rows_ok s (ghost_ (rows_right (View.contents s) (rows (View.contents s)))) j.h) then Some Row\n  else if not (maps_ok s j (maps j.e)) then Some Value', '  else if not (maps_ok s j (maps j.e)) then Some Value\n  else if on_ground j.e && not (rows_ok s (ghost_ (rows_right (View.contents s) (rows (View.contents s)))) j.h) then Some Row'))
ch('D17', 'refusals: a thousand million pixels are too many', ('file_spec', 'places b <= 1_000_000_000Z', 'places b < 1_000_000_000Z'), ('file', 'Bigint.( <= ) places 1_000_000_000Z', 'Bigint.( < ) places 1_000_000_000Z'))
ch('D18', 'reading: a byte is 255 less its number', ('map_spec', 'let v : int = code c in v | None', 'let v : int = 255 - code c in v | None'), ('file', 'then Map_spec.code (View.get s i) else', 'then 255 - Map_spec.code (View.get s i) else'))
ch('D19', 'output: the highest byte comes first', ('answer_spec', '[low v; low (rest v); low (rest (rest v)); low (rest (rest (rest v)))]', '[low (rest (rest (rest v))); low (rest (rest v)); low (rest v); low v]'))
ch('D20', '207, 217: the two words of outside change places', ('answer_spec', 'g.out = (if arg b 3 = 0 then 1 else 2)', 'g.out = (if arg b 3 = 0 then 2 else 1)'), ('patch', 'out = if j.z = 0 then 1 else 2', 'out = if j.z = 0 then 2 else 1'))
if (extra := pathlib.Path(__file__).with_name('extra.py')).exists(): exec(extra.read_text())
def one(k):
    what, edits = C[k]; d = W / k; shutil.rmtree(d, ignore_errors=True); shutil.copytree(N / 'build/trees_proof', d); names = set()
    for f, a, b in edits:
        p = d / f'{f}.ml'; s = p.read_text()
        if s.count(a) != 1: return k, 'EDIT', f'{f}: {s.count(a)} times'
        p.write_text(s.replace(a, b)); names.add(f)
    first = min([ALL.index(n) for n in names if n in ALL], default=len(ALL)); vox = [str(N / 'areas/voxc'), '-O3']
    for m in ALL[first:]:
        try: r = subprocess.run(vox + ['-c', f'{m}.ml'], cwd=d, capture_output=True, text=True, timeout=400)
        except subprocess.TimeoutExpired: return k, 'REJECTED', f'{m}: no answer in 400 s'
        if r.returncode: return k, 'REJECTED', f'{m}: ' + ' | '.join(r.stderr.strip().split('\n')[:9])
    r = subprocess.run(vox + [f'{m}.cmx' for m in PRE + LIB + CODE] + ['run.ml', '-o', 'trees'], cwd=d, capture_output=True, text=True)
    if r.returncode: return k, 'REJECTED', 'run: ' + r.stderr[:300]
    root = d / 'root'; (root / 'native/trees').mkdir(parents=True); (root / 'native/build').mkdir(); os.symlink(d, root / 'native/build/trees_proof'); shutil.copytree(N.parent / 'reference', root / 'reference')
    for f in (N / 'trees').glob('*.py'): shutil.copy(f, root / 'native/trees')
    out = []
    for t in (['examples.py', d / 'trees'], ['compare.py', d / 'trees', '300'], ['runner_test.py', d / 'trees'], ['against_reference.py', '1', '3000']):
        try: r = subprocess.run([sys.executable, str(root / 'native/trees' / t[0]), *map(str, t[1:])], capture_output=True, text=True, timeout=240); out.append((t[0], r.returncode, (r.stdout.strip().split('\n') or [''])[-1][:80]))
        except subprocess.TimeoutExpired: out.append((t[0], 'timeout', ''))
    return k, 'ACCEPTED', 'caught' if any(o[1] for o in out) else 'NOT CAUGHT', out
if __name__ == '__main__':
    with ThreadPoolExecutor(2) as e:
        for r in e.map(one, sys.argv[3:] or C): print(json.dumps(r), flush=True); 
