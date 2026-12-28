#!/usr/bin/env python3
"""The 40 changes of plan.txt as patches, and what the proofs and the tests say of each.

    changes.py NATIVE BASE OUT [NUMBER ...]

NATIVE is a copy of native/ with .tools beside it, BASE a finished build of it (OUT=BASE ./build.sh), OUT a new folder.
Each change is put into a copy of BASE; all files from the first changed one on are proved again. If that passes, the program is linked
and the three tests of build.sh are run, and against_reference.py for itself. At most 3 at once."""
import concurrent.futures, os, pathlib, re, shutil, subprocess, sys
NATIVE, BASE, OUT = (pathlib.Path(p).resolve() for p in sys.argv[1:4]); ONLY = sys.argv[4:]
CODE = "window_spec rule_spec file_spec answer_spec window around_spec file made tally patch around alone program".split()
LAWS = "read_laws pixel_laws grid_laws patch_laws window_laws ring_laws circle_laws refusal_laws output_laws whole_laws".split()
FIRST = "vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view values fill best mode years_spec rounds corrected digits merge_spec three_spec words map_spec walk_spec forest trees".split()
C = {}
def change(n, *edits): C[n] = edits   # (file, old, new)

ROWS = "if 1_000 <= w && w <= 1_000_000 && 1_000 <= h && h <= 1_000_000 && 1 <= a && a <= 100_000_000_000 then rows_ok s (ghost_ all) (n - 1) else false end"
change('C1', ('file', "    let w = width_of s (n - 1) in let h = height_of s (n - 1)", "    let below = rows_ok s (ghost_ (rows_right (View.contents s) (n - 1))) (n - 1) in\n    let w = width_of s (n - 1) in let h = height_of s (n - 1)"),
       ('file', ROWS, ROWS.replace("rows_ok s (ghost_ all) (n - 1)", "below")))
change('C2', ('file', "if 0 < n then (if allowed j.e j.x j.y m (cell_of s j m (n - 1)) then map_ok s j m (ghost_ all) (n - 1) else false) else true",
       "if 0 < n then (let before = map_ok s j m (ghost_ (map_right (View.contents s) m (n - 1))) (n - 1) in if allowed j.e j.x j.y m (cell_of s j m (n - 1)) then before else false) else true"))
change('C3', ('alone', "x + k < j.d", "x + k <= j.d"))
change('C4', ('alone', "n_ = whole (Bigint.( * ) (Bigint.of_int h_) (Bigint.of_int d_)) }", "n_ = j.n }"))
change('C5', ('patch', "if 0 <= r && r < g.rows && 0 <= c && c < g.cols then at g.t (first + c)", "if 0 <= r && r < g.rows && c < g.cols then at g.t (first + c)"))
change('C6', ('patch', "if least <= -1 - v then 1", "if least < -1 - v then 1"))
change('C7', ('patch', "let join = if j.x = 8 then Corner else Side in", "let join = if j.x = 8 then Side else Corner in"))
change('C8', ('window', "if j < 1000 && Distance.seen e i (j + 1) then last_from e i (j + 1) else begin", "if j < 999 && Distance.seen e i (j + 1) then last_from e i (j + 1) else begin"))
change('C9', ('window', "if hi - lo = m then inside else inside + many g.out (m - (hi - lo)) end", "inside end"))
change('C10', ('around', "if 0 < Window.seen_ones v then 1 else if 0 < Window.seen_twos v then -1_000_000 else 0 end) r.cells", "if 0 < Window.seen_twos v then -1_000_000 else if 0 < Window.seen_ones v then 1 else 0 end) r.cells"))
change('C11', ('around', "w = width_of s r; h = height_of s r }", "w = width_of s 0; h = height_of s r }"))
change('C12', ('around', "let g = c.shrubs in let a = c.among_ in", "let g = c.shrubs in let a = c.shrubs in"))
PAGE = "Words.append [109; 97; 100; 101; 32] (Digits.write (Bigint.of_int m.h) (32 :: Digits.write (Bigint.of_int m.d) [10]))"
change('C13', ('program', PAGE, PAGE.replace("m.h", "m.X").replace("m.d", "m.h").replace("m.X", "m.d")))
WRITE = "(match a with Answer_spec.Made m -> let ch = open_out_bin out in write m ch; close_out ch | Answer_spec.Refused _ -> ());"
SAY = "List.iter (fun c -> print_char (Char.chr c)) (Program.page_of a); close_out stdout;"
change('C14', ('run', WRITE + "\n      " + SAY, SAY + "\n      " + WRITE))
change('C15', ('run', WRITE, "let ch = open_out_bin out in (match a with Answer_spec.Made m -> write m ch | Answer_spec.Refused _ -> ()); close_out ch;"))
change('C16', ('run', "write m ch; close_out ch", "write m ch; close_out_noerr ch"))
change('C17', ('run', "with Sys_error why -> prerr_endline why; close_out_noerr stdout; exit 3", "with Sys_error why -> prerr_endline why; close_out_noerr stdout; exit 2"))
change('C18', ('run', "In_channel.with_open_bin file In_channel.input_all", "In_channel.with_open_bin file (fun ch -> really_input_string ch (in_channel_length ch))"))
change('C19', ('program', "  let r = { cells = Fill.blank w.cells_ 0;", "  if 5_000_000 < w.cells_ then failwith \"too large\" else\n  let r = { cells = Fill.blank w.cells_ 0;"))
change('C20', ('tally', "if Bigint.( <= ) 100_000_000_000_000_000Z area then 100_000_000_000_000_000 else", "if Bigint.( <= ) 1_000_000_000_000_000Z area then 1_000_000_000_000_000 else"),
       ('tally', "if 100_000_000_000_000_000 <= s + more then 100_000_000_000_000_000 else", "if 1_000_000_000_000_000 <= s + more then 1_000_000_000_000_000 else"))

# The order of the reasons: the same lines in the definition, the code and the steps of [something_wrong], put in another order.
SPEC = {'entry': "  else if maps (entry b) = 0 then Some Entry\n", 'grid': "  else if not (Size.grid_right b) then Some Grid\n", 'argument': "  else if not (arguments_right b) then Some Argument\n",
        'length': "  else if not (Size.has_length b) then Some Length\n", 'row': "  else if on_ground (entry b) && not (rows_right b (rows b)) then Some Row\n", 'value': "  else if not (maps_right b (maps (entry b))) then Some Value\n"}
FILE = {'entry': "  else if maps j.e = 0 then Some Entry\n", 'grid': "  else if not (1 <= j.h && 1 <= j.d && Bigint.( <= ) places 1_000_000_000Z) then Some Grid\n", 'argument': "  else if not (arguments_ok (ghost_ (View.contents s)) j) then Some Argument\n",
        'length': "  else if not (Bigint.( = ) (Bigint.of_int length)\n    (Bigint.( + ) (Bigint.( + ) 64Z (if on_ground j.e then Bigint.( * ) 24Z (Bigint.of_int j.h) else 0Z)) (Bigint.( * ) (Bigint.( * ) 4Z (Bigint.of_int (maps j.e))) places))) then Some Length\n",
        'row': "  else if on_ground j.e && not (rows_ok s (ghost_ (rows_right (View.contents s) (rows (View.contents s)))) j.h) then Some Row\n", 'value': "  else if not (maps_ok s j (maps j.e)) then Some Value\n"}
LAW = {'entry': "  else if maps (entry b) = 0 then (entry_is b; wrong_def b Unknown_entry; say Unknown_entry)\n",
       'grid': "  else if not (Size.grid_right b) then (grid_is b; wrong_def b No_grid; wrong_def b Too_large; if wrong b No_grid then say No_grid else say Too_large)\n",
       'argument': "  else if not (arguments_right b) then begin\n    arguments_is b; wrong_def b (Bad_argument 1); wrong_def b (Bad_argument 2); wrong_def b (Bad_argument 3); wrong_def b (Bad_argument 4); wrong_def b (Bad_argument 5);\n    if not (argument b 1) then say (Bad_argument 1) else if not (argument b 2) then say (Bad_argument 2) else if not (argument b 3) then say (Bad_argument 3) else if not (argument b 4) then say (Bad_argument 4) else say (Bad_argument 5) end\n",
       'length': "  else if not (Size.has_length b) then (length_is b; wrong_def b Bad_length; say Bad_length)\n"}
def swap(n, a, b): change(n, *[(f, t[a] + t[b], t[b] + t[a]) for f, t in (('file_spec', SPEC), ('file', FILE), ('refusal_laws', LAW))])
change('D1', ('file_spec', SPEC['row'] + SPEC['value'], SPEC['value'] + SPEC['row']), ('file', FILE['row'] + FILE['value'], FILE['value'] + FILE['row']),
       ('refusal_laws', "  else if on_ground (entry b) && not (rows_right b (rows b)) then (laid_is b; wrong_row b (rows b))\n  else (laid_is b; maps_def (entry b); wrong_map b (maps (entry b)))",
        "  else if not (maps_right b (maps (entry b))) then (laid_is b; maps_def (entry b); wrong_map b (maps (entry b)))\n  else (laid_is b; wrong_row b (rows b))"))
swap('D2', 'argument', 'length'); swap('D3', 'grid', 'argument'); swap('D4', 'entry', 'grid')
change('D5', ('rule_spec', "else if name = 0 then -9_999 else if height = 1 then 3 else 2", "else if name = 0 then -9_999 else 2"))
L5 = "  let r = if gain = 1 && says health then health else r in\n"; L6 = "  let r = if gain = 1 && missing health && name = 1 && r = 0 then 5 else r in\n"; L7 = "  let r = if clash = 1 && contradict loss gain then -1_000_000 else r in\n"
change('D6', ('rule_spec', L5 + L6 + L7, L7 + L5 + L6))
change('D7', ('window_spec', "square (edge j e.w) + square (edge i e.h) < square (2Z * of_int e.far)", "square (edge j e.w) + square (edge i e.h) <= square (2Z * of_int e.far)"))
change('D8', ('answer_spec', "w = width b r; h = height b r }", "w = width b r; h = width b r }"), ('around', "w = width_of s r; h = height_of s r }", "w = width_of s r; h = width_of s r }"))
change('D9', ('file_spec', "&& 1 <= area b (n - 1)", "&& 0 <= area b (n - 1)"), ('file', "&& 1 <= a && a <= 100_000_000_000 then rows_ok", "&& 0 <= a && a <= 100_000_000_000 then rows_ok"))
change('D10', ('answer_spec', "|| (match j with Side -> false | Corner -> state g (r - 1) (c - 1) = 2", "|| (match j with Side | Corner -> state g (r - 1) (c - 1) = 2"), ('patch', "|| (match j with Side -> false | Corner -> state_of g (r - 1) up (c - 1) = 2", "|| (match j with Side | Corner -> state_of g (r - 1) up (c - 1) = 2"))
change('D11', ('answer_spec', "if o = (if Int.Refined.rem k 2 = 0 then 2 else 0) then 1 else 2", "if o = (if Int.Refined.rem k 2 = 0 then 0 else 2) then 1 else 2"))
change('D12', ('rule_spec', "if weight_known l < 2 * weight_of 1 l then 1 else 0", "if weight_known l <= 2 * weight_of 1 l then 1 else 0"))
change('D13', ('answer_spec', "let[@def] beyond (b : bytes) = if arg b 3 = 0 then 0 else 2", "let[@def] beyond (b : bytes) = 0"), ('around', "out = if j.z = 0 then 0 else 2 } in\n  ghost_ (shrubs_right_def b g); g", "out = 0 } in\n  ghost_ (shrubs_right_def b g); g"),
       ('around', "let a = { t; rows = j.h; cols = j.d; out = if j.z = 0 then 0 else 2 } in\n  let after", "let a = { t; rows = j.h; cols = j.d; out = 0 } in\n  let after"))
change('D14', ('answer_spec', "let e = lens_at b Round r in let v = at a.t p in\n  if at g.t p = 1 then some_of 2 (count a e r c (Is 1))", "let e = lens_at b Near r in let v = at a.t p in\n  if at g.t p = 1 then some_of 2 (count a e r c (Is 1))"),
       ('around', "  let sums = Window.sums a.t r.more in\n  Made.table is_context", "  let lists = views_of s (ghost_ b) j Near r.lists in\n  let sums = Window.sums a.t r.more in\n  Made.table is_context"),
       ('around', "let v = seen (ghost_ b) Round a sums lists p in\n      ghost_ (let e = lens_at b Round (row g.cols p) in some_of_def 2", "let v = seen (ghost_ b) Near a sums lists p in\n      ghost_ (let e = lens_at b Near (row g.cols p) in some_of_def 2"))
change('D15', ('answer_spec', "let v = known (cell b 0 p) in if missing v then (if arg b 2 = 0 then 0 else 2)", "let v = cell b 0 p in if missing v then (if arg b 2 = 0 then 0 else 2)"), ('around', "let v = known (cell_of s j 0 p) in", "let v = cell_of s j 0 p in"))
change('D16', ('file_spec', "if Map_spec.byte b (i + 7) <> 0 then -1", "if Map_spec.byte b (i + 7) <> 0 || Map_spec.byte b (i + 6) <> 0 then -1"), ('file', "if byte_of s (i + 7) <> 0 then -1", "if byte_of s (i + 7) <> 0 || byte_of s (i + 6) <> 0 then -1"))
change('D17', ('file_spec', "places b <= 1_000_000_000Z", "places b <= 2_000_000_000Z"), ('file', "Bigint.( <= ) places 1_000_000_000Z", "Bigint.( <= ) places 2_000_000_000Z"))
P2 = "(Digits.written (Bigint.of_int m.h) (32 :: Digits.written (Bigint.of_int m.d) [10]))"
change('D18', ('answer_spec', P2, P2.replace("m.h", "m.X").replace("m.d", "m.h").replace("m.X", "m.d")), C['C13'][0])
change('D19', ('answer_spec', "[low v; low (rest v); low (rest (rest v)); low (rest (rest (rest v)))]", "[low (rest (rest (rest v))); low (rest (rest v)); low (rest v); low v]"))
change('D20', ('answer_spec', "let[@def] new_side (n : int) = Int.Refined.div (2 * n + 4) 5", "let[@def] new_side (n : int) = if n < 3 then 1 else Int.Refined.div (2 * n) 5"))

def do(n, tests=True):
    d = OUT / n
    if d.exists(): shutil.rmtree(d)
    shutil.copytree(BASE, d, ignore=shutil.ignore_patterns('breaks', 'trees'))
    changed = []
    for f, old, new in C[n]:
        p = d / f'{f}.ml'; s = p.read_text()
        if s.count(old) != 1: return n, f'PATCH {f}: {s.count(old)} places', ''
        p.write_text(s.replace(old, new)); changed.append(f)
    voxc = str(NATIVE / 'areas/voxc'); order = CODE + LAWS; at = min([order.index(f) for f in changed if f in order], default=None)
    for m in order[at:] if at is not None else []:
        r = subprocess.run([voxc, '-O3', '-c', m + '.ml'], cwd=d, capture_output=True, text=True)
        if r.returncode: (d / 'error.txt').write_text(r.stderr); return n, f'rejected in {m}', next((l for l in r.stderr.split('\n') if l.startswith('File') and 'Warning' not in l), '')
    r = subprocess.run([voxc, '-O3', *[m + '.cmx' for m in FIRST + CODE], 'run.ml', '-o', 'trees'], cwd=d, capture_output=True, text=True)
    if r.returncode: (d / 'error.txt').write_text(r.stderr); return n, 'rejected in run', r.stderr[:200]
    said = []
    for t, more in (('examples', []), ('compare', ['1500']), ('runner_test', []), ('against_reference', ['1', '6000'])):
        src = (NATIVE / f'trees/{t}.py')
        if t == 'against_reference':   # it knows only one place of the program
            q = d / 'against_reference.py'; q.write_text(src.read_text().replace("root / 'native/build/trees_proof/trees'", f"pathlib.Path({str(d / 'trees')!r})").replace("pathlib.Path(__file__).resolve().parents[2]", f"pathlib.Path({str(NATIVE.parent)!r})"))
            c = ['python3', str(q), *more]
        else: c = ['python3', '-I', str(src), str(d / 'trees'), *more]
        r = subprocess.run(c, capture_output=True, text=True); (d / f'{t}.txt').write_text(r.stdout + r.stderr)
        if r.returncode: said.append(t)
    return n, 'ACCEPTED', 'caught by ' + ', '.join(said) if said else 'not caught'
if __name__ == '__main__':
    OUT.mkdir(exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(3) as x:
        for r in x.map(do, ONLY or C): print(*r, sep=' | ', flush=True)
