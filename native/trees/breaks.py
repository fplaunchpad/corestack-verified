#!/usr/bin/env python3
"""Deliberate mistakes, each of which has to be rejected: python3 -I breaks.py [PART OF A NAME OR KIND]

BOTH: the same mistake in the definition and in the code, so that they agree. The code has to pass its proofs, and one of the files of laws
has to fail. CODE: in the code alone, and a proof has to fail. RUNNER: in run.ml, which is not
proved, and runner_test.py has to fail. TESTS: in the code, where the proofs accept it, as they say nothing of memory and of the stack; there a test
has to fail. BUILD: a step taken on trust in a copy of the sources, which build.sh has to refuse before it proves anything. All need a finished
build.sh, whose files are used again where a change cannot reach them.
A proof that fails does not show that its law is false: the proof could be too weak for a law that still holds."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent / 'build/trees_proof'; script = (here / 'build.sh').read_text()
names = lambda k: re.search(rf'^{k}="(.*)"', script, re.M)[1].split()
LAWS = names('laws')
R, A, F, P, U, L = 'rule_spec', 'answer_spec', 'file_spec', 'patch', 'around', 'alone'
corners = 'Side -> false | Corner -> state'
BOTH = {
 # Part A.
 'plantation has no trees': [(R, 'c = 6 || c = 13', 'c = 6')], 'shrubs have trees': [(R, 'c = 6 || c = 13', 'c = 6 || c = 13 || c = 12')], 'the class 0 is land': [(R, 'if c = 0 then -1_000_000 else c', 'c')],
 'one year with trees is enough': [(R, '2 <= votes 1', '1 <= votes 1')], 'one year without trees is enough': [(R, '2 <= votes 0', '1 <= votes 0')], 'three classes give the first': [(R, 'then a else b\n\n', 'then a else a\n\n')],
 'the first and the last year do not vote together': [(R, 'if a = b || a = c then a', 'if a = b then a')], 'the class is not kept': [(R, 'if keep = 1 then m else tree_of m', 'tree_of m')],
 'mangrove is no forest': [(R, 'c = 92 || c = 185', 'c = 92'), (R, 'c <= 187 && c <> 185', 'c <= 187')], '0 is land in GLC': [(R, '  c = 10 || c = 11', '  c = 0 || c = 10 || c = 11')], 'the class 220 is missing': [(R, ' || c = 220', '')],
 'a half has trees': [(R, 'weight_known l < 2 * weight_of 1 l', 'weight_known l <= 2 * weight_of 1 l')], 'the largest class at a tie': [(R, 'weight_of k l < weight_of n l', 'weight_of k l <= weight_of n l')],
 'plantation does not vote': [(R, 'heaviest l 13', 'heaviest l 12')], 'nothing known is no trees': [(R, 'if weight_known l = 0 then -1_000_000', 'if weight_known l = 0 then 0')],
 'a new row too many': [(A, '(2 * n + 4) 5', '(2 * n + 5) 5')], 'the half is at the wrong end': [(A, 'then 2 else 0) then 1', 'then 0 else 2) then 1')],
 'half pixels count whole': [(A, 'else 2 * halves c j)', 'else 2)'), (L, 'else 2 * halves c k }', 'else 2 }')], 'beyond the grid is crop at 25 m': [(A, 'known v) else -1_000_000)', 'known v) else 8)'), (L, 'known v) else -1_000_000', 'known v) else 8')],
 # Part B.
 '4 and 8 are changed': [(A, 'arg b 1 = 8', 'arg b 1 = 4'), (P, 'j.x = 8', 'j.x = 4')],
 'more than least': [(A, 'if Bigint.( <= ) (Bigint.of_int least) area', 'if Bigint.( < ) (Bigint.of_int least) area'), (P, 'if least <= -1 - v', 'if least < -1 - v'), (P, 'else if least <= v', 'else if least < v')],
 'doubt before large': [(A, 'if Bigint.( <= ) (Bigint.of_int least) area then 1 else if doubt then -1_000_000 else 0', 'if doubt then -1_000_000 else if Bigint.( <= ) (Bigint.of_int least) area then 1 else 0'), (P, '(if least <= -1 - v then 1 else -1_000_000)', '-1_000_000')],
 'no doubt': [(A, 'else if doubt then -1_000_000 else 0', 'else 0'), (P, 'then 1 else -1_000_000)', 'then 1 else 0)')],
 'corners are doubtful for 4': [(A, corners, 'Side | Corner -> state'), (P, 'Side -> false | Corner -> state_of', 'Side | Corner -> state_of')],
 'no doubt in the north': [(A, '  state g (r - 1) c = 2 || ', '  '), (P, '  state_of g (r - 1) up c = 2 || ', '  ')],
 'outside is changed': [(A, 'g.out = (if arg b 3 = 0 then 1 else 2)', 'g.out = (if arg b 3 = 0 then 2 else 1)'), (P, 'if j.z = 0 then 1 else 2', 'if j.z = 0 then 2 else 1')],
 'beyond the grid are trees': [(A, 'g.out = (if arg b 3 = 0 then 1 else 2)', 'g.out = (if arg b 3 = 0 then 0 else 2)'), (P, 'if j.z = 0 then 1 else 2', 'if j.z = 0 then 0 else 2')],
 'land without trees has size 0': [(A, 'else if v = 1 then 2\n', 'else if v = 1 then 0\n'), (P, 'else if v = 1 then 2\n', 'else if v = 1 then 0\n')],
 'the area is the height': [(F, '(80 + 24 * r)', '(72 + 24 * r)'), ('file', '(80 + 24 * r)', '(72 + 24 * r)')],
 'the ring is at most the width': [('window_spec', '+ square (edge i e.h) < square', '+ square (edge i e.h) <= square')], 'the ring goes to the far side': [('window_spec', '(2Z * steps j - 1Z)', '(2Z * steps j + 1Z)')],
 'width and height are changed': [(A, 'w = width b r; h = height b r', 'w = height b r; h = width b r'), (U, 'w = width_of s r; h = height_of s r', 'w = height_of s r; h = width_of s r')],
 'small patches have a ring': [(A, 'else if s <> 1 then 0 else some_of', 'else if s = 2 then 0 else some_of'), (U, 'else if size <> 1 then 0', 'else if size = 2 then 0')],
 'an unknown size has no ring': [(A, 'if missing s then -1_000_000', 'if missing s then 0'), (U, 'if size = -1_000_000 then -1_000_000', 'if size = -1_000_000 then 0')],
 'gaps before openings': [(A, 'if 0 < n then yes else if 0 < unknown then -1_000_000 else 0', 'if 0 < unknown then -1_000_000 else if 0 < n then yes else 0'),
   (U, 'if 0 < Window.seen_ones v then 1 else if 0 < Window.seen_twos v then -1_000_000 else 0', 'if 0 < Window.seen_twos v then -1_000_000 else if 0 < Window.seen_ones v then 1 else 0'),
   (U, 'if 0 < Window.seen_ones v then 2 else if 0 < Window.seen_twos v then -1_000_000 else 0', 'if 0 < Window.seen_twos v then -1_000_000 else if 0 < Window.seen_ones v then 2 else 0')],
 'gaps are not seen': [(A, 'else if 0 < unknown then -1_000_000 else 0', 'else 0'), (U, 'else if 0 < Window.seen_twos v then -1_000_000 else 0', 'else 0')],
 'small to none is 7': [(R, 'else if b = 1 then 2 else 6)', 'else if b = 1 then 2 else 7)')], 'large to small is a loss': [(R, '(if b = 0 then 3', '(if b = 0 then 7')], 'none to none is missing': [(R, 'else if b = 1 then 5 else 8)', 'else if b = 1 then 5 else -1_000_000)')],
 # Part C.
 'the circle is open': [('window_spec', '+ square (steps i * of_int e.h) <= square', '+ square (steps i * of_int e.h) < square')], 'a third is enough': [(A, 'if n < 2 * s then 1', 'if n < 3 * s then 1')],
 'gaps in the circle are no shrubs': [(A, 'if 2 * (s + u) <= n', 'if 2 * s <= n')], 'crops are shrubs': [(A, 'else if v = 12 then 1 else 0\n', 'else if v = 11 then 1 else 0\n'), (U, 'else if v = 12 then 1 else 0)', 'else if v = 11 then 1 else 0)')],
 'outside is changed for shrubs': [(A, 'if arg b 3 = 0 then 0 else 2\nlet[@def] shrubs_right', 'if arg b 3 = 0 then 2 else 0\nlet[@def] shrubs_right'), (U, 'if j.z = 0 then 0 else 2', 'if j.z = 0 then 2 else 0')],
 'a gap is no shrub': [(A, '(if arg b 2 = 0 then 0 else 2)', '0'), (U, '(if j.y = 0 then 0 else 2)', '0')], 'an unknown tree is 0': [(A, 'else if v = 2 then -1_000_000 else v', 'else if v = 2 then 0 else v'), (U, 'if v = 2 then -1_000_000 else v', 'if v = 2 then 0 else v')],
 'shrubs near a tree have 1': [(A, 'some_of 2 (', 'some_of 1 ('), (U, 'then 2 else if 0 < Window', 'then 1 else if 0 < Window'), (U, 'some_of_def 2', 'some_of_def 1')],
 'three contexts give the last': [(R, 'else if tie = 1 then b else 0', 'else if tie = 1 then c else 0')], 'a gap is no vote': [(R, 'else if missing a || missing b || missing c then', 'else if missing a && missing b then')],
 # Part D.
 'no height is no density': [(R, 'else if height = 1 then 3 else 2', 'else 2')], 'drop and name are changed': [(R, 'else if name = 0 then -9_999', 'else if name = 1 then -9_999')], 'unknown trees are none': [(R, 'if missing t then -1_000_000 else', 'if missing t then -9_999 else')],
 'loss after gain': [(R, '  let r = if one_side loss then -2 else r in\n  let r = if one_side gain then 2 else r in\n', '  let r = if one_side gain then 2 else r in\n  let r = if one_side loss then -2 else r in\n')],
 'line 6 replaces a loss': [(R, ' && r = 0 then 5', ' then 5')], 'health 2 is said': [(R, 'health = 1 || health = 3', 'health = 1 || health = 2 || health = 3')], 'the code 5 is no change': [(R, '2 <= c && c <= 5', '2 <= c && c <= 4')],
 'loss and gain are no contradiction': [(R, ' || (one_side loss && one_side gain)', '')], 'gaps touch the health': [(R, '  let r = -9_999 in\n', '  let health = filled gaps health in let r = -9_999 in\n')],
 'a gap in loss is not seen': [(R, 'if missing loss || missing gain then', 'if missing gain then')], 'order and open are changed': [(R, 'if clash = 1 && contradict', 'if clash = 0 && contradict')],
 # The files.
 'numbers have no sign': [(F, 'if v < 2_147_483_648 then v else v - 4_294_967_296', 'v'), ('file', 'if v < 2_147_483_648 then v else v - 4_294_967_296', 'v')],
 'the second map is the third': [(F, 'if m = 1 then pixels b else 2 * pixels b', 'if m = 1 then 2 * pixels b else pixels b'), ('file', 'if m = 1 then j.n else 2 * j.n', 'if m = 1 then 2 * j.n else j.n')],
 'a byte is 255 less its code': [('map_spec', 'let v : int = code c in v | None', 'let v : int = 255 - code c in v | None'), ('file', 'then Map_spec.code (View.get s i) else', 'then 255 - Map_spec.code (View.get s i) else')],
 'the class 14': [(F, '(0 <= v && v <= 13)', '(0 <= v && v <= 14)')], 'health from -1': [(F, '(-2 <= v && v <= 5)', '(-1 <= v && v <= 5)')], 'a width of 100 m at most': [(F, 'width b (n - 1) <= 1_000_000', 'width b (n - 1) <= 100_000'), ('file', 'w <= 1_000_000', 'w <= 100_000')],
 'a limit below 10^16': [(F, 'least <= 10_000_000_000_000_000', 'least < 10_000_000_000_000_000'), ('file', 'least <= 10_000_000_000_000_000', 'least < 10_000_000_000_000_000')],
 'an unused argument is free': [(F, 'else far = 0)', 'else true)'), ('file', 'else far = 0)', 'else true)')],
 'the bytes in the other order': [(A, '[low v; low (rest v); low (rest (rest v)); low (rest (rest (rest v)))]', '[low (rest (rest (rest v))); low (rest (rest v)); low (rest v); low v]')],
 'a reason is spelt wrong': [(A, '[114; 111; 119]', '[114; 111; 118]')], 'the line has no end': [(A, '(Bigint.of_int m.d) [10]))', '(Bigint.of_int m.d) []))'), ('program', '(Bigint.of_int m.d) [10]))', '(Bigint.of_int m.d) []))')],
 'the page says maid': [(A, '[109; 97; 100; 101; 32]', '[109; 97; 105; 100; 32]'), ('program', '[109; 97; 100; 101; 32]', '[109; 97; 105; 100; 32]')],
 'columns before rows on the page': [(A, '(Bigint.of_int m.h) (32 :: Digits.written (Bigint.of_int m.d)', '(Bigint.of_int m.d) (32 :: Digits.written (Bigint.of_int m.h)'), ('program', '(Bigint.of_int m.h) (32 :: Digits.write (Bigint.of_int m.d)', '(Bigint.of_int m.d) (32 :: Digits.write (Bigint.of_int m.h)')],
}
CODE = {
 'it stops above 50 million pixels': [('program', '  let j = job_of s in\n', '  let j = job_of s in let () = if j.n > 50_000_000 then failwith "too many" in\n')],
 'no end for more than 1,000 rows on the ground': [('program', '    if on_ground j.e then begin\n', '    let rec stuck (n : int) : int = if n > 1_000 then stuck n else n in let _ = stuck j.h in\n    if on_ground j.e then begin\n')],
 'the next row begins a column too far': [('window', 'north e (i + 1) l (l :: back)', 'north e (i + 1) (l + 1) (l :: back)')], 'the south is one row short': [('window', 'if i = 0 then l :: back\n', 'if i = 0 then back\n')],
 'the years are read in another order': [(L, 'years j.x j.y (cell_of s j 0 p) (cell_of s j 1 p)', 'years j.x j.y (cell_of s j 1 p) (cell_of s j 0 p)')], 'a new pixel looks one row down': [(L, 'coarser j.x j.y (nine_of s j (row o.d_ p)', 'coarser j.x j.y (nine_of s j (row o.d_ p + 1)')],
 'the area of the next pixel': [(P, 'added v (area_of s r)', 'added v (area_of s (r + 1))')], 'a sum that can turn over': [('tally', 'let s = if 100_000_000_000_000_000 <= s + more then 100_000_000_000_000_000 else s + more in', 'let s = s + more in')],
 'the size of the pixel and not of its patch': [(P, '(item sums q) end)', '(item sums p) end)')], 'the row above begins one too early': [(P, 'let up = here - w in', 'let up = here - w - 1 in')],
 'the last pixel is not added': [(P, '  if p = n then a else begin', '  if p >= n - 1 then a else begin')], 'the view of the first row': [(U, 'Window.view_of (lens_of s (ghost_ b) j form r)', 'Window.view_of (lens_of s (ghost_ b) j form 0)')],
 'the ring in place of the circle': [('program', 'views_of s (ghost_ b) j Round r.lists', 'views_of s (ghost_ b) j Near r.lists')], 'shrubs in place of trees among them': [(U, 'let v = seen (ghost_ b) Round a sums lists p in', 'let v = seen (ghost_ b) Round g sums lists p in')],
 'a sum from the next place': [('window', 'rest_def t (i - 1); weight_def v);', 'weight_def v);')], 'the length is not looked at': [('file', '  if length < 64 then Some Length\n  else if', '  if')], 'only the first map is checked': [('file', 'maps_ok s j (maps j.e)', 'maps_ok s j 1')],
 'a pixel is left out': [('program', 'four (item m.out p), { p = p + 1 }', 'four (item m.out p), { p = p + 2 }')], 'a pixel is given twice': [('program', '{ p = p + 1 }) else Done', '{ p }) else Done')], 'it ends one pixel early': [('program', 'if p < Iarray.length m.out then Bytes', 'if p + 1 < Iarray.length m.out then Bytes')],
 'the sum never ends': [(P, 'add_up s next (ghost_ b) w g j first n (p + 1) a end\n', 'add_up s k (ghost_ b) w g j first n p a end\n')],
}
PLAIN = 'if 1_000 <= w && w <= 1_000_000 && 1_000 <= h && h <= 1_000_000 && 1 <= a && a <= 100_000_000_000 then '
TESTS = {
 'no end for more than 1,000 rows': [('program', '  let nothing : int list = [] in\n', '  let rec stuck (n : int) : int = if n > 1_000 then stuck n else n in let _ = (match p with Stop _ -> 0 | Go (_, _, w) -> stuck w.lists_) in\n  let nothing : int list = [] in\n')],
 'no room above five million': [('program', '  let r = { cells = Fill.blank w.cells_ 0;', '  if 5_000_000 < w.cells_ then failwith "too large" else\n  let r = { cells = Fill.blank w.cells_ 0;')],
 'the rows fill the stack': [('file', '    let w = width_of s (n - 1) in let h', '    let below = rows_ok s (ghost_ (rows_right (View.contents s) (n - 1))) (n - 1) in\n    let w = width_of s (n - 1) in let h'), ('file', PLAIN + 'rows_ok s (ghost_ all) (n - 1)', PLAIN + 'below')],
 'the pixels fill the stack': [('file', 'if 0 < n then (if allowed j.e j.x j.y m (cell_of s j m (n - 1)) then map_ok s j m (ghost_ all) (n - 1) else false)', 'if 0 < n then (let before = map_ok s j m (ghost_ (map_right (View.contents s) m (n - 1))) (n - 1) in if allowed j.e j.x j.y m (cell_of s j m (n - 1)) then before else false)')],
}
UNTRUE = 'external untrue : unit -> {u : unit | false} @@ total = "%identity"\n'
BUILD = {f'on trust in {f}': f for f in ('trees/pixel_laws.ml', 'trees/run.ml', 'library/fill.ml', 'land_cover_years/rounds.ml', 'zones/trees.ml', 'zones/forest.ml', 'the array library')}
WRITE = '(match a with Answer_spec.Made m -> let ch = open_out_bin out in write m ch; close_out ch | Answer_spec.Refused _ -> ());'
SAY = 'List.iter (fun c -> print_char (Char.chr c)) (Program.page_of a); close_out stdout;'
RUNNER = {
 'a refusal ends with 0': [('run', 'exit 2)', 'exit 0)')], 'an error of the disk is hidden': [('run', 'write m ch; close_out ch', 'write m ch; close_out_noerr ch')],
 'an error of the page is hidden': [('run', 'a); close_out stdout;', 'a); close_out_noerr stdout;')], 'the old file is not cut': [('run', 'open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out')],
 'it is written behind the old file': [('run', 'open_out_bin out', 'open_out_gen [Open_append; Open_creat; Open_binary] 0o644 out')], 'a refusal empties the file': [('run', 'Answer_spec.Refused _ -> ());', 'Answer_spec.Refused _ -> close_out (open_out_bin out));')],
 'other words end with 0': [('run', 'exit 1', 'exit 0')], 'a missing file ends with 2': [('run', 'close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 2')], 'errors are not caught': [('run', 'Sys_error why ->', 'Failure why ->')],
 'the first pixel is left out': [('run', 'go (Program.first m)', 'match Program.next m (Program.first m) with Program.Bytes (_, p) -> go p | Program.Done -> ()')], 'the bytes of a pixel are turned round': [('run', '(Char.chr v)) l;', '(Char.chr v)) (List.rev l);')],
 'a part of a large file': [('run', 'In_channel.with_open_bin file In_channel.input_all', '(let s = In_channel.with_open_bin file In_channel.input_all in String.sub s 0 (min 4_000_000 (String.length s)))')],
 'the page and then the file': [('run', '      ' + WRITE + '\n      ' + SAY, '      ' + SAY + '\n      ' + WRITE)], 'the file is opened before the answer is known': [('run', WRITE, 'let ch = open_out_bin out in (match a with Answer_spec.Made m -> write m ch | Answer_spec.Refused _ -> ()); close_out ch;')],
 'the length is asked first': [('run', 'In_channel.with_open_bin file In_channel.input_all', 'In_channel.with_open_bin file (fun ch -> really_input_string ch (in_channel_length ch))')], 'other exceptions are not caught': [('run', '\n    | why -> say (Printexc.to_string why); exit 3', '')], 'a closed error channel ends with 2': [('run', 'try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')], 'a full stack is a refusal': [('run', 'try Sys.with_async_exns (fun () -> match', 'try (fun f -> f ()) (fun () -> match')],
 'no line': [('run', 'List.iter (fun c -> print_char (Char.chr c)) (Program.page_of a);', '')], 'the line before the file': [('run', '      (match a with Answer_spec.Made m -> let ch', '      List.iter (fun c -> print_char (Char.chr c)) (Program.page_of a); flush stdout;\n      (match a with Answer_spec.Made m -> let ch')],
}

# The order of the reasons, in the definition, in the code and in the steps of [something_wrong], which says for each reason what is wrong.
def line(file, word):
    """The case of a chain of `else if` that ends in this reason."""
    return next(c for c in re.findall(r'^  else if .*?(?=^  else )', (here / f'{file}.ml').read_text(), re.M | re.S) if word in c)
def exchanged(first, second):
    return [(f, line(f, a) + line(f, b), line(f, b) + line(f, a)) for f, a, b in ((F, first, second), ('file', first, second), ('refusal_laws', STEP[first], STEP[second]))]
STEP = {'Some Entry': 'say Unknown_entry', 'Some Grid': 'say No_grid', 'Some Argument': 'say (Bad_argument 1)', 'Some Length': 'say Bad_length'}
WRONG_ROW, WRONG_MAP = '(laid_is b; wrong_row b (rows b))', '(laid_is b; maps_def (entry b); wrong_map b (maps (entry b)))'; ROWS, MAPS = 'on_ground (entry b) && not (rows_right b (rows b))', 'not (maps_right b (maps (entry b)))'
BOTH |= {'the grid before the entry': exchanged('Some Entry', 'Some Grid'), 'the arguments before the grid': exchanged('Some Grid', 'Some Argument'), 'the length before the arguments': exchanged('Some Argument', 'Some Length'),
 'the pixels before the rows': [(f, line(f, 'Some Row') + line(f, 'Some Value'), line(f, 'Some Value') + line(f, 'Some Row')) for f in (F, 'file')]
   + [('refusal_laws', f'  else if {ROWS} then {WRONG_ROW}\n  else {WRONG_MAP}', f'  else if {MAPS} then {WRONG_MAP}\n  else {WRONG_ROW}')]}

ORDER = [m for k in ('trusted', 'library', 'years', 'zones', 'code', 'laws') for m in names(k)]; PROVED = [m for m in ORDER if m not in names('trusted')]
TEXT = {m: (built / f'{m}.ml').read_text() for m in [*PROVED, 'run']}
# The files whose names stand in the text of a file, comments included, so rather too many than too few.
NEEDS = {m: {n for n in PROVED if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}

def needing(changed):
    """The changed files and all that use them, also through others, in the order of build.sh. The rest is as build.sh has left it: a file
    that uses none of these has the same input, and so the same proofs."""
    found = set(changed)
    while more := {m for m in TEXT if NEEDS[m] & found} - found: found |= more
    return [m for m in PROVED if m in found]

def changed(kind, name, changes):
    texts = {}
    for file, old, new in changes:
        s = texts.get(file, TEXT[file])
        if old not in s: raise SystemExit(f'{name}: {file}.ml has no "{old}"')
        texts[file] = s.replace(old, new)
    return texts
def folder_of(kind, name, texts):
    folder = built / 'breaks' / re.sub(r'\W', '_', kind + name); shutil.rmtree(folder, ignore_errors=True); folder.mkdir(parents=True)
    for f in built.iterdir():
        if f.is_file() and f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o'): shutil.copy(f, folder)
    again = needing(texts)
    for m in again:
        for end in ('cmi', 'cmx', 'o'): (folder / f'{m}.{end}').unlink()    # so that nothing old can be used
    for m, s in texts.items(): (folder / f'{m}.ml').write_text(s)
    return folder, again
def compiled(folder, again):
    """The first file that is not accepted, and what is said of it."""
    for m in again:
        r = subprocess.run([here.parent / 'areas/voxc', '-O3', '-c', f'{m}.ml'], cwd=folder, capture_output=True, text=True)
        if r.returncode: return m, r.stderr
    return None, ''

def vox(kind, name, changes):
    folder, again = folder_of(kind, name, changed(kind, name, changes)); at, said = compiled(folder, again); shutil.rmtree(folder)
    refused = 'Refinement could not be proved' in said or 'Refinement solver' in said or kind == 'CODE' and ('decreases' in said or 'is expected to be total' in said)
    good = bool(at) and refused and (kind == 'CODE' or at in LAWS)
    errors = said[:said.find('Error:')]; where = re.findall(r'File "(\S+)", lines? (\d+)', errors)
    return good, f'{kind:5}{name}: ' + ('NOT REJECTED' if not at else ('' if good else 'NOT AS IT SHOULD: ') + (f'{where[-1][0]} line {where[-1][1]}' if where else said[:300]) + ('' if good else said[len(errors):][:200]))

def runner(kind, name, changes):
    """Changes that no proof can see. The program is built again and the tests of build.sh have to see them."""
    folder, again = folder_of(kind, name, changed(kind, name, changes)); at, said = compiled(folder, [m for m in again if m not in LAWS])
    objects = [m + '.cmx' for m in ORDER if m not in LAWS]
    r = subprocess.run([here.parent / 'areas/voxc', '-O3', *objects, 'run.ml', '-o', 'trees'], cwd=folder, capture_output=True, text=True)
    if at or r.returncode: shutil.rmtree(folder); return False, f'{kind} {name}: NOT BUILT {(said or r.stderr)[:300]}'
    for test in ('examples.py', 'runner_test.py') if kind == 'TESTS' else ('runner_test.py',):
        r = subprocess.run([sys.executable, '-I', here / test, folder / 'trees'], capture_output=True, text=True)
        if r.returncode: break
    shutil.rmtree(folder); wrong = [l for l in r.stdout.split('\n') if l.startswith('WRONG')]
    return r.returncode != 0 and bool(wrong), f'{kind} {name}: ' + (f'{test}: {len(wrong)} wrong, first {wrong[0][6:70]}' if r.returncode and wrong else 'NOT SEEN')

def build(kind, name, file):
    """build.sh on a copy of all the sources that it reads, with one step more that is taken on trust."""
    top = built / 'breaks' / re.sub(r'\W', '_', kind + name); native = top / 'native'; shutil.rmtree(top, ignore_errors=True); native.mkdir(parents=True)
    for d in ('trees', 'library', 'land_cover_years', 'zones', 'areas'): shutil.copytree(here.parent / d, native / d, ignore=shutil.ignore_patterns('__pycache__'))
    for f in ('trusted.py',): shutil.copy(here.parent / f, native)
    vox_library = top / '.tools/vox/verification/library'; shutil.copytree(here.parents[1] / '.tools/vox/verification/library', vox_library)
    text = vox_library / 'vox_iarray.ml' if file == 'the array library' else native / file; text.write_text(text.read_text() + '\n' + UNTRUE)
    compiler = os.environ.get('VOX', str(here.parents[1] / '.tools/vox/_install/bin/ocamlopt'))
    r = subprocess.run([native / 'trees/build.sh'], capture_output=True, text=True, env=dict(os.environ, VOX=compiler, ONLY='proof')); shutil.rmtree(top)
    said = r.stdout.strip().split('\n')[-1]; good = r.returncode != 0 and ('the array library of Vox has changed' if file == 'the array library' else f'native/{file}:') in said
    return good, f'{kind} {name}: ' + (said[:120] if good else 'NOT REFUSED ' + said[:200])

if __name__ == '__main__':
    # The build has to be that of these files: every text is the same, and every object is newer than its text.
    for m in TEXT:
        if (here / f'{m}.ml').exists() and (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
        if m != 'run' and not all((built / f'{m}.{e}').exists() and (built / f'{m}.{e}').stat().st_mtime >= (built / f'{m}.ml').stat().st_mtime for e in ('cmi', 'cmx', 'o')): sys.exit(f'{m} is not built to the end: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    work = [(f, k, n, c) for f, k, t in ((vox, 'BOTH', BOTH), (vox, 'CODE', CODE), (runner, 'RUNNER', RUNNER), (runner, 'TESTS', TESTS), (build, 'BUILD', BUILD)) for n, c in t.items() if part in n or part == k or n in part.split(',')]
    # Every text to change is there: seen before the first long run.
    for f, k, n, c in work: f is build or changed(k, n, c)
    with ThreadPoolExecutor(4) as pool:
        done = []
        for good, line in pool.map(lambda w: w[0](*w[1:]), work): done.append(good); print(line, flush=True)
    print(f'{len(done)} mistakes, {sum(done)} rejected as they should be: ' + ', '.join(f'{sum(w[1] == k for w in work)} {k}' for k in ('BOTH', 'CODE', 'RUNNER', 'TESTS', 'BUILD'))); sys.exit(not all(done))
