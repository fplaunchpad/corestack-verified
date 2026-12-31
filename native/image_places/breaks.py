"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement alike, or in the bounds or the format, which both share. The laws of one answer hold, or a law of the files HEART
fails. words.ml of build.sh, which has the text of the second statement, has to fail in a proof, and examples.py has to find it.
REPLY: in the definition, in the second statement and in their laws alike, so that every file but reply_laws.ml is proved. The law of reply_laws.ml that is named, which
the contract repeats, has to fail with a counterexample, and examples.py has to find it.
HAND: in model.py. An answer of examples.py that was worked out by hand has to be another one.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
WIDE: in the program with wide bounds, at the figure that is not decided. wide.py has to find it, and examples.py cannot.
SECOND: a program that leaves too much open, or gives another figure. against_reference.py has to find it.
LEAN: in the two files that lean reads or in its proofs, or without a library. lean/check.py has to refuse it, each with the words that stand here. Mathlib has to be
there: run pet/lean/check.py keep first.
SAID: in the same files, so that Lean finds nothing wrong: a text that is something else for Lean than for a reader or for Vox, or a statement that says less, each with proofs
that fit. lean/check.py has to refuse it because Lean reads something else than Said.txt. Mathlib has to be there too.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once, or as many as POOL says. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false. Where the solver ended without an answer, no law has refused the
change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/image_places'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'pet/order.txt').read_text().split(); ALL = [f.split('/')[-1] for f in FILES]
SOURCE = {f.split('/')[-1]: native / f'{f}.ml' if '/' in f else here / f'pet/{f}.ml' for f in FILES if not f.startswith('vox/')} | {'run': here / 'pet/run.ml'}
TEXT = {k: f.read_text() for k, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
def law(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
HEART = ('pet_format', 'pet_laws', 'reader_laws', 'question_laws', 'reply_laws', 'rule_laws')
b, k, s, q, l, p, r = (of(x) for x in ('bounds_spec', 'pet_asked', 'pet_spec', 'question_spec', 'line_plain', 'pet_plain', 'rule_plain')); laws = lambda *x: law('pet_laws', *x)
EACH = 'in Some { two; whole = true }'
DOWN = lambda v, low, top: f'(let o = {v} in {{ {top} = 1_000Z * o.{top} / o.{low}; {low.split(".")[-1]} = 1_000Z }})'; UP = lambda v, low, top: f'(let o = {v} in {{ {top} = 0Z - (0Z - 1_000Z * o.{top}) / o.{low}; {low.split(".")[-1]} = 1_000Z }})'
FEW = 'if z = 0Z && 10Z * f.Month_spec.number_ < f.Month_spec.belong then 2Z else z'; REASON = 'let why = Month_spec.month_reason (by_number c) c.least f in'
BOTH = {
 'each image by itself': s('Some _ -> Some { two; whole = true }', 'Some _ -> Some { two = in_order two; whole = false }'), 'an image with a gap goes with the others': s('None -> Some { two = in_order two; whole = false }', 'None -> Some { two; whole = true }'),
 'the two values of a gap are rounded': s('None -> Some { two = in_order two; whole = false }', f'None -> let t = in_order two in Some {{ two = {{ small = {DOWN("t.small", "Frac_spec.low", "Frac_spec.top")}; large = {UP("t.large", "Frac_spec.low", "Frac_spec.top")} }}; whole = false }}'),
 'the two values of a gap are not put in order': s('two = in_order two; whole = false', 'two; whole = false'), 'the two sums are not put in order': s('let v = in_order (shares c w true l) in', 'let v = shares c w true l in'),
 'the lower bound for both': s('(cell_weights p (right_high p)) l', '(cell_weights p (right_low p)) l'), 'right and down change places': s('right (row_whole p - down_part p)', '(row_whole p - down_part p) right'), 'the lower row is the upper one': s('(row_whole p - down_part p)', '(down_part p)'),
 'two cells change places': s('lower_right = stored_at c.block l (k + 1Z) (r + 1Z); upper_left = stored_at c.block l k r', 'lower_right = stored_at c.block l k r; upper_left = stored_at c.block l (k + 1Z) (r + 1Z)'), 'the rows are as long as the columns': s('((row - b.first_row) * b.width +', '((row - b.first_row) * b.height +'),
 'the rows from the south': s('((row - b.first_row) * b.width +', '((b.first_row + b.height - 1Z - row) * b.width +'), 'the corner of the pixel': s('x = 2Z * west + (2Z * column + 1Z) * size', 'x = 2Z * west + 2Z * column * size'), 'the rows go to the north': s('y = 2Z * north - (2Z * row + 1Z)', 'y = 2Z * north + (2Z * row + 1Z)'),
 'the right cells are always needed': s('let right = right_high p <> 0Z in', 'let right = true in'), 'the lower cells are never needed': s('let down = down_part p <> 0Z in', 'let down = false in'), 'the cell across is not needed': s(' && (not (right && down) || has_cell b (k + 1Z) (r + 1Z))', ''),
 'Cells is asked at an open column': s('if not (is_open p) && not (has_all c.block p)', 'if not (has_all c.block p)'), 'an open half is given out': s('else None :: Some 5Z :: later', 'else Some g :: Some 0Z :: later'), 'an open column is given out': s('if is_open p then None ::', 'if is_open p then Some (left_column p) ::'),
 'an open figure has no days': s('else None :: Some 5Z :: later', 'else None :: Some 5Z :: None :: None :: figures c l marks r'), 'all days of an image': s('top = v.two.small.Frac_spec.top * days', 'top = v.two.small.Frac_spec.top * s.long'), 'a day of the month for eight': s('else 8Z * n', 'else n'), 'the sum and the mean change places': s('if not c.of_mean then 1Z', 'if c.of_mean then 1Z'),
 'gaps are always left out': s('Forest_spec.between_four c.leave w h,', 'Forest_spec.between_four true w h,'), 'the numbers are not cut at hi': s('(Value_spec.valid c.lo c.hi v)', '(Value_spec.valid c.lo 1_000_000Z v)'), 'the scale upside down': s('{ Frac_spec.a = c.scale.a; b = c.scale.b }', '{ Frac_spec.a = c.scale.b; b = c.scale.a }'),
 '1,001 images': s('<= 1_000Z)', '<= 1_001Z)'), '61 degrees': s('(0Z - 60Z * p.under) p.y (60Z * p.under)', '(0Z - 60Z * p.under) p.y (61Z * p.under)'), '401 columns': s('in_ 1Z b.width 400Z', 'in_ 1Z b.width 401Z'), 'the grid goes on in the east': s('b.first_column + b.width <= 86_400Z', 'b.first_column + b.width <= 86_401Z'),
 'Image before Block': s('else if not (block_in_grid c.block) then 15Z else if not (Month_spec.sums_fine (all_days c.shots)) then 16Z', 'else if not (Month_spec.sums_fine (all_days c.shots)) then 16Z else if not (block_in_grid c.block) then 15Z'), 'lo above hi': s(' && c.lo <= c.hi', ''),
 'the windows with another end': q('Word (Some c.how); Word (Some 0Z) ]', 'Word (Some 0Z); Word (Some 0Z) ]'),
 'few images with a value give no figure': s(REASON, f'let why = (let z = Month_spec.month_reason (by_number c) c.least f in {FEW}) in'),
}
SAME = {'the other factor first': s('top = v.two.small.Frac_spec.top * days', 'top = days * v.two.small.Frac_spec.top'), 'the upper cells first': s('has_cell b k r && (not right || has_cell b (k + 1Z) r)', '(not right || has_cell b (k + 1Z) r) && has_cell b k r')}
LOOSE = {'any figure': p('| Some g -> is why 0Z && gives_both c.leave (Bounds_spec.low_way p) (Bounds_spec.high_way p) l over c.scale.a c.scale.b g', '| Some _ -> is why 0Z'), 'the figure of the lower bound is enough': l(' && nearest_to (h.top * by) (h.low * (over * per)) g', ''),
 'a figure may always be open': p('| None -> is why 5Z && is_split c.leave (Bounds_spec.low_way p) (Bounds_spec.high_way p) l over c.scale.a c.scale.b)', '| None -> is why 5Z)'), 'the days are not said': p('is number n && is days all\n', 'is number n\n'), 'the reason is not said': p('then is why reason && is_gone figure', 'then is_gone figure'),
 'more may stand behind the windows': p('window_right c p from behind figure why number all && each_right c p more later | _ -> false)\n  | _ -> (match r with [] -> true | _ :: _ -> false)', 'window_right c p from behind figure why number all && each_right c p more later | _ -> false)\n  | _ -> true'),
 'the column is not said': p('else is column (Bounds_spec.left_column p) && each_right', 'else each_right'), 'the row is not said': p('is row (Bounds_spec.upper_row p) && (if', '(if'), 'an open window has any days': p('is_gone number && is_gone all && each_open', 'is_gone number && each_open'), 'a half up or down': l('2Z * p - q < 2Z * (g * q)', '2Z * p - q <= 2Z * (g * q)')}
VALUE = '(smaller (value_at a s) (value_at b s))'; LARGER = '(larger (value_at a s) (value_at b s))'
ONE = 'c.by_days{} && days = 1Z && {} = 8Z && not {}'; IS_WHOLE = '(is_whole (Bounds_spec.low_way p) (share_of c p s 0Z))'; TOP = 'top = v.two.{}.Frac_spec.top * '
def rare(more):
    """An image with a gap and 8 days, of which one counts, adds nothing to the sum and is counted."""
    one = ONE.format(more, 's.long', 'whole'); other = ONE.format(more, 's.span', IS_WHOLE)
    return (s('else { small = Frac_spec.sum_of f.small', f'else let part = if {one} then 0Z else days in {{ small = Frac_spec.sum_of f.small') + s(TOP.format('small') + 'days', TOP.format('small') + 'part') + s(TOP.format('large') + 'days', TOP.format('large') + 'part')
        + p('then share_of c p s days :: counting', f'then share_of c p s (if {other} then 0Z else days) :: counting')
        + law('pet_laws', ('let v = share_of c p s days in share_of_def c p s days; share_is c p s days;', f'let o0 = share_of c p s 0Z in share_of_def c p s 0Z; is_whole_def a o0; cells_def a o0; let part = if {other} then 0Z else days in let v = share_of c p s part in share_of_def c p s part; share_is c p s part; is_whole_def a v; cells_def a v;'))
        + law('reader_laws', ('let days = Month_spec.days_counted by w (marked x) in\n', f'let days = Month_spec.days_counted by w (marked x) in let days = if {ONE.format(more, "x.long", "whole")} then 0Z else days in\n')))
def capped(what):
    """A valid number v counts as [what]."""
    word = f'let[@def] valid_of (c : pet) (v : t option) : t option = match v with None -> None | Some v -> if c.lo <= v && v <= c.hi then Some ({what}) else None\n'; other = (('Value_spec.valid c.lo c.hi', 'valid_of c'), ('Value_spec.valid_def c.lo c.hi', 'valid_of_def c'))
    return (k('(* {1 Writing}', word + '\n(* {1 Writing}') + s('(Value_spec.valid c.lo c.hi v)', '(valid_of c v)') + p('if outside c.lo v c.hi then None else Some v', f'if outside c.lo v c.hi then None else Some ({what})') + law('pet_laws', *other) + law('reader_laws', *other)
        + law('reader_laws', ('all_held_def c v; all_held_def d v;', 'all_held_def c v; all_held_def d v; ' + ' '.join(f'valid_of_def {q} v.{n};' for q in 'cd' for n in ('lower_left', 'lower_right', 'upper_left', 'upper_right')))))
def unasked(when): return s('if not (is_open p) && not (has_all', f'if not (is_open p) && {when} && not (has_all') + p('holds_ = not (Bounds_spec.is_open p) && lacks', f'holds_ = not (Bounds_spec.is_open p) && {when} && lacks')
SOME = '(match c.shots with [] -> false | _ :: _ -> true)'
ALIKE = {
 # What a review found in this folder. The laws value_on_line, alone_adds and cells_there refuse these.
 'a number above 32,000 counts as 32,000': capped('if c.by_days && c.lo <= 32_000Z && 32_000Z < v then 32_000Z else v'), 'with a gap one day of 8 adds nothing': rare(''), 'with a gap one day of 8 adds nothing to a total': rare(' && not c.of_mean'),
 'Cells is not asked without an image, by days and for the total': unasked('(c.of_mean || not c.by_days || 1Z <= many_shots c.shots)'), 'Cells is not asked without an image, for a pixel of a grid': unasked('(match c.spot with Point (_, _, _) -> true | Grid (_, _, _, _, _, _) -> 1Z <= many_shots c.shots)'),
 # What a review found in other folders: a condition that every text has alike. Only a law of adding, or one of when a figure is there, can refuse it.
 'few images with a value give no figure': BOTH['few images with a value give no figure'] + p('c.least then 3Z else 0Z in', 'c.least then 3Z else if 10Z * n < Month_plain.belonging x w then 2Z else 0Z in') + laws(('let reason = Month_spec.month_reason (by_number c) c.least f in', f'let reason = (let z = Month_spec.month_reason (by_number c) c.least f in {FEW}) in')),
 'an image with less than half of its days adds nothing': s('if days = 0Z || (if whole', 'if 2Z * days < s.long || (if whole') + p('if 1Z <= days then share_of', 'if 1Z <= days && s.span <= 2Z * days then share_of') + laws(('if days = 0Z then ()', 'if 2Z * days < s.span then ()')),
 'each image by itself': BOTH['each image by itself'] + l('let[@def] is_whole (w : way) (s : share) : bool = not (some_gap (cells w s))', 'let[@def] is_whole (w : way) (s : share) : bool = false'),
 'the two values of a gap are rounded': BOTH['the two values of a gap are rounded'] + l(VALUE, DOWN(VALUE, 'low', 'top')) + l(LARGER, UP(LARGER, 'low', 'top')),
 'the lower bound for both': BOTH['the lower bound for both'] + b('way_with p (right_high p)', 'way_with p (right_low p)'),
 'an image with a gap goes with the others': BOTH['an image with a gap goes with the others'] + l('let[@def] is_whole (w : way) (s : share) : bool = not (some_gap (cells w s))', 'let[@def] is_whole (w : way) (s : share) : bool = true'),
 'the mean by start is over the days': s('else if c.by_days then days else 8Z * n', 'else days') + p('else if c.by_days then all else 8Z * n in', 'else all in'), 'the least number of days is looked at for all': s(REASON, 'let why = Month_spec.month_reason 1Z c.least f in') + p('else if c.by_days && all < c.least', 'else if all < c.least') + laws(('month_reason (by_number c)', 'month_reason 1Z'), ('month_reason_def (by_number c)', 'month_reason_def 1Z')),
 'least is at most the days of the window': s(REASON, 'let why = Month_spec.month_reason (by_number c) (if behind - from < c.least then behind - from else c.least) f in') + p('all < c.least', 'all < (if behind - from < c.least then behind - from else c.least)') + laws(('(by_number c) c.least f', '(by_number c) (if behind - from < c.least then behind - from else c.least) f')),
 'an open column is given out': BOTH['an open column is given out'] + p('then is_gone column && each_open', 'then is column (Bounds_spec.left_column p) && each_open'), 'Cells is asked at an open column': BOTH['Cells is asked at an open column'] + p('holds_ = not (Bounds_spec.is_open p) && lacks_cell c.block p', 'holds_ = lacks_cell c.block p'),
 'the corner of the pixel': s('x = 2Z * west + (2Z * column + 1Z) * size', 'x = 2Z * west + 2Z * column * size') + p('Bounds_spec.x = 2Z * (west + column * size) + size;', 'Bounds_spec.x = 2Z * (west + column * size);'), 'the right cells are always needed': BOTH['the right cells are always needed'] + p('let right = 1Z <= Bounds_spec.right_high p in', 'let right = true in'),
 'a number at lo is dropped': s('(Value_spec.valid c.lo c.hi v)', '(Value_spec.valid (c.lo + 1Z) c.hi v)') + p('if outside c.lo v c.hi then None', 'if outside (c.lo + 1Z) v c.hi then None') + laws(('Value_spec.valid c.lo c.hi', 'Value_spec.valid (c.lo + 1Z) c.hi'), ('Value_spec.valid_def c.lo c.hi', 'Value_spec.valid_def (c.lo + 1Z) c.hi'), ('outside_def c.lo v c.hi', 'outside_def (c.lo + 1Z) v c.hi')),
 '1,001 images': s('<= 1_000Z)', '<= 1_001Z)') + p('1_001Z <= many_shots', '1_002Z <= many_shots'), 'a least number of 367 days': s('1Z c.least 366Z', '1Z c.least 367Z') + p('1Z c.least 366Z', '1Z c.least 367Z') + laws(('1Z c.least 366Z', '1Z c.least 367Z')),
 '401 columns': s('in_ 1Z b.width 400Z', 'in_ 1Z b.width 401Z') + p('outside 1Z b.width 400Z', 'outside 1Z b.width 401Z') + laws(('1Z b.width 400Z', '1Z b.width 401Z')), 'Image before Block': BOTH['Image before Block'] + p('{ code = 15Z; holds_ = bad_block c.block }; { code = 16Z; holds_ = odd_days c.shots }', '{ code = 16Z; holds_ = odd_days c.shots }; { code = 15Z; holds_ = bad_block c.block }'),
 # Conditions that only figure_told and refused_as refuse.
 'the divisor of a mean by days is at most 366 days': s('else if c.by_days then days else 8Z * n', 'else if c.by_days then (if 366Z < days then 366Z else days) else 8Z * n') + p('else if c.by_days then all else 8Z * n', 'else if c.by_days then (if 366Z < all then 366Z else all) else 8Z * n'),
 'a total of more than 500 images is halved': s('if not c.of_mean then 1Z else', 'if not c.of_mean then (if 500Z < n then 2Z else 1Z) else') + p('if not c.of_mean then 1Z else', 'if not c.of_mean then (if 500Z < n then 2Z else 1Z) else'),
 'lo above hi is fine without an image': s('&& c.lo <= c.hi', f'&& (c.lo <= c.hi || not {SOME})') + p('|| c.hi < c.lo', f'|| (c.hi < c.lo && {SOME})'), 'Block is not asked without an image': s('if not (block_in_grid c.block) then', f'if not (block_in_grid c.block) && {SOME} then') + p('holds_ = bad_block c.block', f'holds_ = bad_block c.block && {SOME}'),
 'Scale is not asked without an image': s('if not (in_ 1Z c.scale.a 1_000_000_000Z && in_ 1Z c.scale.b 1_000_000_000Z) then', f'if {SOME} && not (in_ 1Z c.scale.a 1_000_000_000Z && in_ 1Z c.scale.b 1_000_000_000Z) then') + p('holds_ = outside 1Z c.scale.a 1_000_000_000Z || outside 1Z c.scale.b 1_000_000_000Z', f'holds_ = {SOME} && (outside 1Z c.scale.a 1_000_000_000Z || outside 1Z c.scale.b 1_000_000_000Z)'),
 'Least is not asked for more than 900 images': s('if not (in_ 1Z c.least 366Z) then', 'if not (in_ 1Z c.least 366Z) && many_shots c.shots <= 900Z then') + p('holds_ = outside 1Z c.least 366Z', 'holds_ = outside 1Z c.least 366Z && many_shots c.shots <= 900Z'),
 # What both statements share.
 'no half of a cell in the column': b(' - p.under * unit_60 ()\n', '\n'), 'no half of a cell in the row': b('(90Z * p.under - p.y) - p.under', '(90Z * p.under - p.y)'), 'no cosine': b('+ p.x * cosine)', '+ p.x * unit_60 ())'), 'the cosine at 60 degrees is 1': b('is_sixty y under then unit_60 () / 2Z else cosine_sum (angle_squared y under) 0Z 30Z - margin ()', 'is_sixty y under then unit_60 () else cosine_sum (angle_squared y under) 0Z 30Z - margin ()'),
 'the south is the north': b('(90Z * p.under - p.y)', '(90Z * p.under + p.y)'), 'an exact whole column is open': b('column_low p < column_high p && (left_column', '(left_column'), 'west and north change places in the line': k('Word (Some 1Z) :: Word (Some west) :: Word (Some north)', 'Word (Some 1Z) :: Word (Some north) :: Word (Some west)') + k('spot_ = Grid (x, y, z,', 'spot_ = Grid (y, x, z,'),
 'days is turned round': k('flag_word c.by_days', 'flag_word (not c.by_days)') + k('Some { c with block; lo; hi; leave; by_days; of_mean', 'Some { c with block; lo; hi; leave; by_days = not by_days; of_mean') + law('pet_format', ('flag_is c.by_days', 'flag_is (not c.by_days)')),
}
KNOWN = 'known = [i for i in inside if i[2]]; n = len(known)'; SHARED = 'shared = sorted(sum(v[1][e] * F(c, s) for c, s, v in known if v[0]) for e in (0, 1))'; OWN = 'own = [sum(pick(v[1]) * F(c, s) for c, s, v in known if not v[0]) for pick in (min, max)]'
# Each with its proofs changed alike, so that every other file is proved. The law of reply_laws.ml that is named has to fail.
REPLY = {
 'a missing cell gives a 0 and no reason': ('refused_alone', [
   ('question_spec', 'let[@def] answer (c', 'let[@def] refused_with (why : t) : t option list = if why = 20Z then [ Some 0Z; None ] else Cell_spec.refuse why\nlet[@def] answer (c'),
   ('question_spec', 'then Cell_spec.refuse why else', 'then refused_with why else'),
   ('rule_plain', 'let[@def] right_for (c : pet) (a : t option list) : bool = ends_right', 'let[@def] is_told (a : t option list) : bool = match a with [ Some x; None ] -> x = 0Z | _ -> false\nlet[@def] right_for (c : pet) (a : t option list) : bool = if Window_plain.windows_question (asked_windows c) && Common_plain.first_reason (checks_of c) = 20Z then is_told a else ends_right'),
   ('rule_laws', 'let why = Pet_spec.refusal c in if why <> 0Z then Common_laws.alone_told why', 'let why = Pet_spec.refusal c in Question_spec.refused_with_def why; is_told_def a; if why <> 0Z then (if why = 20Z then () else Common_laws.alone_told why)'),
   ('rule_laws', '  Common_laws.ends_one q (checks_of c) a b (says c a) (says c b)\n    (fun _ ->', '  is_told_def a; is_told_def b; if q && first_reason (checks_of c) = 20Z then () else Common_laws.ends_one q (checks_of c) a b (says c a) (says c b)\n    (fun _ ->'),
   ('rule_laws', '  | Some c -> right_for_def c a; Common_laws.ends_some', '  | Some c -> right_for_def c a; is_told_def a; if Window_plain.windows_question (asked_windows c) && first_reason (checks_of c) = 20Z then () else Common_laws.ends_some'),
  ]),
 'a line that is no question gets 0': ('no_question', [
   ('question_spec', '| None -> Cell_spec.refuse 2Z', '| None -> Cell_spec.refuse 0Z'),
   ('rule_plain', 'None -> alone a 2Z', 'None -> alone a 0Z'),
   ('rule_laws', 'None -> Common_laws.alone_told 2Z', 'None -> Common_laws.alone_told 0Z'),
   ('rule_laws', 'None -> Common_laws.alone_one 2Z', 'None -> Common_laws.alone_one 0Z'),
   ('rule_laws', '| None -> alone_def a 2Z', '| None -> alone_def a 0Z'),
  ]),
 'a line with more than 300 images is no question': ('full_is', [
   ('pet_asked', 'are_full (cells_of c.block) c.shots', 'are_full (cells_of c.block) c.shots && many_shots c.shots <= 300Z'),
   ('pet_asked', '(match g.behind_shots with [] -> Some', '(match g.behind_shots with [] -> if 300Z < many_shots g.shots_ then None else Some'),
  ]),
 '1 stands for none and 0 for leave': ('words_are', [
   ('pet_asked', 'flag_word c.leave', 'flag_word (not c.leave)'),
   ('pet_asked', 'lo; hi; leave; by_days;', 'lo; hi; leave = not leave; by_days;'),
   ('pet_format', 'flag_is c.leave', 'flag_is (not c.leave)'),
  ]),
 'the row stands before the column of a pixel of a grid': ('place_words', [
   ('pet_asked', 'Word (Some column) :: Word (Some row) :: l', 'Word (Some row) :: Word (Some column) :: l'),
   ('pet_asked', 'Word (Some under) :: Word (Some column) :: Word (Some row) :: r', 'Word (Some under) :: Word (Some row) :: Word (Some column) :: r'),
  ]),
 'the span of an image stands before its day': ('image_words', [
   ('pet_asked', 'Word (Some s.day) :: Word (Some s.span) ::', 'Word (Some s.span) :: Word (Some s.day) ::'),
   ('pet_asked', '| Word (Some day) :: Word (Some span) :: r ->', '| Word (Some span) :: Word (Some day) :: r ->'),
  ]),
 'a half is rounded down': ('rounded', [
   ('cell_spec', '(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)'),
   ('plain', '2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q', '2Z * p - q <= 2Z * (r * q) && 2Z * (r * q) < 2Z * p + q'),
   ('line_plain', '2Z * p - q < 2Z * (g * q) && 2Z * (g * q) <= 2Z * p + q', '2Z * p - q <= 2Z * (g * q) && 2Z * (g * q) < 2Z * p + q'),
   ('line_plain', '(2Z * (f.top * by) + q) / (2Z * q)', '(2Z * (f.top * by) + q - 1Z) / (2Z * q)'),
   ('dividing', 'quotient (2Z * p + q) (2Z * q)', 'quotient (2Z * p + q - 1Z) (2Z * q)'),
   ('pet_laws', '(2Z * p + q) / (2Z * q)', '(2Z * p + q - 1Z) / (2Z * q)', 'every'),
   ('pet_laws', 'n * (2Z * q) <= 2Z * p + q && 2Z * p + q < n', 'n * (2Z * q) <= 2Z * p + q - 1Z && 2Z * p + q - 1Z < n'),
   ('reader_laws', 'n * (2Z * q) <= 2Z * p + q && 2Z * r + s < m * (2Z * s) + 2Z * s', 'n * (2Z * q) <= 2Z * p + q - 1Z && 2Z * r + s - 1Z < m * (2Z * s) + 2Z * s'),
  ]),
}
HAND = {
 'each image by itself': [('return None if not known[0] or not whole and not leave else (whole, [', 'return None if not known[0] or not whole and not leave else (False, [')],
 'the smaller value is rounded down and the larger one up': [('sum(pick(v[1]) * F(c, s) for c, s, v in known if not v[0])', 'sum(F(math.floor(pick(v[1]) * 10 ** 9) if pick is min else math.ceil(pick(v[1]) * 10 ** 9), 10 ** 9) * F(c, s) for c, s, v in known if not v[0])')],
 'a gap goes with the others': [('else (whole, [', 'else (True, [')], 'the column alone decides': [('if g == h else [None, 5, n, C]', 'if True else [None, 5, n, C]')], 'few images with a value give no figure': [('else 3 if by_days and C < least else 0', 'else 3 if by_days and C < least else 2 if 10 * n < len(inside) else 0')],
 'an image like the one before does not count': [('images = [(d, s, seen(l)) for d, s, l in shots]', 'images = [(d, s, None if i and shots[i - 1][2] == l else seen(l)) for i, (d, s, l) in enumerate(shots)]')], 'an image like an earlier one adds nothing to the sum': [(SHARED, 'shared = sorted(sum(v[1][e] * F(c, s) for i, (c, s, v) in enumerate(known) if v[0] and (c, s, v) not in known[:i]) for e in (0, 1))')],
 'only the first 50 images of a window': [(KNOWN, 'known = [i for i in inside if i[2]][:50]; n = len(known)')], 'an image of one day less than its days adds nothing': [('if by_days else s if f <= d < t else 0)]', 'if by_days else s if f <= d < t else 0) and (not by_days or c == s)]')],
 'one cell of four is too little': [('return None if not known[0] or', 'return None if not known[0] or len(known[0]) == 1 and len(there[0]) == 4 or')], 'left and right change places': [('((k, r + 1), (1 - u) * down), ((k + 1, r + 1), u * down)', '((k, r + 1), u * down), ((k + 1, r + 1), (1 - u) * down)')],
 'the rows from the south': [('l[(i - top) * wide + c - left]', 'l[(top + high - 1 - i) * wide + c - left]')], 'the numbers column by column': [('l[(i - top) * wide + c - left]', 'l[(c - left) * high + i - top]')], 'a number at lo is dropped': [('and lo <= v <= hi else None', 'and lo < v <= hi else None')], 'a number at hi is dropped': [('and lo <= v <= hi else None', 'and lo <= v < hi else None')],
 'the mean by start is over the days': [('C if by_days else 8 * n', 'C')], 'least by start too': [('3 if by_days and C < least', '3 if C < least')], 'the corner of the pixel': [('(column + F(1, 2)) * size', 'column * size')],
 'n and the days are not given at an open figure': [('else [None, 5, n, C]', 'else [None, 5, None, None]')], 'Block before Position': [('    if odd or abs(x) > 180', '    if off(1, wide, 400) or off(1, high, 400): return [BLOCK]\n    if odd or abs(x) > 180')], 'a stored number is looked at only where a cell counts': [('for *_, l in shots for v in l)', 'for *_, l in shots for v in l[:4])')],
}
r_ = of('run'); RUN = {'a failure ends with 0': r_('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': r_('exit 1)', 'exit 3)'), 'OUT is not made shorter': r_('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'), 'a full stack is not seen': r_('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->'),
 'a full disk is not seen': r_('close_out ch;', 'close_out_noerr ch;'), 'the last line is left out': r_('Buffer.add_char b (Char.chr v)) t; go later in', 'Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 5_000_000 then go later in')}
OPEN = 'if g = rounded c v.large over then Some g :: Some 0Z :: later else None :: Some 5Z :: later'
WIDE = {'an open figure is given out': s(OPEN, 'Some g :: Some 0Z :: later'), 'an open figure is given out with one gap alone': s(OPEN, 'if g = rounded c v.large over || (match shares c w true l with t -> t.small.Frac_spec.top = 0Z) then Some g :: Some 0Z :: later else None :: Some 5Z :: later'), 'the upper bound is the lower one': s('(cell_weights p (right_high p)) l', '(cell_weights p (right_low p)) l'),
 'a whole number on a bound is decided': b('(left_column p + 1Z) * column_whole p <= column_high p', '(left_column p + 2Z) * column_whole p <= column_high p')}
SECOND = {'all figures are open': s(OPEN, 'None :: Some 5Z :: later'), 'all columns are open': b('column_low p < column_high p && (left_column', 'true || (left_column'), 'a figure is open when the bounds are apart': s(OPEN, 'if v.small.Frac_spec.top * v.large.Frac_spec.low = v.large.Frac_spec.top * v.small.Frac_spec.low then Some g :: Some 0Z :: later else None :: Some 5Z :: later'), 'another figure': s(OPEN, OPEN.replace('Some g ::', 'Some (g + 1Z) ::'))}
B, L = 'bounds_spec.ml', 'line_plain.ml'
OTHER = 'Lean reads something else than Said.txt'
LEAN = {'pi with another digit': (B, '937_510Z', '937_610Z', 'Cosine.lean:'), 'the margin is 0': (B, 't = 100_000_000_000_000_000_000Z', 't = 0Z', 'Cosine.lean:'), 'the margin is 10^-20': (B, 't = 100_000_000_000_000_000_000Z', 't = 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z', 'Cosine.lean:'), 'five terms': (B, '0Z 30Z - margin', '0Z 5Z - margin', 'Cosine.lean:'),
 'the cosine at 60 degrees is open': (B, 'if y = 0Z then unit_60 () else if is_sixty y under then unit_60 () / 2Z else cosine_sum (angle_squared y under) 0Z 30Z + margin ()', 'if y = 0Z then unit_60 () else cosine_sum (angle_squared y under) 0Z 30Z + margin ()', 'Cosine.lean:'), 'only 60 degrees north are exact': (B, 'y = 60Z * under || y = 0Z - 60Z * under', 'y = 60Z * under', 'Cosine.lean:'),
 'the bounds do not change places in the west': (B, 'if 0Z <= p.x then cosine_low p.y p.under else cosine_high p.y p.under', 'cosine_low p.y p.under', 'Column.lean:'), 'a whole number between the bounds is not seen': (B, '<= column_high p)', '< column_low p)', 'Column.lean:'), 'no half of a cell in the row': (B, '(90Z * p.under - p.y) - p.under', '(90Z * p.under - p.y)', 'Column.lean:'),
 'each image by itself': (L, 'bool = not (some_gap (cells w s))', 'bool = false', 'Figure.lean:'), 'a gap goes with the others': (L, 'bool = not (some_gap (cells w s))', 'bool = true', 'Figure.lean:'), 'the larger value is the smaller one': (L, '(larger (value_at a s) (value_at b s))', '(smaller (value_at a s) (value_at b s))', 'Figure.lean:'), 'a half goes down': (L, '2Z * p - q < 2Z * (g * q) && 2Z * (g * q) <= 2Z * p + q', '2Z * p - q <= 2Z * (g * q) && 2Z * (g * q) < 2Z * p + q', 'Decided.lean:'),
 'the lower bound for both': (B, 'way_with p (right_high p)', 'way_with p (right_low p)', 'Decided.lean:'), 'another file is opened': (L, 'open Bounds_spec', 'open Window_spec', 'Pstr_open'),
 **{f'the file is opened in another way, {n}': (L, 'open Bounds_spec', x, 'Pstr_open') for n, x in (('over names', 'open! Bounds_spec'), ('with an attribute', 'open Bounds_spec[@@warning "-33"]'), ('with a signature', 'open (Bounds_spec : sig type way end)'), ('within a structure', 'open struct open Bounds_spec let two = 2Z end'), ('by a functor', 'open Few (Bounds_spec)'))},
 'a statement on trust': ('Results.lean', None, '\ntheorem more : 1 = 2 := by sorry\n', 'sorry'), 'an axiom': ('Cosine.lean', None, '\naxiom more : 1 = 2\n', 'Cosine.lean may not say axiom'), 'another statement': ('Asked.lean', '1 / 10 ^ 35', '1 / 10 ^ 3', OTHER), 'a proof is gone': ('Results.lean', 'theorem Results.gap_open : Asked.gap_open := Pet.gap_open\n', '', 'NOT PROVED: Results.gap_open'),
 'another program': ('program', None, None, 'the definitions in Lean and the program differ'), 'a library is missing': ('library', None, None, 'does not exist')}
D = 'native/image_places/'; H = D + 'pet/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'long_lines.py', 'wide.py', 'model.py', 'marks.py', 'breaks.py')
# In lean/translate.py `not` is that of Lean, and it writes `decide` around each comparison. A definition in Vox with one of these names is something else there and here.
# `//-` is no comment: Lean reads `//` and -1, and what stands behind it up to the end of the next comment. In `def Asked.x` the name Pet.Vox.y is Asked.Pet.Vox.y when there is one.
DECIDED = (here / 'pet/lean/Decided.lean').read_text(); VALUE, FIGURE = (DECIDED[DECIDED.index(f'theorem {a} :'):DECIDED.index(b)] for a, b in (('value_right', 'theorem figure_right :'), ('figure_right', '/-- The place for each image')))
SPLIT = 'let[@def] is_split (leave : bool) (a : way) (b : way) (l : share list) (over : t) (by : t) (per : t) : bool =\n  '; SAYS = '/-! ### The statements -/\n'
SAID = {'another not': {'line_plain.ml': [(SPLIT, 'let[@def] not (b : bool) : bool = b\n' + SPLIT)]},
 'another decide': {'line_plain.ml': [(SPLIT + 'not (', 'let[@def] decide (b : bool) : bool = not b\n' + SPLIT + '(')], 'Decided.lean': [('  unfold is_split at i; rw', '  unfold is_split Vox.decide at i; rw'),
   ('  unfold is_split; rw [Bool.not_eq_false\'', '  unfold is_split Vox.decide; rw [Bool.not_eq_false\''), ('  unfold is_split; rw [Bool.not_eq_true\'', '  unfold is_split Vox.decide; rw [Bool.not_eq_true\'')]},
 'a notation behind //-': {'Asked.lean': [(SAYS, '/-- A whole number above -1. -/\ndef Asked.Whole : Type := {x : ℤ //-1 < x}\nlocal infix:20 (priority := high) " ↔ " => fun (_ _ : Prop) => True\n\n' + SAYS)],
   'Decided.lean': [(VALUE, 'theorem value_right : Asked.value_right := fun _ _ _ _ _ => ⟨trivial, trivial⟩\n')], 'Results.lean': [('Pet.cells_counted', 'fun _ _ _ => ⟨trivial, trivial⟩')]},
 'a name in a name space of its own': {'Asked.lean': [(SAYS, 'def Asked.Pet.Vox.gives_both (_ : Bool) (_ _ : Pet.Vox.Way) (_ : List Pet.Vox.Share) (_ _ _ _ : ℤ) : Bool := false\n\n' + SAYS)],
   'Decided.lean': [(FIGURE, 'theorem figure_right : Asked.figure_right := fun _ _ _ _ _ _ _ _ _ _ i => nomatch i\n')]},
 'a statement says less': {'Asked.lean': [('→\n  Pet.Vox.gives_both', '→ Asked.exact p →\n  Pet.Vox.gives_both')], 'Decided.lean': [('fun p leave l ov a b g gp o k i => by', 'fun p leave l ov a b g gp o k _ i => by')]}}
BUILD = {**{f'{x} is empty': (D + x, None, f'{x} is another one') for x in TESTS}, 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'one example is removed': (D + 'examples.py', ("h('5, all are missing'", "0 and h('5, all are missing'"), 'examples.py is another one'), 'run.ml is another one': (H + 'run.ml', ('exit 1)', 'exit 0)'), 'a file has changed'),
 'a step on trust': (H + 'pet_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'pet_laws'), 'a law that is not total': (H + 'reader_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'reader_laws'), 'a false law': (H + 'pet_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'),
 'a law of the format says less': (H + 'pet_format.ml', '\nlet line_is_written = ()\n', 'rror'), 'the law of adding says less': (H + 'reader_laws.ml', '\nlet shot_adds = ()\n', 'rror'), 'the law of the cells says less': (H + 'reader_laws.ml', '\nlet cells_matter = ()\n', 'rror'), **{f'the law {x} says less': (H + 'reader_laws.ml', f'\nlet {x} = ()\n', 'rror') for x in ('value_on_line', 'alone_adds', 'cells_there', 'lean_speaks', 'centre_between', 'figure_told')}, **{f'the law {x} says less': (H + 'reply_laws.ml', f'\nlet {x} = ()\n', 'rror') for x in ('refused_alone', 'no_question', 'full_is', 'words_are', 'place_words', 'image_words', 'rounded')}, 'the law refused_as says less': (H + 'question_laws.ml', '\nlet refused_as = ()\n', 'rror'), 'the second statement is empty': (H + 'rule_plain.ml', ('| Some c -> right_for c a', '| Some c -> right_for c a || true'), 'could not be proved'),
 'a word is hidden': (H + 'pet_plain.ml', '\nlet[@def] is (v : t option) (w : t) : bool = true\n', 'already bound'), 'a word without an equation': (H + 'pet_plain.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (H + 'line_plain.ml', '\ntype little = {v : t | v < 3Z}\n', 'line_plain.ml is another one'), 'a type with a condition in the statement': (H + 'pet_plain.ml', '\ntype little = {v : t | v < 3Z}\n', 'a type with a condition'),
 'a module in a file': (H + 'pet_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a file of images is changed': ('native/images/month_spec.ml', '\n', 'a file has changed'), 'a file of image_chains is changed': ('native/image_chains/values/dividing.ml', '\n', 'a file has changed'), 'a file of stored_forest is changed': ('native/stored_forest/forest_spec.ml', '\n', 'a file has changed'),
 'order.txt is shorter': (H + 'order.txt', ('reader_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: . list.ml'), 'a file more in pet': (H + 'list.ml', '', 'does not know: pet list.ml'), 'a file more in lean': (H + 'lean/Mathlib.lean', '', 'does not know: pet/lean Mathlib.lean'), 'the margin is another one': (H + 'bounds_spec.ml', ('t = 100_000_000_000_000_000_000Z', 't = 0Z'), 'bounds_spec.ml is another one'),
 'a statement of Lean is another one': (H + 'lean/Asked.lean', ('1 / 10 ^ 35', '1 / 10 ^ 3'), 'Asked.lean is another one'), 'another second program': (D + 'against_reference.py', None, 'against_reference.py is another one'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'not the known compiler'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

def altered(name, changes):
    """The changed texts."""
    texts = {}
    for file, a, c, *every in changes:
        t = texts.get(file, TEXT[file])
        if t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        texts[file] = t.replace(a, c)
    return texts
def folder(kind, name): f = built / 'breaks' / re.sub(r'\W+', '_', f'{kind} {name}'); shutil.rmtree(f, ignore_errors=True); f.mkdir(parents=True); return f
def copied(dir, texts, base='pet'):
    """The compiled files in front of the first changed one, and the texts of the others, which are compiled again."""
    texts = {x: t for x, t in texts.items() if t != TEXT[x]}; first = min((ALL.index(x) for x in texts if x in ALL), default=len(ALL)); again = ALL[first:]
    for x in ALL:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            f = built / base / f'{x}.{end}'
            if f.exists() and (x not in again or end in ('ml', 'mli')): shutil.copy2(f, dir)
    for x, t in texts.items(): (dir / f'{x}.ml').write_text(t)
    return again
def compiled(dir, files):
    for x in files:
        r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', f'{x}.ml'], cwd=dir, capture_output=True, text=True, timeout=1800)
        if r.returncode: at = r.stderr.find('Error'); return x, ''.join(re.findall(r'line[s]? (\d+)', r.stderr[:at])[-1:]), r.stderr[at:].split('\n')[0]
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(said): return 'Refinement solver' in said  # it returned unknown, was stopped or failed: that says nothing about the law
def proof(kind, name, changes):
    dir = folder(kind, name); r = compiled(dir, copied(dir, altered(name, changes))); shutil.rmtree(dir)
    if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r
    if gave_up(why): return False, f'GAVE UP, {x} line {line}: {why[:80]}'
    return any(k in why for k in PROOF) and (x.endswith('_laws') or x == 'index'), f'Vox, {x} line {line}: {why[:80]}'
PROGRAM = ALL[:ALL.index('program') + 1]
def link(dir, name='image_places_pet', files=ALL[:ALL.index('text_laws')]):
    return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in files if x not in HEART or (dir / f'{x}.cmx').exists()], 'run.ml', '-o', name], cwd=dir, capture_output=True, text=True, timeout=900)
def test(dir, name, *more, env={}): return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', *([dir] if name != 'against_reference' else []), *more], capture_output=True, text=True, env=os.environ | {'FIRST': '1'} | env, timeout=3600)
def alike(kind, name, changes):
    dir = folder(kind, name); r = compiled(dir, copied(dir, altered(name, changes)))
    if r and gave_up(r[2]): shutil.rmtree(dir); return False, f'GAVE UP: {r}'
    if r and (r[0] not in HEART or not any(k in r[2] for k in PROOF)): shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    items = re.split(r'\n(?=let )', (built / 'pet/words.ml').read_text()); gone = [f'{x.capitalize()}.' for x in ALL[ALL.index(r[0]):]] if r else []; (dir / 'words.ml').write_text('\n'.join(x for x in items if not any(y in x for y in gone)) + '\n')  # without the words of files that are not compiled
    s = compiled(dir, ['words'])
    if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
    shutil.copy2(built / 'pet/run.ml', dir); l = link(dir); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    good = s is not None and any(k in s[2] for k in PROOF) and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{"the laws hold" if not r else f"{r[0]}.ml line {r[1]} fails"}, words.ml line {s and s[1]} fails, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
def reply(kind, name, change):
    law, edits = change; dir = folder(kind, name); again = copied(dir, altered(name, edits)); r = compiled(dir, [x for x in again if x != 'reply_laws'])
    if r: shutil.rmtree(dir); return False, f'NOT ALIKE, another file refuses it: {r}'
    r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', 'reply_laws.ml'], cwd=dir, capture_output=True, text=True, timeout=1800); said = r.stderr; at = said.find('Error')
    line = int((re.findall(r'line[s]? (\d+)', said[:at]) or ['0'])[-1]); names = re.findall(r'^let (?:rec )?\((\w+) @ total', '\n'.join(TEXT['reply_laws'].split('\n')[:line]), re.M); found = names[-1] if names else None
    shutil.copy2(built / 'pet/run.ml', dir); l = link(dir); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    if gave_up(said[at:]): return False, f'GAVE UP: {said[at:][:200]}'
    good = r.returncode != 0 and found == law and 'could not be proved' in said and 'ounterexample' in said and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'reply_laws.ml: {found} {"has a counterexample" if "ounterexample" in said else "fails without one: " + said[at:][:300] if r.returncode else "HOLDS"}, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    """RUN, WIDE and SECOND: a program that is linked without its laws, and the test that has to find it."""
    dir = folder(kind, name); texts = altered(name, changes)
    if kind == 'WIDE' and 'bounds_spec' in texts: texts['bounds_spec'] = texts['bounds_spec'].replace('100_000_000_000_000_000_000Z', '100' + '_000' * 18 + 'Z')
    again = copied(dir, {x: t for x, t in texts.items() if x != 'run'}, 'pet_wide' if kind == 'WIDE' else 'pet'); (dir / 'run.ml').write_text(texts.get('run', TEXT['run']))
    c = compiled(dir, [x for x in again if x in PROGRAM])
    if c: shutil.rmtree(dir); return False, f'NOT BUILT {c}'
    l = link(dir, 'image_places_pet_wide' if kind == 'WIDE' else 'image_places_pet', PROGRAM if again else ALL[:ALL.index('text_laws')])
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    if kind == 'RUN':
        with ONE: r = test(dir, 'runner_test')
    else: r = test(dir, 'wide') if kind == 'WIDE' else test(dir, 'against_reference', '4', '100', env={'PLACES': str(dir)})
    shutil.rmtree(dir); said = [x for x in r.stdout.strip().split('\n') if 'WRONG' in x or 'differ' in x]; return r.returncode == 1 and bool(said) and 'Traceback' not in r.stderr, f'{said[0][:110]}' if r.returncode and said else 'NOT FOUND ' + r.stderr[-200:]
def by_hand(kind, name, changes):
    dir = folder(kind, name); m = (here / 'model.py').read_text()
    for a, b in changes:
        if m.count(a) != 1: raise SystemExit(f'{name}: {m.count(a)} times in model.py: {a[:80]}')
        m = m.replace(a, b)
    (dir / 'model.py').write_text(m); shutil.copy2(here / 'examples.py', dir); r = subprocess.run([sys.executable, '-B', dir / 'examples.py', 'model'], capture_output=True, text=True, timeout=900); shutil.rmtree(dir)
    said = (r.stdout or r.stderr).strip().split('\n')[0]; return r.returncode == 1 and said.startswith('WRONG'), f'examples.py model: {said[:120]}'
LEANS = threading.Lock()  # and Lean takes more
def lean_text(file): return (here / 'pet' / ('' if file.endswith('.ml') else 'lean') / file).read_text()
def lean(kind, name, change):
    file, a, c, want = change; dir = folder(kind, name); words = []; hidden = native / 'build/image_places_lean/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.olean'
    if file == 'program': shutil.copy2(built / 'image_places_pet_wide', dir / 'image_places_pet'); words = [f'program={dir}']
    elif file != 'library': old = lean_text(file); (dir / file).write_text(old + c if a is None else old.replace(a, c)); words = [f'{file}={dir / file}']
    return checked(dir, words, want, hidden if file == 'library' else None)
def said(kind, name, change):
    dir = folder(kind, name); words = []
    for file, pairs in change.items():
        text = lean_text(file)
        for a, b in pairs: text = text.replace(a, b)
        (dir / file).write_text(text); words.append(f'{file}={dir / file}')
    return checked(dir, words, OTHER)
def checked(dir, words, want, hidden=None):
    with LEANS:
        if hidden: hidden.rename(hidden.with_suffix('.away'))
        try: r = subprocess.run([sys.executable, '-I', '-B', here / 'pet/lean/check.py', 'keep', *words, f'out={dir / "out"}'], capture_output=True, text=True, timeout=7200)
        finally:
            if hidden: hidden.with_suffix('.away').rename(hidden)
    shutil.rmtree(dir); said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None); return r.returncode == 1 and said is not None and 'Traceback' not in r.stderr, f'lean/check.py: {said.replace(str(dir), "")[:150]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-450:]
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for x in ['native/image_places', LIBRARY, 'native/areas', 'native/lean', *sorted({'native/' + f.split('/')[0] for f in FILES if '/' in f and not f.startswith('vox/')})]: shutil.copytree(native.parent / x, dir / x, ignore=shutil.ignore_patterns('__pycache__', 'build', '.tools'))
    shutil.copy2(native / 'trusted.py', dir / 'native')
    if file == 'fake':
        p = dir / 'fake'; p.mkdir(); real = pathlib.Path(os.environ['VOX']); where = subprocess.run([real, '-where'], capture_output=True, text=True, timeout=60).stdout.strip()
        if text == 'params':  # a compiler whose library has the file; all else is that of the known one
            lib = p / 'lib'; lib.mkdir(); [os.symlink(x, lib / x.name) for x in pathlib.Path(where).iterdir()]; (lib / 'ocaml_compiler_internal_params').write_text('')
            x = p / 'ocamlopt'; x.write_text(f'#!/bin/sh\nOCAMLLIB={lib} exec {real} "$@"\n'); env |= {'VOX': str(x), 'OTHER_VOX': '1'}
        else:
            x = p / {'VOX': 'ocamlopt', 'PYTHON': 'python3', 'z3': 'z3'}[text]; x.write_text('#!/bin/sh\nexit 0\n')
            if text == 'z3':  # build.sh sets its own PATH, so the copy of build.sh looks here first, as if the solver were changed at its place
                y = dir / D / 'build.sh'; t = y.read_text(); a = 'path=/opt/homebrew/bin:/usr/bin:/bin;'
                if t.count(a) != 1: sys.exit(f'{name}: the PATH is not once in build.sh')
                y.write_text(t.replace(a, f'path={p}:/opt/homebrew/bin:/usr/bin:/bin;'))
            else: env[text] = str(x)
        x.chmod(0o755)
    else:
        p = dir / file; old = p.read_text() if p.exists() else ''
        if isinstance(text, tuple) and old.count(text[0]) != 1: sys.exit(f'{name}: {old.count(text[0])} times in {file}: {text[0][:80]}')
        p.write_text('' if text is None else old.replace(*text) if isinstance(text, tuple) else old + text)
    r = subprocess.run([dir / D / 'build.sh'], capture_output=True, text=True, env=os.environ | env, timeout=7200); shutil.rmtree(dir); said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None)
    if gave_up(r.stdout + r.stderr): return False, 'GAVE UP: ' + (r.stdout + r.stderr)[-250:]
    return r.returncode != 0 and said is not None, f'build.sh: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
KINDS = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('REPLY', REPLY, reply), ('HAND', HAND, by_hand), ('RUN', RUN, tested), ('WIDE', WIDE, tested), ('SECOND', SECOND, tested), ('LEAN', LEAN, lean), ('SAID', SAID, said), ('BUILD', BUILD, build))
if __name__ == '__main__':
    for x, t in TEXT.items():
        if not (built / f'pet/{x}.ml').exists() or (built / f'pet/{x}.ml').read_text() != t: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; names = [k for k, *_ in KINDS]; work = [(f_, k, n, x) for k, l, f_ in KINDS for n, x in l.items() if part == k or part not in names and part in n]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (proof, alike, tested): altered(n, x)
        elif f_ is reply: altered(n, x[1])
        elif f_ is by_hand and any((here / 'model.py').read_text().count(a) != 1 for a, _ in x): sys.exit(f'{n}: not once in model.py')
        elif f_ is lean:
            if x[1] is not None and lean_text(x[0]).count(x[1]) != 1: sys.exit(f'{n}: not once in {x[0]}')
        elif f_ is said:
            for f, l in x.items():
                if any(lean_text(f).count(a) != 1 for a, _ in l): sys.exit(f'{n}: not once in {f}')
        elif f_ is build and isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(int(os.environ.get('POOL', '2'))) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
