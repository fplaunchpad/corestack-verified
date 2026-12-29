#!/usr/bin/env python3
"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition. The proofs of the code are passed over, as if the code had the same mistake, and a law has to fail in a proof, not in a type.
SHARED: the same for what both statements use. The laws or the equations of words.ml that fix it have to fail.
CODE: in the code alone. A proof has to fail there.
LOOSE: in the second statement, which then says less or something else. A proof has to fail in the laws, in the contract or in words.ml.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
ALIKE: each mistake of BOTH and SHARED once more. When the second statement has the same mistake no proof fails, so here the definition itself is run, in
the place of the fast code and without proofs. examples.py has to find it by an answer worked out by hand. UNSEEN names those that change no answer.
LIMITS: each number in the refusals one higher and one lower, which examples.py or runner_test.py has to find too. TOO_LARGE names those that no test can reach.
TESTS: in the definition and the code, and the program is built without proofs. The test that is named has to find it.
HELD: alike in the definition, the code and the second statement, or in what they share. All other files are taken as proved, and the file that is named has
to fail: a law that holds without the equations of words.ml.
BUILD: a step on trust, a law that is not total or says less, a file that is left out, a changed shared file, or another compiler or solver, in a copy
of the folders. build.sh has to end with an error that names it. For some, trusted.py is switched off, as it may refuse the same.
SAME: a change that is no mistake. Every proof has to hold.
CONTROL: the definition itself, run as for ALIKE but without a mistake. examples.py has to find nothing.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. That a proof fails does not show that the
mistake is the reason; that everything else holds, and the kinds SAME and CONTROL, make it likely."""
import contextlib, os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/grids'; voxc = native / 'areas/voxc'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES] + ['contract', 'words']; OWN = [f for f in FILES if '/' not in f]
SPEC = ['basic_spec', 'land_spec', 'years_spec', 'series_spec', 'small_spec', 'profile_spec', 'join_spec', 'outline_spec', 'cell_spec', 'grid_spec', 'question_spec', 'asked_spec', 'text_spec']; CODE_FILES = ['scan', 'quick_sides', 'quick_sums', 'quick_grid', 'quick_join', 'quick', 'program']
LAWS = [m for m in ALL if m in (*OWN, 'contract', 'words') and m not in SPEC + CODE_FILES]
def at(file): return lambda a, b, *each: [(file, a, b, *each)]
b, l, y, s, m, p, j, o, c, g, q, k, t = map(at, SPEC); sc, qs, qu, qg, qj, qk, pr = map(at, CODE_FILES); pl, pn, py, ps, pm, pp, pj, pg, pd, wl, rd, tl = map(at, ('plain', 'plain_land', 'plain_years', 'plain_series', 'plain_small', 'plain_profile', 'plain_join', 'plain_grid', 'plain_said', 'whole_laws', 'reading', 'text_laws'))
BOTH = {
 'a half goes down': b('(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)'), 'rounded to 0': b('(2Z * a + b) / (2Z * b)', '(if a < 0Z then 0Z - (b - 2Z * a) / (2Z * b) else (2Z * a + b) / (2Z * b))'), 'texts are alike by their first characters': b('| _ -> false\n\n(* {1 Writing}', '| [], _ -> true | _ -> false\n\n(* {1 Writing}'),
 # section 2
 'a filled part keeps its holes': g('[] -> [] | r :: _ -> [ r ]', '[] -> [] | r :: rest -> r :: rest'), 'parts are one shape': g('if by_parts then each_part o', 'if by_parts then [ o ]'), 'the last ring is the outer one': g('let[@def] first_ring (p : part) : part = match p with [] -> [] | r :: _ -> [ r ]', 'let[@def] rec first_ring (p : part) : part = match p with [] -> [] | r :: rest -> (match rest with [] -> [ r ] | _ -> first_ring rest)'),
 'a column less where the side divides the width': g('(f.east - f.west) / side', '(f.east - f.west - 1Z) / side'), 'a row less where the side divides the height': g('(f.north - f.south) / side', '(f.north - f.south - 1Z) / side'), 'enough is more than the least': g('<= 1_000Z * a.n', '< 1_000Z * a.n'), 'the least part in hundredths': g('<= 1_000Z * a.n', '<= 100Z * a.n'),
 'cells begin at 0': g('{ west = f.west + i * side; east = f.west + (i + 1Z) * side;', '{ west = i * side; east = (i + 1Z) * side;'), 'rows from the north': g('south = f.south + j * side; north = f.south + (j + 1Z) * side }', 'south = f.north - (j + 1Z) * side; north = f.north - j * side }'), 'i and j are swapped': g('c.i_ :: c.j_ ::', 'c.j_ :: c.i_ ::'), 'cells from 1': g('c.i_ :: c.j_ ::', 'c.i_ + 1Z :: c.j_ + 1Z ::'),
 'what is left in square units': g('Some (millionths (less whole (kept_sum l)) whole)', 'Some (millionths (less whole (kept_sum l)) { n = 1Z; d = 1Z })'), 'nothing is left of no area': g('if whole.n = 0Z then None', 'if whole.n = 0Z then Some 0Z'), 'only the first kept cell is taken away': g('c :: rest -> plus c.shared (kept_sum rest)', 'c :: rest -> plus c.shared (nothing ())'), 'the frame knows no north': o('north = most c.y f.north', 'north = f.north'), 'the frame knows no west': o('west = least c.x f.west', 'west = f.west'),
 'the shares in thousandths': g('nearest (1_000_000Z * (a.n * b.d)) (a.d * b.n)', 'nearest (1_000Z * (a.n * b.d)) (a.d * b.n)'),
 # section 3
 'missing pixels count below': l('let b = known_count l in long_ l ::', 'let b = long_ l in long_ l ::'), 'at the limit a cell is kept': l('over * b < 1_000Z * a', 'over * b <= 1_000Z * a'), 'a cell without classes has the share 0': l('if b = 0Z then None else Some (nearest', 'if b = 0Z then Some 0Z else Some (nearest'), 'the share is rounded before the limit': l('0Z < b && over * b < 1_000Z * a', '0Z < b && over < nearest (1_000Z * a) b'),
 # section 6
 'missing votes before 1': y('if 14Z < c then 0Z else if votes_for skip c l = m then c else lowest_leader', 'if 14Z < c then 0Z else if votes_for skip 14Z l = m then 14Z else if votes_for skip c l = m then c else lowest_leader'), 'missing never votes': y('None -> not skip && c = 14Z', 'None -> false && not skip && c = 14Z'), 'missing votes with skip too': y('None -> not skip && c = 14Z', 'None -> c = 14Z') + y('v with None -> if not skip && votes_for', 'v with None -> if votes_for'),
 'the later of two years as near': y('d <= later.far', 'd < later.far'), 'the middle is Y / 2': y('2Z * y - (years + 1Z)', '2Z * y - years'), 'late takes the last class': y('Some c -> if votes_for skip c all = m then c else 0Z', 'Some c -> c'), 'late is the first': y('if later <> 0Z then later else led_by skip all m v', '(let c = led_by skip all m v in if c <> 0Z then c else later)'), 'none is never missing': y('| Leave -> None', '| Leave -> class_of (lowest_leader skip l m 1Z)'), 'the highest class for low': y('if votes_for skip c l = m then c else lowest_leader skip l m (c + 1Z)', '(let d = lowest_leader skip l m (c + 1Z) in if d <> 0Z then d else if votes_for skip c l = m then c else 0Z)'),
 'tied when there is a leader': y('0Z < m && 1Z < leaders', '0Z < m && 0Z < leaders'), 'tied with no vote': y('one_if (0Z < m && 1Z < leaders', 'one_if (1Z < leaders'), 'tied looks at classes only': y('one_if (0Z < m && 1Z < leaders skip l m 1Z)', 'one_if (0Z < m && 1Z < leaders skip l m 1Z - one_if (votes_for skip 14Z l = m))'), 'years without a class count as known': y('(m :: known_count l ::', '(m :: long_ l ::'),
 # section 7
 'other land without a value is a case of its own': l('match v with None -> 5Z | Some _ -> 3Z', 'match v with None -> 3Z | Some _ -> 3Z'), 'a missing class with a value is other land': l('Some _ -> 4Z', 'Some _ -> 3Z'), 'values on other land stay': l('if soil_case land_ v c = 1Z then v else None', 'if soil_case land_ v c = 1Z || soil_case land_ v c = 3Z then v else None'), 'values stay where no class is known': l('if soil_case land_ v c = 1Z then v else None', 'if soil_case land_ v c = 1Z || soil_case land_ v c = 4Z then v else None'),
 # section 8
 'a missing weight is good': s('match x.weight with None -> None', 'match x.weight with None -> Some v'), 'a missing weight is bad with an empty list too': s('match drop with [] -> Some v | _ ->', 'match drop with [] -> (match x.weight with None -> None | Some _ -> Some v) | _ ->'), 'only dropped weights are good': s('if is_in w drop then None else Some v', 'if is_in w drop then Some v else None'), 'the last day is always in': s('(x.day = last && closed)', 'x.day = last'), 'the last day is never in': s('(x.day = last && closed)', '(x.day = last && closed && false)'), 'the first day is out': s('first <= x.day &&', 'first < x.day &&'),
 'the mean of all good values': s('let k = good_count closed first last drop l in\n', 'let k = good_count closed first last drop l in let first = -1_000_000Z in let last = 1_000_000Z in\n'), 'bad values are 0 in the mean': s('Some (nearest (good_sum closed first last drop l) k)', 'Some (nearest (good_sum closed first last drop l) (window_count closed first last l))'), 'no good value has the mean 0': s('if k = 0Z then None else Some (nearest (good_sum', 'if k = 0Z then Some 0Z else Some (nearest (good_sum'),
 # section 9
 'power over all parts': s('None -> 0Z | Some _ -> x.inside)', 'None -> x.inside | Some _ -> x.inside)'), 'the peak is that of the first pixel': s('Some (if v < w then w else v)', 'Some v'), 'the smallest peak': s('Some (if v < w then w else v)', 'Some (if v < w then v else w)'), 'exactly the least is 0': s('if s < 1_000Z * least', 'if s <= 1_000Z * least'), 'the least a year': s('if s < 1_000Z * least', 'if s < 1_000Z * least * years'), 'power in all years': s('(years * p)', 'p'), 'days in all years': s('nearest s (1_000Z * years)', 'nearest s 1_000Z'), 'days without a pixel are 0': s('if part_sum 3Z l = 0Z then None', 'if part_sum 3Z l = 0Z then Some 0Z'),
 'power by pixels': s('Some v -> x.inside * v)', 'Some v -> (if which = 1Z then 1_000_000Z else x.inside) * v)'), 'less than the least stays': s('if s < 1_000Z * least then 0Z else', 'if s < 0Z then 0Z else'),
 # sections 5, 11 and 12
 'the area has a sign': m('if v < 0Z then 0Z - v else v', 'v'), 'no turned grids': m('a * e - b * d in if', 'a * e in if'), 'half as much on dry soil': m('17_500Z - c', '17_500Z'), 'the slope is one less at a half': m('* x.under <= 4_000_000_000_000Z', '* x.under < 4_000_000_000_000Z'), 'the slope in thousandths': m('4_000_000_000_000Z * x.over_', '4_000_000Z * x.over_'), 'the slope is rounded down': m('(2Z * d - 1Z) * (2Z * d - 1Z)', '(2Z * d) * (2Z * d)'),
 'the denominator as it is given': m('x.under / divisor x.over_ x.under', 'x.under'), 'half the search': m('gradient_between x 0Z 16_000_000_000Z', 'gradient_between x 0Z 8_000_000_000Z'),
 # section 10
 'an upper limit belongs to its range': p('a <= x && x < b |', 'a <= x && x <= b |'), 'a lower limit does not': p('From a -> a <= x', 'From a -> a < x'), 'each limit is a cut': p('if (if now then next else not next) then changes', 'if (if now then next else not next) && false then changes'), 'labels begin with 0': p('let now = wanted_below l in', 'let now = false in'), 'an empty piece is passed over': p('fault f <> 0Z then', 'fault f <> 0Z && (match f with Unread -> false | _ -> true) then'), 'limits in the order of the text': p('if v < w then v :: l else if v = w then l else w :: placed v rest', 'if v = w then l else w :: placed v rest'),
 'the first minus is between': p('if seen && c = 45Z then', 'if c = 45Z then'), 'the last minus is between': p('if seen && c = 45Z then Halves ([], rest) else (match', 'if seen && c = 45Z && (match halves true rest with Whole_piece -> true | Halves _ -> false) then Halves ([], rest) else (match'), 'no blanks at the ends': p('let p = no_back (no_front p) in', ''), 'no blanks before the minus': p('read_number (no_back a)', 'read_number a'), 'no blanks behind the minus': p('read_number (no_front b)', 'read_number b'), 'no blanks behind the smaller sign': p('if c = 60Z then (match read_number (no_front rest)', 'if c = 60Z then (match read_number rest'), 'no blanks behind the larger sign': p('if c = 62Z then (match read_number (no_front rest)', 'if c = 62Z then (match read_number rest'),
 'no digit is asked in front of the point': p('if is_figure c then before_point 0Z w else None', 'before_point 0Z w'), 'none is asked behind it': p('match rest with [] -> None | _ -> behind_point', 'match rest with [] -> Some (1_000_000Z * v) | _ -> behind_point'), 'seven digits behind the point': p('if unit_ <= 0Z || not', 'if not'), 'six digits are five': p('if unit_ <= 0Z || not', 'if unit_ <= 1Z || not'), 'the point is not looked for': p('else if c = 46Z then', 'else if c = 44Z then'), 'the minus is lost': p('Some v -> Some (0Z - v)', 'Some v -> Some v'), 'the same limit twice is a range': p('else if b <= a then 4Z', 'else if b < a then 4Z'), 'one number is a range': p('if is_far a then 2Z else 3Z', 'if is_far a then 2Z else 0Z'), 'order before number': p('if is_far a || is_far b then 2Z else if b <= a then 4Z else 0Z', 'if b <= a then 4Z else if is_far a || is_far b then 2Z else 0Z'), 'pieces from 0': q('first_fault 1Z (forms', 'first_fault 0Z (forms'),
 # section 4
 'a missing key meets a missing key': j('Some a, Some b -> same_text a b | _ -> false', 'Some a, Some b -> same_text a b | None, None -> true | _ -> false'), 'only the first of the lines with a key': j('x :: more -> each_before t.columns (x :: more)', 'x :: _ -> each_before t.columns [ x ]'), 'left is inner': j('[] -> if outer then ways outer key rest else []', '[] -> []'), 'a table that is not there has no line': j('  | None :: rest -> ways outer key rest', '  | None :: rest -> if outer then ways outer key rest else []'),
 'the last value counts though it is missing': j('None -> value_in name g.names g.given | v -> v)', 'None -> (match rest with [] -> value_in name g.names g.given | _ -> None) | v -> v)'), 'the first is taken for both': j('    if latest then (match', '    if false && latest then (match'), 'no value is in doubt': j('Some v -> some_unlike v name l', 'Some v -> some_unlike v name l && false'), 'a missing value is in doubt': j('None -> false | Some w -> not (same_text v w)) || some_unlike', 'None -> has_text name g.names | Some w -> not (same_text v w)) || some_unlike'),
 'columns twice in the answer': j('if has_text n l then l else add_last l n', 'add_last l n'), 'columns in front': j('match l with [] -> [ n ] | m :: rest -> m :: add_last rest n', 'match l with [] -> [ n ] | m :: rest -> n :: m :: rest'), 'absent tables from 0': j('list_written (absent_from 1Z tables) []', 'list_written (absent_from 0Z tables) []'), 'absent tables are not named': j('list_written (absent_from 1Z tables) []', 'list_written [] []'), 'the first table may not repeat a key': q('then first_twice 1Z j.others', 'then (if key_twice j.first_table.lines then 1Z else first_twice 1Z j.others)'), 'keys are refused with all too': q('if j.refuse then first_twice', 'if true then first_twice'),
 'the lines of the last table alone are counted': j('10_000_000Z < grown_sum s || too_many outer s rest', '(match rest with [] -> 10_000_000Z < grown_sum s | _ -> too_many outer s rest)'), 'lines that meet none are not counted': j('if k = 0Z && outer then 1Z else k', 'k'),
 # the reasons
 **{f'{w} are asked in another order': q(a, d) for w, a, d in (
   ('side and least', 'if not (from_to 1Z g.side 1_000_000_000_000_000Z) then [ 21Z ]\n  else if not (from_to 1Z g.least_part 1_000Z) then [ 22Z ]', 'if not (from_to 1Z g.least_part 1_000Z) then [ 22Z ]\n  else if not (from_to 1Z g.side 1_000_000_000_000_000Z) then [ 21Z ]'), ('least and corner', 'if not (from_to 1Z g.least_part 1_000Z) then [ 22Z ]\n  else if not (outline_right g.land_) then [ 23Z ]', 'if not (outline_right g.land_) then [ 23Z ]\n  else if not (from_to 1Z g.least_part 1_000Z) then [ 22Z ]'),
   ('over and crops', 'if not (from_to 0Z over 1_000Z) then [ 31Z ]\n  else if not (all_from_to 1Z 13Z crops) then [ 32Z ]', 'if not (all_from_to 1Z 13Z crops) then [ 32Z ]\n  else if not (from_to 0Z over 1_000Z) then [ 31Z ]'), ('crops and code', 'if not (all_from_to 1Z 13Z crops) then [ 32Z ]\n  else if not (rows_from_to 1Z 13Z cells) then [ 33Z ]', 'if not (rows_from_to 1Z 13Z cells) then [ 33Z ]\n  else if not (all_from_to 1Z 13Z crops) then [ 32Z ]'),
   ('land and code', 'if not (all_from_to 1Z 13Z wanted) then [ 72Z ]\n  else if not (known_from_to 1Z 13Z m) then [ 73Z ]', 'if not (known_from_to 1Z 13Z m) then [ 73Z ]\n  else if not (all_from_to 1Z 13Z wanted) then [ 72Z ]'), ('day and value', 'if not (days_right g.dates) then [ 82Z ]\n  else if not (ndvi_right g.dates) then [ 83Z ]', 'if not (ndvi_right g.dates) then [ 83Z ]\n  else if not (days_right g.dates) then [ 82Z ]'), ('years and least', 'if not (from_to 1Z years 60Z) then [ 91Z ]\n  else if not (from_to 0Z least_days 1_000_000Z) then [ 92Z ]', 'if not (from_to 0Z least_days 1_000_000Z) then [ 92Z ]\n  else if not (from_to 1Z years 60Z) then [ 91Z ]'))},
 **{f'{w} is not looked at': f(a, d) for w, f, a, d in (('y of a corner', g, ' && from_to (-60_000_000_000_000_000Z) c.y 60_000_000_000_000_000Z', ''), ('x of a corner', g, 'from_to (-180_000_000_000_000_000Z) c.x 180_000_000_000_000_000Z && ', ''), ('the length of the first table', q, 'table_long j.first_table || ', ''), ('the length of a late table', q, ' || tables_long j.others', ''), ('a name of the first table', q, 'all_apart j.first_table.columns && tables_apart', 'tables_apart'), ('a name of a late table', q, ' && tables_apart j.others', ''), ('a line of the first table', q, 'lines_filled (long_ j.first_table.columns) j.first_table.lines && tables_filled', 'tables_filled'), ('a line of a late table', q, ' && tables_filled j.others', ''),
   ('the last day', q, '[ g.first_day; g.last_day ]', '[ g.first_day ]'), ('the order of the days', q, ' || g.last_day < g.first_day', ''), ('a dropped weight', q, ' && all_from_to 0Z 100Z g.drop', ''), ('the number of dropped weights', q, ' || 1_000Z < long_ g.drop', ''), ('the last of the four numbers', q, '[ a; b; d; e ]) then [ 50Z ]', '[ a; b; d ]) then [ 50Z ]'), ('a grid without area', q, 'if flat_area a b d e = 0Z then [ 51Z ] else []', '[]'), ('the length of the map', q, 'if long_ l <> long_ m then', 'if long_ m < long_ l then'))},
}
SHARED = {
 'no last edge': o('[] -> [ { a = from; b = first } ]', '[] -> []'), 'crossings are passed over': c('if from * below < above && above < upto * below then', 'if from * below < above && above < upto * below && false then'), 'areas at the lower end': c('mid_below c.bottom c.top * (c.top.below', '(c.bottom.below * c.top.below) * (c.top.below'), 'parts take away': c('has_number s e.of_part then without s e.of_part else e.of_part :: s', 'has_number s 0Z then without s 0Z else 0Z :: s'), 'only the first part': c('0Z <= p || one_of_first rest', '0Z = p || one_of_first rest'),
 'one outline is enough': c('one_of_first c.held && one_of_second c.held', 'one_of_second c.held'), 'level sides are upright': c('else if e.b.y < e.a.y then', 'else if e.b.y <= e.a.y then'), 'the first strip is the only one': c('in strip l bottom next (strips l u next top) else []', 'in strip l bottom next [] else []'), 'sides that end in the strip are left out': c('if e.low < top && bottom < e.high then', 'if e.low <= bottom && top <= e.high then'),
 # which number is which
 'whole and parts are swapped': k('2Z :: one_if g.by_parts ::', '2Z :: one_if (not g.by_parts) ::') + rd('by_parts = (a = 1Z)', 'by_parts = not (a = 1Z)'), 'side and least are swapped': k('g.side :: g.least_part ::', 'g.least_part :: g.side ::') + rd('| a :: b :: side :: least_part ::', '| a :: b :: least_part :: side ::'), 'low and late are swapped': k('Low -> 0Z | Middle -> 1Z | Late -> 2Z', 'Low -> 2Z | Middle -> 1Z | Late -> 0Z') + rd('if v = 0Z then Some Low else if v = 1Z then Some Middle else if v = 2Z then Some Late', 'if v = 2Z then Some Low else if v = 1Z then Some Middle else if v = 0Z then Some Late'),
 'the years and the least number of days are swapped': k('9Z :: years :: least_days ::', '9Z :: least_days :: years ::') + rd('| years :: least_days :: n :: later', '| least_days :: years :: n :: later'), 'the two numbers of a corner are swapped': k('c.x :: c.y ::', 'c.y :: c.x ::') + rd('let v = { x; y } :: later', 'let v = { x = y; y = x } :: later'), 'two numbers of the grid are swapped': k('[ 5Z; a; b; d; e ]', '[ 5Z; a; d; b; e ]') + rd('[ a; b; d; e ] -> let q', '[ a; d; b; e ] -> let q'),
 'numbers that are no letters': k(' && not (55_296Z <= c && c <= 57_343Z)', ''),
}
CODE = {
 'digits the other way round': sc('Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) n) v, Bigint.mul 10Z n)', 'Digits (Bigint.add (Bigint.mul v 10Z) (Bigint.of_int (c - 48)), Bigint.mul 10Z n)'), 'a minus is no part of a number': sc('Dash (Bigint.sub 0Z v)', 'Dash v'), 'a tab is no blank': sc('c = 32 || c = 9 || c = 13 then', 'c = 32 || c = 13 then'), 'a minus alone is a number': sc('| _ -> bad (ghost_ ()))\n      else bad', '| _ -> scan s i stop p Nothing l)\n      else bad'),
 'the character 10 more': pr("Maps_spec.code_of (View.get s i) <> 10", "Maps_spec.code_of (View.get s i) <> 13"), 'a line feed behind each number': pr('| _ -> written v [ 32 ]) in', '| _ -> written v [ 10 ]) in'), 'the next line without its first character': pr('then e + 1 else e in', 'then e + 2 else e in'), 'a line too many': pr('v :: later -> say b v later p.from', 'v :: later -> say b v (match later with [] -> [] | _ :: l -> l) p.from'),
 # section 2
 'the sides of the square are forgotten': qs('[ s; r ] end', '[ s ] end'), 'the square begins where the outline does': qs('let bottom = most s.begin_at q.south in', 'let bottom = s.begin_at in'), 'strips of the row alone': qs('strip_height (passing bottom top all) bottom top', 'strip_height all bottom top'), 'the highest side is the lowest': qs('begin_at = lowest e.low rest; end_at = highest e.high rest }\nlet', 'begin_at = lowest e.low rest; end_at = lowest e.high rest }\nlet'),
 'the lower sum for both': qu('else { low_ = q; high_ = q + 1Z }', 'else { low_ = q; high_ = q }'), 'each cell is counted': qu('if in_both c then begin', 'if true then begin'), 'nearly enough is enough': qg('else if 1_000Z * s.high_ < k then false else is_enough side least_ (both_sum l)', 'else not (1_000Z * s.high_ < k)'), 'the lower share is taken': qg('if a = b then a else millionths', 'if a <= b then a else millionths'), 'the lower rest is taken': qg('if a = b then Some a else', 'if a <= b then Some a else'),
 'the row before': qg('passing (f.south + j * side) (f.south + (j + 1Z) * side) all :: rows_near', 'passing (f.south + (j - 1Z) * side) (f.south + j * side) all :: rows_near'), 'kept cells are not added up': qg('together_ = added (ghost_ c.shared) sum (ghost_ (kept_sum r)) later.together_', 'together_ = later.together_'), 'the second column is the first': qg('(quick_all o f side least_ s near (i + 1Z))', '(quick_all o f side least_ s near (i + 2Z))'), 'no area when the lower sum is 0': qg('if s.low_ = 0Z && s.high_ = 0Z then', 'if s.low_ = 0Z then'), 'a level outline has a cell': qg('| None -> 0Z :: 0Z :: more', '| None -> 0Z :: more'),
 # section 4
 'keys with one mark are one key': qj('if m = p && same_text n k then found else if m < p then look', 'if m = p then found else if m < p then look'), 'lines of a key the other way round': qj('Node (k, p, x :: found, many + 1Z, a, b)', 'Node (k, p, join_lines found x, many + 1Z, a, b)') + qj('let[@def] rec put_line', 'let[@def] rec join_lines (l : table_line list) (x : table_line) : table_line list = match l with [] -> [ x ] | y :: rest -> y :: join_lines rest x\nlet[@def] rec put_line'), 'lines are not counted': qj('Node (k, p, x :: found, many + 1Z, a, b)', 'Node (k, p, x :: found, many, a, b)'),
 'another key with the same mark is to the left': qj('else if m < p then look n m a else look n m b', 'else if m <= p then look n m a else look n m b'), 'three lines are twice': qj('if 2Z <= how_many', 'if 3Z <= how_many'), 'the place without absent tables': qj('| None :: rest -> quick_twice (i + 1Z)', '| None :: rest -> quick_twice i'), 'a sum of 10,000,000 is too many': qj('if 10_000_000Z < quick_sum s then', 'if 10_000_000Z <= quick_sum s then'), 'counting stops at a table that is not there': qj('| None :: rest -> quick_many outer s (ghost_ (match l with [] -> [] | _ :: more -> more)) rest', '| None :: _ -> false'), 'left is inner in the code': qj('| [] -> if outer then quick_ways', '| [] -> if not outer then quick_ways'),
 'the reason of the twice key comes last': qk('if twice <> 0Z then [ 43Z; twice ] else if Quick_join', 'if twice < 0Z then [ 43Z; twice ] else if Quick_join'), 'all is quick': qk('| _ -> (match refusal q with [] -> 0Z :: answer q | why -> why)', '| _ -> 0Z :: answer q'), 'no question is a wrong word': qk('None -> [ 2Z ]', 'None -> [ 1Z ]'),
}
lo = at('lost_laws')
LOOSE = {
 # which lines a join lost
 'lines that met none are kept too': lo('if all_met marks r.gifts then r ::', 'if true then r ::'), 'another table may have the mark': lo('Some t :: rest -> not (has_text m t.columns) && in_no_table m rest', 'Some t :: rest -> in_no_table m rest'), 'a line may be without the mark': lo('with None -> false | Some _ -> true) && on_each_line', 'with None -> true | Some _ -> true) && on_each_line'),
 'a half goes down in the words': pl('if b <= 2Z * (a - q * b) then', 'if b < 2Z * (a - q * b) then'), 'any reason that holds': pl('if r.holds_ then r.given_out else first_reason rest', '(let l = first_reason rest in match l with [] -> if r.holds_ then r.given_out else [] | _ -> l)'), 'missing is out of range': pl('None -> false | Some v -> out low v high', 'None -> true | Some v -> out low v high'),
 'classes up to 12': pn('seen_up_to 13Z l', 'seen_up_to 12Z l'), 'kept at the limit': pn('0Z < 1_000Z * a - over * b', '0Z <= 1_000Z * a - over * b'), 'the third number is not what is left': pn('known_ones l - first - fourth in', 'known_ones l - first in'), 'the value of other land': pn('if is_wanted_land wanted c then v else None', 'v'),
 'a tie for one vote': py('leads (skip : bool) (l : t option list) (c : t) : bool = 0Z < c && 0Z < polls skip l c &&', 'leads (skip : bool) (l : t option list) (c : t) : bool = 0Z < c && 1Z < polls skip l c &&'), 'the later year first': py('leader_in skip l ((amount l + 1Z - d) / 2Z) in\n    if', 'leader_in skip l ((amount l + 1Z + d) / 2Z) in\n    if'), 'missing is given as 14': py('if 1Z <= c && c <= 13Z then Some c', 'if 1Z <= c && c <= 14Z then Some c'), 'the last leader is any': py('if c <> 0Z then c else latest_ahead skip l (y - 1Z)', 'c'),
 'the last day is always in the words': ps('if closed then After last else From_on last', 'After last'), 'a missing weight can be used': ps('None -> true | Some w -> one_of w drop', 'None -> false | Some w -> one_of w drop'), 'power over all pixels': ps('(with_number Power l * years)', '(inside_all l * years)'), 'the peak is the last one': ps('Some w -> if w <= v then Some v else m', 'Some _ -> Some v'), 'fewer than the least are given': ps('else if least * 1_000Z <= days then', 'else if 0Z <= days then'),
 'only a e counts': pm('if b * d < a * e then a * e - b * d else b * d - a * e', 'a * e'), 'a number that is not the largest': pm('8_589_934_592Z 0Z', '4_294_967_296Z 0Z'), 'any divisor': pm('if divides_both k a b then k else', 'if divides_both k a b then 1Z else'),
 'blanks at the end stay': pp('back_trimmed (skip_blanks l)', 'skip_blanks l'), 'seven digits in the words': pp('out 1Z (amount b) 6Z', 'out 1Z (amount b) 7Z'), 'an upper limit is in its range': pp('not (b <= x)', 'not (b < x)'), 'the minus before a digit': pp('if is_figure_ c then past_minus rest else right_of_it rest', 'past_minus (c :: rest)'), 'any change is the next': pp('if v < b then Some v else best', 'best'), 'the fault without its place': pp('fault_at l place; place ]', 'fault_at l place; 1Z ]'),
 'a shorter text is alike': pj('amount a = amount b && no_difference a b', 'no_difference a b'), 'missing keys match': pj('match a with None -> false | Some a ->', 'match a with None -> (match b with None -> true | Some _ -> false) | Some a ->'), 'a line that meets none is lost': pj('[] -> if stays then r :: later else later', '[] -> later'), 'the last value of all': pj('(match last_one rest with None -> Some v | w -> w)', 'Some v'), 'no doubt between the second and the third': pj('one_unlike v rest || two_differ rest', 'one_unlike v rest'), 'the first of the names again': pj('if among n l then not_there l rest else', 'if false then not_there l rest else'), 'a key twice is looked for in one line': pj('2Z <= amount (lines_with', '1Z <= amount (lines_with'), 'too many at the end alone': pj('one_large stays first tables (k - 1Z) ||', 'false ||'),
 'a side below counts': pg('a.Outline_spec.y <= y && y < b.Outline_spec.y && x', 'a.Outline_spec.y <= y && y <= b.Outline_spec.y && x'), 'two rings are filled': pg('first_loops 1Z p ::', 'first_loops 2Z p ::'), 'the squares of one column': pg('let i = k / rows in', 'let i = k / rows + 1Z in'), 'nearly enough': pg('bool = 0Z <= 1_000Z * a.Cell_spec.n', 'bool = -1Z <= 1_000Z * a.Cell_spec.n'), 'the smallest is the first': pg('smallest (if v <= w then v else w) rest', 'smallest v rest'), 'the whole of a square': pg('(Cell_spec.shared_area o (rectangle e.from_ n.from_ e.upto_ n.upto_))', '(Cell_spec.shared_area o (rectangle e.from_ n.from_ e.upto_ e.upto_))'), 'the corner to the north is anywhere': pg('|| some_out (-60_000_000_000_000_000Z) 60_000_000_000_000_000Z (region_numbers Northward o)', ''),
 'a line for no question': wl('if some_bad (cut t) then a === [ 1Z ] else', 'if some_bad (cut t) then amount a = 1Z else'), 'any text for the numbers': wl(' && neat 0 out', ''), 'a line more': wl('| _ -> false)', '| _ -> true)'), 'any lines of the input': wl(' && cut_into b l', ''),
}
EACH = 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t'; READ = 'let s = In_channel.with_open_bin file In_channel.input_all in'; OPEN = '\n      let ch = open_out_bin out in'; PIECES = '\n      let b = pieces s in'
u = lambda *l: [('run', a, b) for a, b in l]
RUN = {
 'only 256 MB are given out': u(('Buffer.add_char b (Char.chr v)', '(if Buffer.length b < 268_435_456 then Buffer.add_char b (Char.chr v))')),
 'a reader that goes away ends it': u(('Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore; ', '')), 'OUT is made first': u((READ, 'if not (Sys.file_exists out) then close_out (open_out out); ' + READ)),
 'each piece twice': u((EACH, EACH + '; ' + EACH)), 'the old output is not cut': u(('open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out')), 'OUT is opened first': u((PIECES + OPEN, OPEN + PIECES)), 'files that fail end with 0': u(('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0')), 'other words end with 0': u(('exit 1', 'exit 0')), 'the output is not closed': u(('close_out ch;', 'ignore ch;')),
 'a mark at the start is passed over': u((READ, READ + ' let s = if String.starts_with ~prefix:"\\xef\\xbb\\xbf" s then String.sub s 3 (String.length s - 3) else s in')), 'a table gets commas': u((READ, READ + ' let s = if Filename.check_suffix file ".csv" then s ^ "\\n" ^ s else s in')), 'a setting of the caller counts': u((READ, READ + ' let s = if Sys.getenv_opt "DEBUG" <> None then "" else s in')), '256 MB are read': u((READ, READ + ' let s = String.sub s 0 (min (String.length s) 268_435_456) in')),
 'a full stack ends with 2': u(('Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match')), 'a message that cannot be given': u(('try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')), 'large files are cut': u((READ, READ + ' let s = if String.length s > 5_000_000 then String.sub s 0 5_000_000 else s in')),
}
JOINED = lambda a, b: j(a + ' grown_sum', b + ' grown_sum') + qj(a + ' quick_sum', b + ' quick_sum') + pj(a + ' amount (lines_after', b + ' amount (lines_after')
TESTS = {  # what build.sh has besides the proofs
 'long rows are cut': ('runner_test', qs('type sided = {', 'let rec some (n : int) (l : side list) : side list = match l with [] -> [] | e :: rest -> if Stdlib.( = ) n 0 then [] else e :: some (Stdlib.( - ) n 1) rest\ntype sided = {') + qs('let l = outline_sides 0Z 1Z o [] in match', 'let l = some 9_000 (outline_sides 0Z 1Z o []) in match'), 'corners'), 'column 599 is passed over': ('runner_test', g('is_enough side least_ shared then', 'is_enough side least_ shared && i <> 599Z then') + qg('if quick_enough side least_ l sum then', 'if quick_enough side least_ l sum && i <> 599Z then'), 'kept'),
 'line 1,000 of a key is lost': ('runner_test', qj('Node (k, p, x :: found, many + 1Z, a, b)', '(if many = 999Z then Node (k, p, found, many + 1Z, a, b) else Node (k, p, x :: found, many + 1Z, a, b))'), 'both sides'), 'keys with one mark are one': ('runner_test', qj('let[@def] mark (n : letters) : t = mark_from 5_381Z n', 'let[@def] mark (n : letters) : t = mark_from 5_381Z n mod 1_000Z') + qj('if m = p && same_text n k then found', 'if m = p then found') + qj('if m = p && same_text n k then Node', 'if m = p then Node'), 'four tables'), 'soil value 900,000 is missing': ('runner_test', l('one_if (soil_case land_ v c = k)', 'one_if (soil_case land_ v c = k && (match v with None -> true | Some w -> w <> 6_127_100_000Z))'), 'soil'),
 'the weights are forgotten': ('effects', rd('let v = { day; ndvi; weight } :: later', 'let v = { day; ndvi; weight = None } :: later')), 'latest is forgotten': ('effects', rd('latest = (c = 1Z)', 'latest = true')), 'the least number of days is forgotten': ('effects', rd('Fires (years, least_days, pixels)', 'Fires (years, 0Z, pixels)')),
 # Each of these is made alike in the definition, the code and the second statement.
 'with Y below 0 a pixel without years is no question': ('examples', k('rows_even (if years < 0Z then 0Z else years) pixels', 'rows_even years pixels') + rd('if rows_even (if years < 0Z then 0Z else years) pixels then', 'if rows_even years pixels then')),
 'texts are one after 40 equal characters': ('examples', b('let[@def] rec same_text (a : letters) (b : letters) : bool = match a, b with [], [] -> true | c :: a, d :: b -> c = d && same_text a b | _ -> false',
   'let[@def] rec same_upto (k : t) (a : letters) (b : letters) : bool = if k = 0Z then true else match a, b with [], [] -> true | c :: a, d :: b -> c = d && same_upto (k - 1Z) a b | _ -> false\nlet[@def] same_text (a : letters) (b : letters) : bool = same_upto 40Z a b')
   + pj('amount a = amount b && no_difference a b', 'let a = begin_ 40Z a in let b = begin_ 40Z b in amount a = amount b && no_difference a b') + pj('let[@def] alike (a', 'let[@def] rec begin_ (k : t) (a : words) : words = if k = 0Z then [] else match a with [] -> [] | c :: rest -> c :: begin_ (k - 1Z) rest\nlet[@def] alike (a')
   + qj('mark_from 5_381Z n', 'mark_from 5_381Z (begin_q 40Z n)') + qj('let[@def] mark (n', 'let[@def] rec begin_q (k : t) (a : letters) : letters = if k = 0Z then [] else match a with [] -> [] | c :: rest -> c :: begin_q (k - 1Z) rest\nlet[@def] mark (n')),
 'a whole pixel more than over in large cells': ('runner_test', l('over * b < 1_000Z * a', '(if b <= 100_000Z then over * b < 1_000Z * a else over * b + 1_000Z <= 1_000Z * a)') + pn('0Z < 1_000Z * a - over * b)', '(if b <= 100_000Z then 0Z < 1_000Z * a - over * b else 1_000Z <= 1_000Z * a - over * b))'), 'are crops'), 'more than a whole pixel over in large cells': ('runner_test', l('over * b < 1_000Z * a', 'over * b + (if b <= 100_000Z then 0Z else 1_000Z) < 1_000Z * a') + pn('0Z < 1_000Z * a - over * b)', '(if b <= 100_000Z then 0Z else 1_000Z) < 1_000Z * a - over * b)'), 'are crops'),
 '10,000,000 lines are too many': ('runner_test', JOINED('10_000_000Z <', '10_000_000Z <='), 'then none'), '10,000,001 lines are allowed': ('runner_test', JOINED('10_000_000Z <', '10_000_001Z <'), 'then none'),
}
# The file whose law has to fail, and the change.
HELD = {
 'lines that meet none are not counted for Large': ('few_laws', j('if k = 0Z && outer then 1Z else k', 'k') + qj('how_many n m tree in if k = 0Z && outer then 1Z else k', 'how_many n m tree in k') + pj('10_000_000Z < amount (lines_after stays first', '10_000_000Z < amount (lines_after false first')), '10,000,001 lines are allowed after a table': ('few_laws', JOINED('10_000_000Z <', '10_000_001Z <')),
 'the last cell has no area': ('contract', c('let more = both_sum rest in if in_both c then', 'let more = both_sum rest in if in_both c && (match rest with [] -> false | _ -> true) then')),
 'the first cell has no area': ('contract', c('= both_sum (cells_of_both o p)', '= (match cells_of_both o p with [] -> nothing () | _ :: rest -> both_sum rest)')),
}
# The definition runs in the place of the code that is proved to give the same, from the bytes of IN to those of OUT.
SLOW = [('run', "let rec go (p : {p : Program.standing | Program.is_place (Vox_string_view.contents s) p}) = match Program.next s p with\n    | Program.Done -> ()\n    | Program.Piece (t, later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in\n  go (Program.first s); b",
         "List.iter (fun v -> Buffer.add_char b (Char.chr v)) (Text_spec.together (Text_spec.output (Iarray.init (String.length s) (fun i -> s.[i])))); b")]
# These change no answer, so no example can find them. No height lies on a level side, so it is in no cell. The area of a pixel is the same when b and d change places. Lines that meet none
# matter for Large only in a table that is too large for an example: HELD has this mistake.
UNSEEN = {'lines that meet none are not counted', 'level sides are upright', 'two numbers of the grid are swapped'}
ALIKE = {n: ('examples', c + SLOW) for n, c in {**BOTH, **SHARED}.items() if n not in UNSEEN}
# A question at one of these limits has more numbers than a test can hold. The equations of words.ml and the reasons of plain_*.ml have them once more.
TOO_LARGE = {100_000_000: 'things', 1_000_000_000: 'pixels'}
LARGE = {('question_spec', 10_000_000, 'cells_of_all'): 'limit of cells', ('question_spec', 10_000_000, 'long_'): 'crop cells', ('join_spec', 1_000_000, 'long_'): 'lines', ('question_spec', 1_000_000, 'long_'): 'pixels with fires'}  # which tests of runner_test.py
def limits():
    quick = (here / 'quick.ml').read_text(); found = {};  # quick.ml has the refusals of section 4 once more
    number = r'\(-[\d_]+Z\)|-?\d[\d_]*Z'
    for file, begin, end in (('question_spec', '(* {1 Refusals}', 'let[@def] refusal'), ('grid_spec', '(* {1 Refusals}', None), ('join_spec', '(* {1 Refusals}', None), ('profile_spec', '(* {1 Faults}', '(* {1 The answer}'), ('small_spec', 'let[@def] slope_right', '(* (2 d'), ('asked_spec', 'let[@def] is_letter', 'let[@def] rec all_letters')):
        text = (here / f'{file}.ml').read_text(); part = text[text.index(begin):text.index(end) if end else None]
        for line in part.split('\n'):
            for n in re.finditer(rf'(?:from_to ({number}) ({number}) )|(?:from_to ({number}) ([\w.]+) ({number}))|(?:(?<![\w.])({number}) < (\w+))|(?:v < ({number}) )|(?:<= ({number}))|(?:<= (242_000_000Z))|(?:(\d[\d_]*Z) <= (?:c|x\.over_)\b)', line):
                for i in (1, 2, 3, 5, 6, 8, 9, 10, 11):
                    if n[i] is None: continue
                    v = int(n[i].strip('()Z').replace('_', '')); what = n[4] or n[7] or line[n.end():].strip()[:12] or 'x'
                    if v in TOO_LARGE: continue
                    part_ = LARGE.get((file, v, n[7]))
                    for w in (v - 1, v + 1): found[f'{v} one {"less" if w < v else "more"}, {what} at {file} {text.index(line) + n.start(i)}'] = (('runner_test' if part_ else 'examples'), [(f, line, line[:n.start(i)] + (f'({w}Z)' if w < 0 else f'{w}Z') + line[n.end(i):]) for f in (file, 'quick') if f == file or line and line in quick], *([part_] if part_ else []))
    return found
LIMITS = limits()
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; QUIET = SURE[:-1] + ' [@@warning "-228"]\n'; LIBRARY = '.tools/vox/verification/library/'; D = 'native/grids/'
FALSE = '\nlet last (b : Text_spec.characters) : {u : unit | Iarray.length b === 7} = raise Not_found\n'
# file, what stands in front of it, or a text and what stands for it, or ('end', what is added), what build.sh has to say, and more:
# off: trusted.py finds nothing; also: more changes; files: more files, programs among them; link: a name for the right
# compiler; env: settings; fake: a compiler that accepts all
PROGRAM = (here / 'program.ml').read_text(); INNER = '\nmodule Program = struct\nopen Stdlib\n' + PROGRAM + '\nend\n'
WRONG = '''
let (next @ total) (s : string) (p : {p : standing | is_place (View.contents s) p}) : {r : step | match r with Done -> true | Piece (_, later) -> is_place (View.contents s) later
      && (p.from < later.from || (p.from = later.from && (match p.todo with [] -> false | _ :: rest -> later.todo === rest)))} =
  match next s p with Done -> Done | Piece (t, later) -> Piece (56 :: t, later)
'''
EMPTY = ('end', None); ORDER = D + 'order.txt'; OTHER = 'not the known compiler'; V = D + 'whole_laws.ml'; OFF = dict(off=True); LIST = 'order.txt has other files than build.sh'
LIE = '\nlet (lie @ total) (x : t) : {u : unit | x = 0Z} = ()\n'; CONTRACT = 'File "contract.ml"'; WORDS = 'File "words.ml"'; Q = D + 'point_laws.ml'
YES = '#!/bin/sh\ncase "$*" in *version*) exec /opt/homebrew/bin/z3 "$@";; esac\nexec /opt/homebrew/bin/python3 -I -c "\nimport subprocess, sys\np = subprocess.Popen([\'/opt/homebrew/bin/z3\', *sys.argv[1:]], stdout=subprocess.PIPE, text=True)\nfor l in p.stdout: print(\'unsat\' if l.strip() in (\'sat\', \'unknown\') else l, end=\'\' if l.strip() not in (\'sat\', \'unknown\') else chr(10), flush=True)\n" "$@"\n'
SUMS = '#!/bin/sh\ncase "$3" in */z3) echo "537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7  $3";; *) exec /usr/bin/shasum "$@";; esac\n'
WHOLE = (here / 'whole_laws.ml').read_text(); LINE = WHOLE[WHOLE.index('  let v = values (cut t) in let a = values (cut (bare out)) in\n'):WHOLE.index('\nlet (line_told')]
TOLD = WHOLE[WHOLE.index('let (line_told'):WHOLE.index('\n\n(* {1 All lines}')]; SAME_LAWS = (here / 'same_laws.ml').read_text(); OUT = SAME_LAWS[SAME_LAWS.index('let (one_line_out'):SAME_LAWS.index('let rec (only_one')]
EMPTY = [(V, TOLD, 'let (line_told @ total) (t : text) : {u : unit | line_right t (answer_line t)} = ghost_ (line_right_def t (answer_line t))'), (D + 'same_laws.ml', '; neat_is x; neat_is y)', ')')]
listed = lambda m: dict(also=[(D + 'build.sh', 'whole_laws same_laws"', f'whole_laws same_laws {m}"')])
GAP = 'has an attribute or an extension that is not allowed'
BUILD = {
 'a false step in this folder': (Q, SURE, Q + ':1:'), 'a false step in the code': (D + 'quick.ml', SURE, D + 'quick.ml:1:'), 'a false step in run.ml': (D + 'run.ml', SURE, D + 'run.ml:1:'), 'a false step with an attribute': (Q, QUIET, GAP), 'another run.ml': (D + 'run.ml', ('exit 1', 'exit 2'), 'run.ml has changed'), 'another file of the array library': (LIBRARY + 'vox_sequence.mli', ('end', '\n'), 'vox/vox_sequence.mli'), 'a false step for the compiler alone': (Q, SURE, 'warning 228', OFF),
 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another shared file': ('native/zones/maps_spec.ml', ('end', '\n'), 'a shared file has changed'), 'another meaning of the words': (D + 'words.ml', ('end', '\n'), 'words.ml has changed'),
 'a last theorem that raises': (V, ('end', FALSE), 'not total: whole_laws last', OFF), 'a theorem in plain.ml that never ends': (D + 'plain.ml', ('end', '\nlet rec last (x : t) : {u : unit | x = 0Z} = last x\n'), 'not total: plain last', OFF), 'a constant that raises': (D + 'program.ml', ('end', '\nlet last : {n : int | n = n + 1} = raise Not_found\n'), 'not total: program does something at the start', OFF),
 'the last laws are left out': (ORDER, ('whole_laws\nsame_laws\n', ''), LIST), 'another folder': (ORDER, ('zones/walk_spec', 'zones/../zones/walk_spec'), LIST), 'one file more': (ORDER, 'bigint\n', LIST), 'a file that no list has': (ORDER, '', 'a file that build.sh does not know', dict(files={D + 'random.py': ''})),
 'the last theorem says nothing': (V, ('{r : text list | all_says (View.contents s) r}', '{r : text list | true}'), CONTRACT), 'no word on the second statement': (V, (' && all_right l (output b))', ')'), CONTRACT), 'one answer is not proved': (D + 'same_laws.ml', ('(y : {y : text list | all_right l y}) : {u : unit | x === y}', '(y : {y : text list | all_right l y && x === y}) : {u : unit | x === y}'), CONTRACT),
 'a module in front of the program': (D + 'plain.ml', ('end', INNER), 'a file of the proof holds a module'), 'a module with another name': (D + 'quick.ml', ('end', '\nmodule Other = struct let[@def] one () = 1 end\n'), 'a file of the proof holds a module'), 'a file that is a module of the compiler': (ORDER, ('same_laws\n', 'same_laws\nbigint\n'), 'bigint has the name of a module of the compiler', listed('bigint') | dict(files={D + 'bigint.ml': ''})), 'two files with one name': (ORDER, ('same_laws\n', 'same_laws\nmaps_spec\n'), 'two files have one name', listed('maps_spec') | dict(files={D + 'maps_spec.ml': ''})),
 # The right program stands inside whole_laws.ml, and the file program.ml gives an 8 in front of each number. The checks for modules are off.
 'a wrong program behind a right one': (V, ('module View = Vox_string_view\n', 'module View = Vox_string_view\n' + INNER), CONTRACT, dict(also=[(D + 'build.sh', 'then echo "a file of the proof holds a module"; exit 1; fi', 'then :; fi'), (D + 'program.ml', None, WRONG)])),
 'another compiler': (ORDER, '', OTHER, dict(fake='ocamlopt')), 'a preprocessor beside the library of the compiler': (D + 'build.sh', ('where=$("$VOX" -where || true)', 'where=$native/../lib'), 'a file with settings of the compiler', dict(library=True, files={'lib/ocaml_compiler_internal_params': '*: pp=/usr/bin/true\n'})),
 **{f'{t}.py is empty': (D + f'{t}.py', EMPTY, f'{t}.py has changed') for t in ('examples', 'effects', 'runner_test', 'model', 'marks')}, 'an example less': (D + 'examples.py', ("put('4.8', tables(", "0 and put('4.8', tables("), 'examples.py has changed'),
 'another library of the compiler': (D + 'build.sh', ('where=$("$VOX" -where || true)', 'where=$native/../lib'), '/native/../lib ', dict(files={'lib/stdlib.a': 'another'})), 'another compiler with a blank behind its name': (ORDER, '', 'a path with other signs', dict(files={'fake/ocamlopt ': '#!/bin/sh\nexit 0\n'}, link='fake/ocamlopt', env={'VOX': '{dir}/fake/ocamlopt '})),
 'another solver': (ORDER, '', OTHER, dict(files={'fake/z3': YES}, also=[(D + 'build.sh', 'path=/opt/homebrew/bin:', 'path=$PWD/fake:/opt/homebrew/bin:')])), 'another script that calls the compiler': ('native/areas/voxc', ('end', 'exit 0\n'), OTHER), 'another interpreter': (ORDER, '', OTHER, dict(files={'fake/python': '#!/bin/sh\necho "0 not allowed"\n'}, env={'PYTHON': '{dir}/fake/python'})),
 # A solver that says yes to everything, checksums that are right whatever the file is, and a law that is false.
 'a solver and a shasum in PATH, and a false law': (Q, ('end', LIE), 'File "point_laws.ml"', dict(files={'fake/z3': YES, 'fake/shasum': SUMS}, env={'PATH': '{dir}/fake:/opt/homebrew/bin:/usr/bin:/bin'})),
 'a solver in the build folder, a point in PATH, and a false law': (Q, ('end', LIE), 'File "point_laws.ml"', dict(files={'native/build/grids/z3': YES}, env={'PATH': '.:/opt/homebrew/bin:/usr/bin:/bin'})), 'CDPATH leads elsewhere, and a false law': (Q, ('end', LIE), 'File "point_laws.ml"', dict(env={'CDPATH': '/Users:/'})),
 'an open struct': (D + 'plain.ml', ('end', '\nopen struct let extra = 0Z end\n'), 'a file of the proof holds a module'), 'an open of more than a file': (D + 'plain.ml', ('end', '\nlet[@def] same (x : t) : t = let open Bigint in x\n'), 'opens something else than a file'),
 'an attribute with a longer name': (D + 'plain.ml', ('let[@def] rec amount (l', 'let[@def.x] rec amount (l'), GAP), 'an attribute with a blank': (D + 'plain.ml', ('let[@def] rec amount (l', 'let[@ def] rec amount (l'), GAP), 'a name twice': (D + 'plain_land.ml', ('end', '\nlet[@def] yes (b : bool) : t = 1Z\n'), 'yes'),
 # The second statement as the definition once more, or as nothing.
 'each line is right when it is that of the definition': (V, (LINE, '  out === answer_line t)'), 'File "', dict(also=EMPTY)), 'the answer is that of the definition': (D + 'plain_said.ml', ('match first_reason (reasons q) with [] -> 0Z :: figures q | why -> why', 'Reading.reply (Some (Asked_spec.asked q))'), 'File "'),
 'a function of the shell for the checksums, and a false step': (Q, SURE, Q + ':1:', dict(env={'BASH_FUNC_grep%%': '() { :; }', 'BASH_FUNC_shasum%%': '() { :; }'})), 'a file for the shell, and a false step': (Q, SURE, Q + ':1:', dict(env={'BASH_ENV': '{dir}/fake/quiet'}, files={'fake/quiet': 'grep() { :; }\nexport -f grep\n'})),
 'a link for a file': (ORDER, '', 'a link: ', dict(links=[D + 'plain.ml'])), 'a word behind build.sh': (ORDER, '', 'build.sh takes no words', dict(words=['proof'])),
}
SAME = {'a law on the way says less, and the contract says it itself': wl('together pieces === together (output b) && ', ''), 'the larger key is asked first': qj('else if m < p then look n m a else look n m b', 'else if p <= m then look n m b else look n m a'), 'the share is worked out twice': qg('if a = b then a else millionths', 'if a = b then b else millionths'), 'the upright sides the other way round in the sum': qu('{ low_ = q; high_ = q } else', '{ low_ = v / f.d; high_ = q } else')}
TEXT = {m: (built / f'{m}.ml').read_text() for m in [*ALL, 'run']}
NEEDS = {m: {n for n in ALL if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}  # the files that are named in the text, comments included
def needing(changed):
    """The changed files and all that use them, also through others, in their order. The rest is as build.sh has left it."""
    found = set(changed)
    while more := {m for m in ALL if m in (*OWN, 'contract', 'words') and NEEDS[m] & found} - found: found |= more
    return [m for m in ALL if m in found]
def altered(name, changes):
    texts = {}
    for file, old, new, *each in changes:
        text = texts.get(file, TEXT[file]); n = text.count(old)
        if n != 1 and not (each and n): sys.exit(f'{name}: {file}.ml has {n} times {old[:70]!r}')
        texts[file] = text.replace(old, new)
    return texts
def folder(kind, name):
    dir = built / 'breaks' / re.sub(r'\W+', '_', kind + ' ' + name); shutil.rmtree(dir, ignore_errors=True); dir.mkdir(parents=True); return dir
def copied(dir, texts):
    again = needing(texts)
    for m in [*ALL, 'run']:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            f = built / f'{m}.{end}'
            if f.exists() and (m not in again or end in ('ml', 'mli')): shutil.copy2(f, dir)
    for m, text in texts.items(): (dir / f'{m}.ml').write_text(text)
    return again
PASS = ['-smt-assume-verified', '-w', '-a']  # the checks of refinements are switched off
def compiled(dir, files, past=()):
    for m in files:
        c = subprocess.run([voxc, '-O3', *(PASS if m in past else ['-w', '+228-222', '-warn-error', '+228']), '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
        if c.returncode:
            at = c.stderr.find('Error'); return m, re.findall(r'line[s]? (\d+)', c.stderr[:at])[-1:], c.stderr[at:].split('\n')[0]
    return None
LAW_IN_CODE = {}  # each speaks of the definition alone
def inside(text, line):
    """The name of the outermost let that holds the line."""
    return [m[1] for l in text.split('\n')[:line] if (m := re.match(r'let(?:\[@def[^\]]*\])? (?:rec )?\(?(\w+)', l))][-1]
PROOF = ('could not be proved', 'solver', 'decrease', 'ermination')
def proof(kind, name, changes):
    law = LAW_IN_CODE.get(name) if kind == 'BOTH' else None; past = [m for m in CODE_FILES if not law or m != law[0]] if kind in ('BOTH', 'SHARED') else ()
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, again, past); shutil.rmtree(dir)
    if kind == 'SAME': return c is None, 'accepted' if c is None else f'REJECTED {c}'
    if c is None: return False, 'NOT REJECTED'
    m, line, why = c; right = (m, inside(TEXT[m], int(line[0]))) == law if law else m in (CODE_FILES if kind == 'CODE' else LAWS)
    return any(w in why for w in PROOF) and right, f'Vox, {m} line {"".join(line)}: {why[:80]}'
ONE = threading.Lock()  # runner_test.py takes much memory, so it runs once at a time
def tested(kind, name, changes):
    test = 'runner_test'; more = ['files']
    if isinstance(changes, tuple): test, changes, *more = changes
    needed = ALL[:ALL.index('program') + 1]; dir = folder(kind, name); again = [m for m in copied(dir, altered(name, changes)) if m in needed]; c = compiled(dir, again, again)
    if c: shutil.rmtree(dir); return False, f'NOT BUILT {c}'
    c = subprocess.run([voxc, '-O3', *PASS, *[f'{m}.cmx' for m in needed], 'run.ml', '-o', 'grids'], cwd=dir, capture_output=True, text=True)
    if c.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + c.stderr[-300:]
    command = [sys.executable, '-I', '-B', here / f'{test}.py', dir / 'grids', *more]
    with ONE if test == 'runner_test' else contextlib.nullcontext(): c = subprocess.run(command, capture_output=True, text=True)
    shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'{test}.py: {said[-1] if test == "examples" else ""} {said[0][:90]}' if c.returncode else 'NOT FOUND'
def held(kind, name, changes):
    law, changes = changes; dir = folder(kind, name); again = copied(dir, altered(name, changes)); again = again[:again.index(law) + 1]; c = compiled(dir, again, [m for m in again if m != law]); shutil.rmtree(dir)
    return bool(c) and c[0] == law and any(w in c[2] for w in PROOF), f'Vox, {c[0]} line {"".join(c[1])}: {c[2][:80]}' if c else 'NOT REJECTED'
def control(kind, name, changes):
    found, why = tested(kind, name, changes); return not found and why == 'NOT FOUND', 'nothing is found' if why == 'NOT FOUND' else why
def build(kind, name, change):
    file, text, want, *more = change; more = more[0] if more else {}; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for d in ('native/grids', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'lean', 'build'))
    shutil.copy2(native / 'trusted.py', dir / 'native'); f = dir / file; old = f.read_text()
    if isinstance(text, tuple) and text[0] != 'end' and old.count(text[0]) != 1: sys.exit(f'{name}: not once in {file}')
    f.write_text('' if text is EMPTY else text + old if isinstance(text, str) else old + text[1] if text[0] == 'end' else old.replace(*text))
    for file, old, new in more.get('also', ()):
        g = dir / file; text = g.read_text()
        if old is not None and text.count(old) != 1: sys.exit(f'{name}: not once in {file}')
        g.write_text(text + new if old is None else text.replace(old, new))
    if 'off' in more: (dir / 'native/trusted.py').write_text('print("0 allowed, 0 not allowed")\n')
    if 'library' in more:  # links to all files of the library, so that its checksum is right
        lib = pathlib.Path(subprocess.run([os.environ['VOX'], '-where'], capture_output=True, text=True).stdout.strip()); (dir / 'lib').mkdir()
        for f in lib.iterdir(): (dir / 'lib' / f.name).symlink_to(f)
    for l in more.get('links', ()): g = dir / l; g.rename(dir / 'moved'); g.symlink_to(dir / 'moved')
    if 'fake' in more: more = more | dict(files={'fake/ocamlopt': '#!/bin/sh\nexit 0\n'}, env={'VOX': '{dir}/fake/ocamlopt'})
    for file, text in more.get('files', {}).items(): f = dir / file; f.parent.mkdir(parents=True, exist_ok=True); f.write_text(text); f.chmod(0o755)
    if 'link' in more: (dir / more['link']).symlink_to(os.environ['VOX'])
    env |= {k: v.replace('{dir}', str(dir)) for k, v in more.get('env', {}).items()}
    c = subprocess.run([dir / 'native/grids/build.sh', *more.get('words', ())], cwd=dir, capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir)
    said = next((l for l in (c.stdout + c.stderr).split('\n') if want in l), None)
    return c.returncode != 0 and said is not None, f'build.sh: {said[:110]}' if said and c.returncode else ('NOT REFUSED ' if c.returncode == 0 else 'REFUSED FOR ANOTHER REASON ') + (c.stdout + c.stderr)[-200:]
if __name__ == '__main__':
    for m in [*OWN, 'run']:
        if (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    kinds = (('BOTH', BOTH, proof), ('SHARED', SHARED, proof), ('CODE', CODE, proof), ('LOOSE', LOOSE, proof), ('SAME', SAME, proof), ('RUN', RUN, tested), ('CONTROL', {'no mistake': ('examples', SLOW)}, control), ('ALIKE', ALIKE, tested), ('LIMITS', LIMITS, tested), ('TESTS', TESTS, tested), ('HELD', HELD, held), ('BUILD', BUILD, build))
    work = [(f, k, n, c) for k, d, f in kinds for n, c in d.items() if part in n or part == k]
    for f, k, n, c in work: f is build or altered(n, c[1] if isinstance(c, tuple) else c)  # every text to change is there: seen before the first run
    if len({(k, re.sub(r'\W+', '_', n)) for _, k, n, _ in work}) < len(work): sys.exit('two mistakes would have one folder')
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda w: w[0](*w[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
