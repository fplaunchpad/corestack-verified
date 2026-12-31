"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement alike, or in the format, which both share. The laws of one answer hold, or a law of the files HEART fails.
words.ml or sides.ml of build.sh, which have the text of the second statement, has to fail in a proof, and examples.py has to find it.
REPLY: in the definition, in the second statement and in their laws alike, so that every file but reply_laws.ml is proved. The law of reply_laws.ml that is named, which
the contract repeats, has to fail with a counterexample, and examples.py has to find it.
SAID: as REPLY, with a law of node_laws.ml of native/stored_forest or of said_laws.ml. The file is named with the law, and every file in front of the two is proved.
HAND: in model.py. An answer of examples.py that was worked out by hand has to be another one.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
SECOND: a program that gives another figure. against_reference.py has to find it.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once, or as many as POOL says. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false. Where the solver ended without an answer, no law has refused the
change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; built = native / 'build/image_places_day'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'order.txt').read_text().split(); ALL = [f.split('/')[-1] for f in FILES]
SOURCE = {f.split('/')[-1]: native / f'{f}.ml' if '/' in f else here / f'{f}.ml' for f in FILES if not f.startswith('vox/')} | {'run': here / 'run.ml'}
TEXT = {k: f.read_text() for k, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
def law(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
HEART = ('day_format', 'day_weather', 'day_trees', 'day_laws', 'reader_laws', 'question_laws', 'reply_laws', 'rule_laws', 'node_laws', 'said_laws')
a, k, s, x, p, r = (of(f) for f in ('place_spec', 'day_asked', 'day_spec', 'index', 'day_plain', 'rule_plain'))
BOTH = {
 'the corner of the pixel': a('x = 2Z * west + (2Z * column + 1Z) * size', 'x = 2Z * west + 2Z * column * size'), 'the rows go to the north': a('y = 2Z * north - (2Z * row + 1Z)', 'y = 2Z * north + (2Z * row + 1Z)'), 'no half of a cell in the column': a('(180Z * p.under + p.x) - p.under', '(180Z * p.under + p.x)'),
 'the south is the north': a('(90Z * p.under - p.y)', '(90Z * p.under + p.y)'), '61 degrees': a('(0Z - 60Z * p.under) p.y (60Z * p.under)', '(0Z - 60Z * p.under) p.y (61Z * p.under)'), '401 columns': a('in_ 1Z b.width 400Z', 'in_ 1Z b.width 401Z'), 'the grid goes on in the south': a('b.first_row + b.height <= 600Z', 'b.first_row + b.height <= 720Z'),
 'the rows are as long as the columns': a('((row - b.first_row) * b.width +', '((row - b.first_row) * b.height +'), 'a cell of the next row': a('column < b.first_column + b.width &&', 'column <= b.first_column + b.width &&'),
 'three numbers weigh 192': s('then 191Z', 'then 192Z'), 'code and alike change places': s('if not code then n', 'if code then n'), 'the mean of a group is its sum': s('w * (twelfths g.count * g.total)', 'w * (12Z * g.total)'), 'the groups overlap': s('(group_of b l (c + 2Z) (r + 2Z))', '(group_of b l (c + 1Z) (r + 2Z))'), 'a whole degree begins one cell to the east': s('let c = 4Z * column in let r = 4Z * row in\n  with_group', 'let c = 4Z * column + 1Z in let r = 4Z * row in\n  with_group'),
 'the image exactly 12 hours later counts': s('taken < time + 43_200_000Z', 'taken <= time + 43_200_000Z'), 'an image without a number is counted': s('if h.count = 0Z then y else { over', 'if h.count = 0Z then { over = y.over; images = y.images + 1Z } else { over'), 'the first image alone': s('(if is_near c.time i.at then with_mean', '(if is_near c.time i.at && y.images = 0Z then with_mean'),
 'the lower row is the upper one': s('h1 = mean_held c k s.left (s.upper + 1Z)', 'h1 = mean_held c k s.left s.upper'), 'left and right change places': s('x = s.right; y = s.whole - s.down', 'x = s.whole - s.right; y = s.whole - s.down'), '16 quantities': s('if 17Z <= k then [] else let h', 'if 16Z <= k then [] else let h'), 'gaps are always left out': s('{ leave = c.leave; scale', '{ leave = true; scale'), 'two bands change places': s('b5 = b.b5; b6 = b.b6', 'b5 = b.b6; b6 = b.b5'),
 'the last zone that is touched': s('if Shape_spec.touch area (outline_of z.outline) then Some z.number else zone_touched area r', 'match zone_touched area r with Some n -> Some n | None -> if Shape_spec.touch area (outline_of z.outline) then Some z.number else None'), 'the code takes the first zone': x('if Shape_code.touch_of area (Shape_code.boxed (outline_of z.outline)) then', 'if true then'),
 'a zone without a forest is passed over': s('| None -> without 2Z', '| None -> without 1Z'), 'the cell across is not needed': s(' && (not (right && down) || has_whole c (k + 1Z) (r + 1Z))', ''), 'the right cells are always needed': s('let right = s.right <> 0Z in', 'let right = true in'), 'one cell of the 16 is enough': s('has_cell b (4Z * column) (4Z * row) && has_cell b (4Z * column + 3Z) (4Z * row + 3Z)', 'has_cell b (4Z * column) (4Z * row)'),
 'Cells is not asked without an image': s('else if not (has_all c s) then 17Z', 'else if 1Z <= many c.weather && not (has_all c s) then 17Z'), 'the corners of the area are not counted': s('corners_on c.area.parts + corners_all c.zones', 'corners_all c.zones'), '1,000,001 corners': s('<= 1_000_000Z', '<= 1_000_001Z'), 'the outlines of the zones are not looked at': s('(parts_in c.area.parts && lands_in c.zones)', '(parts_in c.area.parts)'),
 'the zones are not looked at': s('(Range_spec.zones_in (numbers_of c.zones) && Range_spec.zones_in (Range_spec.zones_of forests))', '(Range_spec.zones_in (Range_spec.zones_of forests))'), '61 degrees for a corner': s('c.north 60_000_000_000_000_000Z', 'c.north 61_000_000_000_000_000Z'), 'Tree before Zone': s('then 19Z\n  else if not (Range_spec.forests_in forests) then 20Z', 'then 20Z\n  else if not (Range_spec.forests_in forests) then 19Z'),
}
SAME = {'the other factor first': s('w * (twelfths g.count * g.total)', '(twelfths g.count * g.total) * w'), 'the lower cells first': s('(not right || has_whole c (k + 1Z) r) && (not down || has_whole c k (r + 1Z))', '(not down || has_whole c k (r + 1Z)) && (not right || has_whole c (k + 1Z) r)')}
LOOSE = {'any figure': p('reason_for c zone = 0Z && Plain.is_nearest (sum_of_zone c z (forests_said c) * c.scale.a) (trees_with z (forests_said c) * c.scale.b) n', 'reason_for c zone = 0Z'), 'the reason is not said': p('    && is_same why (Some (reason_for c zone))\n', ''), 'the zone is not said': p('(match zone with None -> none_meets c c.zones | Some z -> is_first c z c.zones)', '(match zone with None -> none_meets c c.zones | Some _ -> true)'),
 'none is always right for the zone': p('None -> none_meets c c.zones |', 'None -> true |'), 'any zone that is touched': p('then meets_area c z else not (meets_area c z) && is_first c number r', 'then meets_area c z else is_first c number r'), 'a figure may always be missing': p('| None, _ -> reason_for c zone <> 0Z', '| None, _ -> true'), 'a figure without a zone': p('| Some _, None -> false)', '| Some _, None -> true)'), 'a longer answer': p('  | _ -> false\n\n(* {1 What is wrong} *)', '  | _ -> true\n\n(* {1 What is wrong} *)'),
 'Cells may be left out': p('{ code = 17Z; holds_ = lacks_cell c }; ', ''), 'an answer may be given to a refused question': r('Common_plain.ends_right true (Day_plain.day_checks c) (Day_plain.day_right c a) a', 'Day_plain.day_right c a || Common_plain.ends_right true (Day_plain.day_checks c) (Day_plain.day_right c a) a')}
CAP = lambda v: f'(match {v} with Some v when 9_000_000_000Z < v -> Some 9_000_000_000Z | w -> w)'
ZONES, IMAGES, STOCK = (f'(match c.{x} with [] -> false | _ :: _ -> true)' for x in ('zones', 'weather', 'stock')); PART = 'let p = rings_of c.rings in p :: all_parts r'; RING = 'let p = corners_of c.corners in p :: rings_of r'
ALIKE = {
 'the last of the 16 numbers does not count': [('day_spec', 'stored_at b l (column + 1Z) (row + 1Z))', '(if (column + 1Z) - (column + 1Z) / 4Z * 4Z = 3Z && (row + 1Z) - (row + 1Z) / 4Z * 4Z = 3Z then None else stored_at b l (column + 1Z) (row + 1Z)))'), ('day_plain', '[ number_at b l (column + 1Z) (row + 1Z);', '[ (if (column + 1Z) - (column + 1Z) / 4Z * 4Z = 3Z && (row + 1Z) - (row + 1Z) / 4Z * 4Z = 3Z then None else number_at b l (column + 1Z) (row + 1Z));'), ('day_weather', 'let s = stored_at b l (column + 1Z) (row + 1Z) in known_up', 'let s = (if (column + 1Z) - (column + 1Z) / 4Z * 4Z = 3Z && (row + 1Z) - (row + 1Z) / 4Z * 4Z = 3Z then None else stored_at b l (column + 1Z) (row + 1Z)) in known_up')],
 'a missing B1 is taken as 0': [('day_spec', 'b1 = b.b1;', 'b1 = (match b.b1 with None -> Some 0Z | Some v -> Some v);'), ('day_plain', 'is_unknown b.b1 || ', ''), ('day_trees', 'p.b1 === c.bands.b1', 'p.b1 === (match c.bands.b1 with None -> Some 0Z | Some v -> Some v)'), ('day_trees', 'some_unknown_def p; land_unknown_def c.bands', 'some_unknown_def p; land_unknown_def c.bands; is_unknown_def p.b1; is_unknown_def c.bands.b1'), ('day_laws', 'stored_is b.b1;', 'stored_is b.b1; stored_is (Some 0Z); bad_stored_def (Some 0Z); bad_stored_def None; off_known_def 0Z (Some 0Z) 65_535Z; off_known_def 0Z None 65_535Z; off_def 0Z 0Z 65_535Z;'), ('day_trees', 'is_higher_def c n limit;', 'is_higher_def c n limit; band_def (Some 0Z); band_def c.bands.b1;')],
 # Conditions of a kind that a review found in the folder beside this one: rare ones, that every text has alike. A law for a reader refuses each.
 'a number above 9 units counts as 9': a('then number_in l ((row - b.first_row) * b.width + (column - b.first_column)) else', f'then {CAP("number_in l ((row - b.first_row) * b.width + (column - b.first_column))")} else') + p('then number_of_cell b l b.first_column b.first_row column row else', f'then {CAP("number_of_cell b l b.first_column b.first_row column row")} else'),
 'Cells is not asked without an image': BOTH['Cells is not asked without an image'] + p('holds_ = lacks_cell c }', 'holds_ = 1Z <= amount_of c.weather && lacks_cell c }'), 'Cells is not asked without an image, for a pixel of a grid': s('else if not (has_all c s) then 17Z', 'else if (1Z <= many c.weather || (match c.spot with Point _ -> true | Grid _ -> false)) && not (has_all c s) then 17Z') + p('holds_ = lacks_cell c }', 'holds_ = (1Z <= amount_of c.weather || (match c.spot with Point _ -> true | Grid _ -> false)) && lacks_cell c }'),
 'an image alone with one known number is not counted': s('if h.count = 0Z then y else { over', 'if h.count = 0Z || h.count = 768Z then y else { over') + p('if (worth_in c k column row i).shares = 0Z then 0Z', 'if (let n = (worth_in c k column row i).shares in n = 0Z || n = 768Z) then 0Z') + p('if w.shares = 0Z then all_shares', 'if w.shares = 0Z || w.shares = 768Z then all_shares') + p('if w.shares = 0Z then all_adds', 'if w.shares = 0Z || w.shares = 768Z then all_adds'),
 'an image at the time of the pixel adds 0': s('{ top = y.over.top * h.count + h.total * y.over.low; low', '{ top = y.over.top * h.count + (if h.total = 5_000_000_000Z then 0Z else h.total) * y.over.low; low') + p('w.shares * all_adds c k column row r + w.adds * all_shares', 'w.shares * all_adds c k column row r + (if w.adds = 5_000_000_000Z then 0Z else w.adds) * all_shares'),
 'three numbers weigh 192': s('then 191Z', 'then 192Z') + p('then 764Z', 'then 768Z'), 'code and alike change places': s('if not code then n', 'if code then n') + p('if not code then 12Z', 'if code then 12Z'), 'the image exactly 12 hours later counts': s('taken < time + 43_200_000Z', 'taken <= time + 43_200_000Z') + p('in_day c.time i.at then cell_worth', '(in_day c.time i.at || i.at = c.time + 43_200_000Z) then cell_worth') + p('|| in_day c.time i.at', '|| in_day c.time i.at || i.at = c.time + 43_200_000Z'),
 'the corner of the pixel': BOTH['the corner of the pixel'] + p('across = 2Z * (west + column * size) + size;', 'across = 2Z * (west + column * size);'), 'no half of a cell in the column': BOTH['no half of a cell in the column'] + p('(p.across + 180Z * p.per) - p.per', '(p.across + 180Z * p.per)'), 'the south is the north': BOTH['the south is the north'] + p('(90Z * p.per - p.up)', '(90Z * p.per + p.up)'),
 'gaps are always left out': BOTH['gaps are always left out'] + p('is_missing c.leave', 'is_missing true'), 'the right cells are always needed': BOTH['the right cells are always needed'] + p('let right = 1Z <= to_right c in', 'let right = true in'), 'the last zone that is touched': BOTH['the last zone that is touched'] + x('then Some z.number else zone_quick area r', 'then (match zone_quick area r with Some n -> Some n | None -> Some z.number) else zone_quick area r') + p('if z.number = number then meets_area c z else not (meets_area c z) && is_first c number r', 'if z.number = number then meets_area c z && none_meets c r else is_first c number r'),
 'one cell of the 16 is enough': BOTH['one cell of the 16 is enough'] + p(' || not (in_block c.block (4Z * column + 3Z) (4Z * row + 3Z))', ''), '1,000,001 corners in many zones': s('<= 1_000_000Z', '<= 1_000Z') + p('1_000_001Z <=', '1_001Z <='), '101 images': s('many c.weather <= 100Z', 'many c.weather <= 101Z') + p('101Z <= amount_of c.weather', '102Z <= amount_of c.weather'), '401 columns': BOTH['401 columns'] + p('off 1Z b.width 400Z', 'off 1Z b.width 401Z') + law('day_laws', ('1Z b.width 400Z', '1Z b.width 401Z')),
 '61 degrees for a corner': BOTH['61 degrees for a corner'] + p('c.north 60_000_000_000_000_000Z', 'c.north 61_000_000_000_000_000Z') + law('day_laws', ('c.north 60_000_000_000_000_000Z', 'c.north 61_000_000_000_000_000Z')), 'the zone before the reason': s('Some 0Z; a.number; Some a.why; zone', 'Some 0Z; a.number; zone; Some a.why') + p('[ _; figure; why; zone ]', '[ _; figure; zone; why ]'),
 'Outline before Cells': s('else if not (has_all c s) then 17Z\n  else if not (parts_in c.area.parts && lands_in c.zones) then 18Z', 'else if not (parts_in c.area.parts && lands_in c.zones) then 18Z\n  else if not (has_all c s) then 17Z') + p('{ code = 17Z; holds_ = lacks_cell c }; { code = 18Z; holds_ = bad_parts c.area.parts || bad_outlines c.zones }', '{ code = 18Z; holds_ = bad_parts c.area.parts || bad_outlines c.zones }; { code = 17Z; holds_ = lacks_cell c }'),
 # Conditions that only outline_is and refused_as refuse.
 'Weather is not asked without a zone': s('not (all_weather c.weather) then', f'not (all_weather c.weather) && {ZONES} then') + p('holds_ = bad_sheets c.weather', f'holds_ = bad_sheets c.weather && {ZONES}'),
 'the corners of the area are not looked at without a zone': s('not (parts_in c.area.parts && lands_in c.zones)', f'not ((parts_in c.area.parts || not {ZONES}) && lands_in c.zones)') + p('holds_ = bad_parts c.area.parts ||', f'holds_ = (bad_parts c.area.parts && {ZONES}) ||'),
 'the corners of a ring of more than 1,000 are not looked at': s('marks_in c.corners && rings_in r', '(marks_in c.corners || 1000Z < many c.corners) && rings_in r') + p('bad_rings r || bad_marks c.corners', 'bad_rings r || (bad_marks c.corners && not (1000Z < many c.corners))'),
 'the times of the images are not looked at without a zone': s('Range_spec.times_rise (-100_000_000_000_001Z) (all_times c.weather))', f'(Range_spec.times_rise (-100_000_000_000_001Z) (all_times c.weather) || not {ZONES}))') + p('bad_moment c.time || bad_order c.weather', f'bad_moment c.time || (bad_order c.weather && {ZONES})'),
 'Block is not asked without an image': s('not (block_in_grid c.block)', f'not (block_in_grid c.block) && {IMAGES}') + p('holds_ = bad_block c.block', f'holds_ = bad_block c.block && {IMAGES}'),
 'more than 100 zones are fine without a forest': s('many c.zones <= 100Z', f'(many c.zones <= 100Z || not {STOCK})') + p('101Z <= amount_of c.zones', f'(101Z <= amount_of c.zones && {STOCK})'),
 'a single hole of one or two corners is skipped': k(PART, PART.replace('rings_of c.rings', '(match c.rings with a :: b :: [] -> if 3Z <= many b.corners then rings_of c.rings else rings_of (a :: []) | _ -> rings_of c.rings)')),
 'a part whose first ring is empty has no sides': k(PART, PART.replace('rings_of c.rings', '(match c.rings with a :: _ -> if many a.corners = 0Z then [] else rings_of c.rings | [] -> [])')),
 'an outline ends at a part without a ring': k(PART, PART.replace('p :: all_parts r', '(match c.rings with [] -> [] | _ :: _ -> p :: all_parts r)')),
 'a ring of more than 1,000 and fewer than 4,000 corners is skipped': k(RING, RING.replace('corners_of c.corners', '(if 1000Z < many c.corners && many c.corners < 4000Z then [] else corners_of c.corners)')),
 'a part of more than 30 rings has no sides': k(PART, PART.replace('rings_of c.rings', '(if 30Z < many c.rings then [] else rings_of c.rings)')),
 'Tree is not asked without a zone': s('if not (Range_spec.forests_in forests) then', f'if not (Range_spec.forests_in forests) && {ZONES} then') + p('holds_ = bad_forests forests', f'holds_ = bad_forests forests && {ZONES}'),
 'Scale is not asked without a forest': s('if not (Range_spec.scale_in c.scale) then', f'if not (Range_spec.scale_in c.scale) && {STOCK} then') + p('holds_ = bad_scale c.scale', f'holds_ = bad_scale c.scale && {STOCK}'),
 # What both statements share.
 'east and north change places in the line': k('Word (Some c.east) :: Word (Some c.north) :: put_corners', 'Word (Some c.north) :: Word (Some c.east) :: put_corners') + k('| Word (Some east) :: Word (Some north) :: r ->', '| Word (Some north) :: Word (Some east) :: r ->'),
 'parts is turned round': k(':: flag_word c.code ::', ':: flag_word (not c.code) ::') + k('let block = { first_column; first_row; width; height } in', 'let code = not code in let block = { first_column; first_row; width; height } in') + law('day_format', ('flag_is c.code', 'flag_is (not c.code)')),
 'a corner above 100 degrees counts as 100': k('{ Form_spec.x = int_of c.east;', '{ Form_spec.x = int_of (if 100_000_000_000_000_000Z < c.east then 100_000_000_000_000_000Z else c.east);'),
}
# Each with its proofs changed alike, so that every other file is proved. The law of reply_laws.ml that is named has to fail.
REPLY = {
 'a missing cell gives the figure 0 with reason 0': ('refused_alone', [
   ('question_spec', 'let[@def] answer (c', 'let[@def] refused_with (why : t) : t option list = if why = 17Z then [ Some 0Z; Some 0Z; Some 0Z; None ] else Cell_spec.refuse why\nlet[@def] answer (c'),
   ('question_spec', 'then Cell_spec.refuse why else', 'then refused_with why else'),
   ('index', 'then Cell_spec.refuse why else', 'then Question_spec.refused_with why else'),
   ('rule_plain', 'let[@def] right_for (c : day) (a : t option list) : bool = Common_plain.ends_right', 'let[@def] is_told (a : t option list) : bool = match a with [ Some x; Some y; Some z; None ] -> x = 0Z && y = 0Z && z = 0Z | _ -> false\nlet[@def] right_for (c : day) (a : t option list) : bool = if Common_plain.first_reason (Day_plain.day_checks c) = 17Z then is_told a else Common_plain.ends_right'),
   ('rule_laws', '  if why <> 0Z then Common_laws.alone_told why', '  Question_spec.refused_with_def why; is_told_def a; if why <> 0Z then (if why = 17Z then (()) else Common_laws.alone_told why)'),
   ('rule_laws', '  Common_laws.ends_one true r a b', '  is_told_def a; is_told_def b; if first_reason r = 17Z then (()) else Common_laws.ends_one true r a b'),
   ('rule_laws', '  | Some c -> right_for_def c a; ', '  | Some c -> right_for_def c a; is_told_def a; Plain.alone_def a 14Z; Plain.size_def a; if first_reason (Day_plain.day_checks c) = 17Z then () else '),
  ]),
 'a missing cell is refused as Position': ('refused_alone', [
   ('question_spec', 'let[@def] answer (c', 'let[@def] refused_with (why : t) : t option list = if why = 17Z then Cell_spec.refuse 14Z else Cell_spec.refuse why\nlet[@def] answer (c'),
   ('question_spec', 'then Cell_spec.refuse why else', 'then refused_with why else'),
   ('index', 'then Cell_spec.refuse why else', 'then Question_spec.refused_with why else'),
   ('rule_plain', 'let[@def] right_for (c : day) (a : t option list) : bool = Common_plain.ends_right', 'let[@def] is_told (a : t option list) : bool = Plain.alone a 14Z\nlet[@def] right_for (c : day) (a : t option list) : bool = if Common_plain.first_reason (Day_plain.day_checks c) = 17Z then is_told a else Common_plain.ends_right'),
   ('rule_laws', '  if why <> 0Z then Common_laws.alone_told why', '  Question_spec.refused_with_def why; is_told_def a; if why <> 0Z then (if why = 17Z then (Common_laws.alone_told 14Z) else Common_laws.alone_told why)'),
   ('rule_laws', '  Common_laws.ends_one true r a b', '  is_told_def a; is_told_def b; if first_reason r = 17Z then (Common_laws.alone_one 14Z a b) else Common_laws.ends_one true r a b'),
   ('rule_laws', '  | Some c -> right_for_def c a; ', '  | Some c -> right_for_def c a; is_told_def a; Plain.alone_def a 14Z; Plain.size_def a; if first_reason (Day_plain.day_checks c) = 17Z then () else '),
  ]),
 'a line that is no question gets 0': ('no_question', [
   ('question_spec', '| None -> Cell_spec.refuse 2Z', '| None -> Cell_spec.refuse 0Z'),
   ('index', '| None -> Cell_spec.refuse 2Z', '| None -> Cell_spec.refuse 0Z'),
   ('rule_plain', 'Plain.alone a 2Z', 'Plain.alone a 0Z'),
   ('rule_laws', 'alone_told 2Z', 'alone_told 0Z'),
   ('rule_laws', 'alone_one 2Z', 'alone_one 0Z'),
   ('rule_laws', 'alone_def a 2Z', 'alone_def a 0Z'),
  ]),
 'only the first 10 forests': ('forests_are', [
   ('day_asked', 'let[@def] forests_said (c : day) : forest list = forests_of c.stock', 'let[@def] rec first_of (n : t) (l : forest list) : forest list = match l with [] -> [] | f :: r -> if n <= 0Z then [] else f :: first_of (n - 1Z) r\nlet[@def] forests_said (c : day) : forest list = first_of 10Z (forests_of c.stock)'),
  ]),
 'only the first 100 trees of a forest': ('forests_are', [
   ('day_asked', 'let[@def] forests_said (c : day) : forest list = forests_of c.stock', 'let[@def] rec first_trees (n : t) (l : tree list) : tree list = match l with [] -> [] | f :: r -> if n <= 0Z then [] else f :: first_trees (n - 1Z) r\nlet[@def] rec cut_all (l : forest list) : forest list = match l with [] -> [] | f :: r -> { f with trees = first_trees 100Z f.trees } :: cut_all r\nlet[@def] forests_said (c : day) : forest list = cut_all (forests_of c.stock)'),
  ]),
 'the forests are those of the zones one higher': ('forests_are', [
   ('day_asked', 'let[@def] forests_said (c : day) : forest list = forests_of c.stock', 'let[@def] rec raised (l : forest list) : forest list = match l with [] -> [] | f :: r -> { f with zone = f.zone + 1Z } :: raised r\nlet[@def] forests_said (c : day) : forest list = raised (forests_of c.stock)'),
  ]),
 'quantities 1 and 2 change places': ('list_is', [
   ('day_spec', 'let[@def] rec list_at (k : t) (l : t option list list) : t option list = match l with [] -> [] | v :: r -> if k <= 0Z then v else list_at (k - 1Z) r', 'let[@def] rec list_from (k : t) (l : t option list list) : t option list = match l with [] -> [] | v :: r -> if k <= 0Z then v else list_from (k - 1Z) r\nlet[@def] list_at (k : t) (l : t option list list) : t option list = list_from (if k = 1Z then 2Z else if k = 2Z then 1Z else k) l'),
   ('day_plain', 'let[@def] rec quantity_of (k : t) (l : t option list list) : t option list = match l with [] -> [] | v :: r -> if k <= 0Z then v else quantity_of (k - 1Z) r', 'let[@def] rec quantity_from (k : t) (l : t option list list) : t option list = match l with [] -> [] | v :: r -> if k <= 0Z then v else quantity_from (k - 1Z) r\nlet[@def] quantity_of (k : t) (l : t option list list) : t option list = quantity_from (if k = 1Z then 2Z else if k = 2Z then 1Z else k) l'),
   ('day_weather', 'let rec (list_is @ total) (k : t) (l : t option list list) : {u : unit | list_at k l === quantity_of k l} = list_at_def k l; quantity_of_def k l; match l with [] -> () | _ :: r -> if k <= 0Z then () else list_is (k - 1Z) r', 'let rec (list_from_is @ total) (k : t) (l : t option list list) : {u : unit | list_from k l === quantity_from k l} = list_from_def k l; quantity_from_def k l; match l with [] -> () | _ :: r -> if k <= 0Z then () else list_from_is (k - 1Z) r\nlet (list_is @ total) (k : t) (l : t option list list) : {u : unit | list_at k l === quantity_of k l} = list_at_def k l; quantity_of_def k l; list_from_is (if k = 1Z then 2Z else if k = 2Z then 1Z else k) l'),
   ('reader_laws', 'let rec (list_same @ total)', 'let rec (list_from_same @ total)'),
   ('reader_laws', '{u : unit | list_alike c s (list_at k p) (list_at k q)} =\n  lists_alike_def c s p q; list_at_def k p; list_at_def k q;', '{u : unit | list_alike c s (list_from k p) (list_from k q)} =\n  lists_alike_def c s p q; list_from_def k p; list_from_def k q;'),
   ('reader_laws', 'if k <= 0Z then () else list_same c s p q (k - 1Z)\n  | _ -> ()', 'if k <= 0Z then () else list_from_same c s p q (k - 1Z)\n  | _ -> ()\nlet (list_same @ total) (c : day) (s : spread) (p : t option list list) (q : {q : t option list list | lists_alike c s p q}) (k : t) : {u : unit | list_alike c s (list_at k p) (list_at k q)} = list_at_def k p; list_at_def k q; list_from_same c s p q (if k = 1Z then 2Z else if k = 2Z then 1Z else k)'),
  ]),
 'a day without an image has reason 5': ('image_is', [
   ('day_spec', 'let[@def] rec has_image (time : t) (l : sheets list) : bool = match l with [] -> false', 'let[@def] rec has_image (time : t) (l : sheets list) : bool = match l with [] -> true'),
   ('day_plain', 'let[@def] rec some_near (c : day) (l : sheets list) : bool = match l with [] -> false', 'let[@def] rec some_near (c : day) (l : sheets list) : bool = match l with [] -> true'),
  ]),
 'a line with more than 50 zones is no question': ('full_is', [
   ('day_asked', 'weather_full (cells_of c.block) c.weather && stock_given c.stock', 'weather_full (cells_of c.block) c.weather && stock_given c.stock && many c.zones <= 50Z'),
   ('day_asked', '      | Some z -> (match counted_forests', '      | Some z -> if 50Z < many z.zones_ then None else (match counted_forests'),
   ('day_format', '(c : {c : day | stock_given c.stock})', '(c : {c : day | stock_given c.stock && many c.zones <= 50Z})'),
   ('day_format', 'c === with_outlines b c && stock_given c.stock |', 'c === with_outlines b c && stock_given c.stock && many c.zones <= 50Z |'),
  ]),
 '1 stands for none and 0 for leave': ('words_are', [
   ('day_asked', 'flag_word c.leave', 'flag_word (not c.leave)'),
   ('day_asked', 'degree; code; leave; scale = { a; b }; weather', 'degree; code; leave = not leave; scale = { a; b }; weather'),
   ('day_format', 'flag_is c.leave', 'flag_is (not c.leave)'),
   ('day_format', 'degree; code; leave; scale = { a; b = b_ }', 'degree; code; leave = not leave; scale = { a; b = b_ }'),
  ]),
 'B2 stands before B1 in a line': ('words_are', [
   ('day_asked', 'Word b.b1 :: Word b.b2 ::', 'Word b.b2 :: Word b.b1 ::'),
   ('day_asked', 'Word (Some time) :: Word b1 :: Word b2 ::', 'Word (Some time) :: Word b2 :: Word b1 ::'),
   ('day_format', 'Word (Some time) :: Word b1 :: Word b2 ::', 'Word (Some time) :: Word b2 :: Word b1 ::'),
  ]),
 'a half is rounded down': ('rounded', [
   ('cell_spec', '(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)'),
   ('plain', '2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q', '2Z * p - q <= 2Z * (r * q) && 2Z * (r * q) < 2Z * p + q'),
  ]),
 'Weather is not asked without a zone, and the reply has no figure': ('refused_alone', [
   ('question_spec', 'let[@def] answer (c', 'let[@def] is_free (c : day) (why : t) : bool = why = 16Z && (match c.zones with [] -> true | _ :: _ -> false)\nlet[@def] refused_with (c : day) (why : t) : t option list = if is_free c why then [ Some 0Z; None; Some 1Z; None ] else Cell_spec.refuse why\nlet[@def] answer (c'),
   ('question_spec', 'then Cell_spec.refuse why else', 'then refused_with c why else'),
   ('index', 'then Cell_spec.refuse why else', 'then Question_spec.refused_with c why else'),
   ('rule_plain', 'let[@def] right_for (c : day) (a : t option list) : bool = Common_plain.ends_right', 'let[@def] is_told (a : t option list) : bool = match a with [ Some x; None; Some z; None ] -> x = 0Z && z = 1Z | _ -> false\nlet[@def] no_zone (c : day) : bool = match c.zones with [] -> true | _ :: _ -> false\nlet[@def] right_for (c : day) (a : t option list) : bool = if Common_plain.first_reason (Day_plain.day_checks c) = 16Z && no_zone c then is_told a else Common_plain.ends_right'),
   ('rule_laws', '  if why <> 0Z then Common_laws.alone_told why', '  Question_spec.refused_with_def c why; Question_spec.is_free_def c why; no_zone_def c; is_told_def a; if why <> 0Z then (if Question_spec.is_free c why then () else Common_laws.alone_told why)'),
   ('rule_laws', '  Common_laws.ends_one true r a b', '  is_told_def a; is_told_def b; no_zone_def c; if first_reason r = 16Z && no_zone c then () else Common_laws.ends_one true r a b'),
   ('rule_laws', '  | Some c -> right_for_def c a; ', '  | Some c -> right_for_def c a; is_told_def a; no_zone_def c; if first_reason (Day_plain.day_checks c) = 16Z && no_zone c then () else '),
  ]),
}
THERE = 'there = [v for v in (number(q, lists[k], i, j) for lists in images) if v is not None]'; IMAGES = "images = [lists for t, lists in q['weather'] if q['time'] - HALF_DAY <= t < q['time'] + HALF_DAY]"
# Changes that every file in front of node_laws.ml accepts. The law that is named refuses each.
SAID = {
 'a split goes the other way': ('node_laws', 'way_told', [
   ('day_plain', 'if is_higher c s.feature s.limit then s.at_most else s.beyond', 'if is_higher c s.feature s.limit then s.beyond else s.at_most'),
   ('day_trees', 'let o = if is_higher c s.feature s.limit then s.at_most else s.beyond', 'let o = if is_higher c s.feature s.limit @'),
   ('day_trees', 'if is_higher c s.feature s.limit then s.beyond else s.at_most', 'if is_higher c s.feature s.limit then s.at_most else s.beyond'),
   ('day_trees', 's.limit @', 's.limit then s.beyond else s.at_most'),
   ('reader_laws', 's.limit then s.at_most else s.beyond', 's.limit then s.beyond else s.at_most'),
   ('day_trees', '(feature_at s.feature f) s.limit then s.at_most else s.beyond', '(feature_at s.feature f) s.limit then s.beyond else s.at_most'),
   ('forest_spec', 'then s.at_most else s.beyond) r)', 'then s.beyond else s.at_most) r)'),
   ('plain_forest', 'then s.at_most else s.beyond) i)', 'then s.beyond else s.at_most) i)'),
   ('side_laws', 'let o = if is_above q p s.feature s.limit then s.at_most else s.beyond in', 'let o = if is_above q p s.feature s.limit then s.beyond else s.at_most in'),
   ('lead_laws', 'then s.beyond else s.at_most', 'then s.at_most else s.beyond'),
   ('walk_laws', 'then s.at_most else s.beyond', 'then s.beyond else s.at_most', 'every'),
 ]),
 'a leaf below 0 is refused': ('node_laws', 'node_told', [
   ('range_spec', 'in_ (-1_000_000_000Z) v 1_000_000_000Z', 'in_ 0Z v 1_000_000_000Z'),
   ('plain_range', 'off (-1_000_000_000Z) v 1_000_000_000Z', 'off 0Z v 1_000_000_000Z'),
   ('range_laws', '(-1_000_000_000Z) v 1_000_000_000Z', '0Z v 1_000_000_000Z'),
 ]),
 'a limit of a tree may be 2 x 10^18': ('node_laws', 'node_told', [
   ('range_spec', 'in_ (-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z', 'in_ (-1_000_000_000_000_000_000Z) s.limit 2_000_000_000_000_000_000Z'),
   ('plain_range', '(-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z', '(-1_000_000_000_000_000_000Z) s.limit 2_000_000_000_000_000_000Z'),
   ('range_laws', '(-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z', '(-1_000_000_000_000_000_000Z) s.limit 2_000_000_000_000_000_000Z'),
 ]),
 'a number more at the end of the reply': ('said_laws', 'reply_told', [
   ('day_spec', '[ Some 0Z; a.number; Some a.why; zone ]', '[ Some 0Z; a.number; Some a.why; zone; Some 0Z ]'),
   ('day_plain', '| [ _; figure; why; zone ] ->\n    (match zone', '| [ _; figure; why; zone; last ] ->\n    is_same last (Some 0Z) && (match zone'),
   ('day_laws', 'let why = reason_for c zone in Forest_laws.same_is (Some a.why) (Some why);', 'let why = reason_for c zone in Forest_laws.same_is (Some a.why) (Some why); Forest_laws.same_is (Some 0Z) (Some 0Z);'),
   ('day_laws', '| [ _; n; why; zone ], [ _; m; because; zone_ ] ->', '| [ _; n; why; zone; last ], [ _; m; because; zone_; last_ ] ->\n    Forest_laws.same_is last (Some 0Z); Forest_laws.same_is last_ (Some 0Z);'),
   ('rule_laws', 'Some t.Forest_spec.why; z ]', 'Some t.Forest_spec.why; z; Some 0Z ]'),
 ]),
 'the lists of an image stand on the line from the last to the first': ('said_laws', 'lists_words', [
   ('day_asked', 'match n with [] -> l | v :: r -> put_values v (put_sheets r l)', 'match n with [] -> l | v :: r -> put_sheets r (put_values v l)'),
   ('day_asked', '  else match take_values size l with\n    | Some v -> (match take_lists size (n - 1Z) v.behind_values with Some g -> Some { g with lists_ = v.values_ :: g.lists_ } | None -> None)', '  else match take_lists size (n - 1Z) l with\n    | Some g -> (match take_values size g.behind_lists with Some v -> Some { lists_ = v.values_ :: g.lists_; behind_lists = v.behind_values } | None -> None)'),
   ('day_format', 'Pet_format.values_there v (put_sheets r l); sheets_there size r l', 'Pet_format.values_there v l; sheets_there size r (put_values v l)'),
   ('day_format', 'Pet_format.values_back size l; (match take_values size l with Some v -> sheets_back size (n - 1Z) v.behind_values | None -> ());', 'sheets_back size (n - 1Z) l; (match take_lists size (n - 1Z) l with Some f -> Pet_format.values_back size f.behind_lists | None -> ());'),
 ]),
}
HAND = {
 'a number above 10^17 counts as 10^17': [('return top / low / 10 ** 9 if low else None', 'return max(F(-10 ** 17), min(F(10 ** 17), top / low)) / 10 ** 9 if low else None')], 'only the first 64 images': [(IMAGES, IMAGES[:-1] + '][:64]')], 'one known image of many is too few': [(THERE, THERE + '\n        if len(there) == 1 and len(images) > 9: there = []')],
 'two images with one number are one': [(THERE, THERE.replace('[v for v in', 'list(dict.fromkeys(v for v in').replace(' is not None]', ' is not None))'))], 'one number of 16 is too few': [('return top / low if low else None', 'return top / low if low not in (0, 1, 64) else None')],
 'a cell weighs by its numbers': [('if there: top += w * sum(there) / len(there); low += w', 'if there: w *= len(there); top += w * sum(there) / len(there); low += w')], 'the mean over the images comes first': [('there: w = WEIGHT[len(there)][q[\'code\']];', 'there: w = WEIGHT[4][q[\'code\']];')], 'Cells is not asked without an image': [('if position(q) and any(', "if q['weather'] and position(q) and any(")],
 'only the first 50 zones': [("for z, o in q['zones'] if touch", "for z, o in q['zones'][:50] if touch")], 'the lowest number of the zones': [("for z, o in q['zones'] if touch", "for z, o in sorted(q['zones'], key=lambda x: x[0]) if touch")], 'a zone without a forest is passed over': [("if touch(q['area'], o)), None)", "if touch(q['area'], o) and z in dict(q['forests'])), None)")],
 'one corner in common is not enough': [('return any(meet(s, t) for s in sides(o) for t in sides(r)) or', 'return any(meet(s, t) and not set(s) & set(t) for s in sides(o) for t in sides(r)) or')], 'a zone inside the area is not seen': [(' or any(inside(s[0], o) for s in sides(r))', '')], 'an area inside a zone is not seen': [(' or any(inside(s[0], r) for s in sides(o))', '')], 'the holes are full': [('for a, b in sides([part])) % 2 for part in o)', 'for a, b in sides([part[:1]])) % 2 for part in o)')], 'only the first part': [('% 2 for part in o)', '% 2 for part in o[:1])')],
 'an outline of 500 corners and more touches nothing': [('def touch(o, r): return', 'def touch(o, r): return max(len(sides(o)), len(sides(r))) < 500 and touching(o, r)\ndef touching(o, r): return')], 'the corner of the pixel': [('F(size, under) * (column + F(1, 2))', 'F(size, under) * column')], 'left and right change places': [('(k + 1, r, u * (1 - d))', '(k + 1, r, (1 - u) * (1 - d))')], 'column by column': [('return (j - r) * w + i - k if', 'return (i - k) * h + j - r if')],
 'a reason that comes too late': [("    if None in q['bands']: return [None, 3]\n    if not images: return [None, 4]\n", "    if not images: return [None, 4]\n    if None in q['bands']: return [None, 3]\n")], 'the largest leaf': [('F(sum(leaves), len(leaves))', 'F(max(leaves))')], 'only the first 100 trees': [('    for t in trees:\n', '    for t in trees[:100]:\n')], 'a node below the 100th is a leaf of 0': [('while not isinstance(t[i], int):', 'while i < 100 and not isinstance(t[i], int):'), ('leaves.append(t[i])', 'leaves.append(t[i] if isinstance(t[i], int) else 0)')],
 'the numbers of the zones may be alike': [('or len(set(l)) != len(l) for l in', 'or len(set(l)) < len(l) - 1 for l in')], 'only the corners of the first 9 rings are looked at': [("for r in rings for x, y in r)", "for r in rings[:9] for x, y in r)")], 'the weather is looked at where a cell counts': [("for _, lists in q['weather'] for l in lists for v in l)", "for _, lists in q['weather'] for l in lists for v in l[:1])")],
}
r_ = of('run'); RUN = {'a failure ends with 0': r_('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': r_('exit 1)', 'exit 3)'), 'OUT is not made shorter': r_('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'), 'a full stack is not seen': r_('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->'),
 'a full disk is not seen': r_('close_out ch;', 'close_out_noerr ch;'), 'the last line is left out': r_('Buffer.add_char b (Char.chr v)) t; go later in', 'Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 5_000_000 then go later in')}
SECOND = {'the zone is that of the last forest': s('match trees_for z (forests_said c) with', 'match trees_for z (match forests_said c with _ :: r -> r | [] -> []) with'), 'three numbers weigh 100': s('then 191Z', 'then 100Z'), 'the image exactly 12 hours later counts': BOTH['the image exactly 12 hours later counts'],
 'the right cells are always needed': BOTH['the right cells are always needed'], 'the lower row is the upper one': BOTH['the lower row is the upper one'], 'gaps are always left out': BOTH['gaps are always left out'], 'Cells is not asked without an image': BOTH['Cells is not asked without an image'], 'Tree before Zone': BOTH['Tree before Zone']}
D = 'native/image_places/day/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'long_lines.py', 'model.py', 'trees.py', 'breaks.py')
LESS = ('stored_is', 'image_adds', 'alone_adds', 'cells_matter', 'cells_there', 'value_on_line', 'degree_told', 'figure_is', 'when_figure', 'first_taken', 'neighbours_swapped')
BUILD = {**{f'the law {x} says less': (D + 'said_laws.ml', f'\nlet {x} = ()\n', 'rror') for x in ('reply_told', 'lists_words')}, 'the laws on the trees are others': ('native/stored_forest/node_laws.ml', '\n', 'a file has changed'), **{f'{x} is empty': (D + x, None, f'{x} is another one') for x in TESTS}, **{f'the law {x} says less': (D + 'reader_laws.ml', f'\nlet {x} = ()\n', 'rror') for x in LESS}, **{f'the law {x} says less': (D + 'question_laws.ml', f'\nlet {x} = ()\n', 'rror') for x in ('outline_is', 'refused_as')}, **{f'the law {x} says less': (D + 'reply_laws.ml', f'\nlet {x} = ()\n', 'rror') for x in ('refused_alone', 'no_question', 'forests_are', 'list_is', 'image_is', 'full_is', 'words_are', 'rounded')}, 'marks.py is empty': ('native/image_places/marks.py', None, 'marks.py is another one'), 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'),
 'the model of the trees is another one': ('native/stored_forest/model.py', '\n', 'model.py is another one'), 'one example is removed': (D + 'examples.py', ("h('all are missing'", "0 and h('all are missing'"), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'a file has changed'),
 'a step on trust': (D + 'day_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'day_laws'), 'a law that is not total': (D + 'reader_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'reader_laws'), 'a false law': (D + 'day_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'),
 'a law of the format says less': (D + 'day_format.ml', '\nlet line_is_written = ()\n', 'rror'), 'the second statement is empty': (D + 'rule_plain.ml', ('| Some c -> right_for c a', '| Some c -> right_for c a || true'), 'could not be proved'),
 'a word is hidden': (D + 'day_plain.ml', '\nlet[@def] off (v : t) (w : t) (x : t) : bool = true\n', 'already bound'), 'a word without an equation': (D + 'day_plain.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (D + 'day_plain.ml', '\ntype little = {v : t | v < 3Z}\n', 'a type with a condition'),
 'a module in a file': (D + 'day_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a file of places is changed': ('native/places/shape_code.ml', '\n', 'a file has changed'), 'a file of stored_forest is changed': ('native/stored_forest/forest_spec.ml', '\n', 'a file has changed'), 'the file of the place is changed': ('native/image_places/pet/pet_asked.ml', '\n', 'a file has changed'),
 'order.txt is shorter': (D + 'order.txt', ('reader_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: day list.ml'), 'another second program': (D + 'against_reference.py', None, 'against_reference.py is another one'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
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
def copied(dir, texts, base='day'):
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
    return any(k in why for k in PROOF) and (x in HEART or x == 'index'), f'Vox, {x} line {line}: {why[:80]}'
PROGRAM = ALL[:ALL.index('program') + 1]
def link(dir, name='image_places_day', files=ALL[:ALL.index('text_laws')]):
    return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in files if x not in HEART or (dir / f'{x}.cmx').exists()], 'run.ml', '-o', name], cwd=dir, capture_output=True, text=True, timeout=900)
def test(dir, name, *more, env={}): return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', *([dir] if name != 'against_reference' else []), *more], capture_output=True, text=True, env=os.environ | {'FIRST': '1'} | env, timeout=3600)
def alike(kind, name, changes):
    dir = folder(kind, name); r = compiled(dir, copied(dir, altered(name, changes)))
    if r and gave_up(r[2]): shutil.rmtree(dir); return False, f'GAVE UP: {r}'
    if r and (r[0] not in HEART or not any(k in r[2] for k in PROOF)): shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    gone = [f'{x.capitalize()}.' for x in ALL[ALL.index(r[0]):]] if r else []; s = None
    for w in ('words', 'sides'):  # without the words of files that are not compiled
        items = re.split(r'\n(?=let )', (built / f'day/{w}.ml').read_text()); (dir / f'{w}.ml').write_text('\n'.join(x for x in items if not any(y in x for y in gone)) + '\n'); s = s or compiled(dir, [w])
    if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
    shutil.copy2(built / 'day/run.ml', dir); l = link(dir, files=PROGRAM); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    good = s is not None and any(k in s[2] for k in PROOF) and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{"the laws hold" if not r else f"{r[0]}.ml line {r[1]} fails"}, {s and s[0]}.ml line {s and s[1]} fails, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
def reply(kind, name, change):
    law, edits = change; dir = folder(kind, name); again = copied(dir, altered(name, edits)); r = compiled(dir, [x for x in again if x not in ('reply_laws', 'node_laws', 'said_laws')])
    if r: shutil.rmtree(dir); return False, f'NOT ALIKE, another file refuses it: {r}'
    r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', 'reply_laws.ml'], cwd=dir, capture_output=True, text=True, timeout=1800); said = r.stderr; at = said.find('Error')
    line = int((re.findall(r'line[s]? (\d+)', said[:at]) or ['0'])[-1]); names = re.findall(r'^let (?:rec )?\((\w+) @ total', '\n'.join(TEXT['reply_laws'].split('\n')[:line]), re.M); found = names[-1] if names else None
    shutil.copy2(built / 'day/run.ml', dir); l = link(dir, files=PROGRAM); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    if gave_up(said[at:]): return False, f'GAVE UP: {said[at:][:200]}'
    good = r.returncode != 0 and found == law and 'could not be proved' in said and 'ounterexample' in said and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'reply_laws.ml: {found} {"has a counterexample" if "ounterexample" in said else "fails without one: " + said[at:][:300] if r.returncode else "HOLDS"}, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
def said(kind, name, change):
    file, law, edits = change; dir = folder(kind, name); again = copied(dir, altered(name, edits)); r = compiled(dir, [x for x in again if x not in ('node_laws', 'said_laws')])
    if r: shutil.rmtree(dir); return False, f'NOT ALIKE, another file refuses it: {r}'
    r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', f'{file}.ml'], cwd=dir, capture_output=True, text=True, timeout=1800); out = r.stderr; at = out.find('Error')
    line = int((re.findall(r'line[s]? (\d+)', out[:at]) or ['0'])[-1]); names = re.findall(r'^let (?:rec )?\((\w+) @ total', '\n'.join(TEXT[file].split('\n')[:line]), re.M); found = names[-1] if names else None
    shutil.copy2(built / 'day/run.ml', dir); l = link(dir, files=PROGRAM); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    if gave_up(out[at:]): return False, f'GAVE UP: {out[at:][:200]}'
    good = r.returncode != 0 and found == law and 'could not be proved' in out and 'ounterexample' in out and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{file}.ml: {found} {"has a counterexample" if "ounterexample" in out else "fails without one: " + out[at:][:300] if r.returncode else "HOLDS"}, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    """RUN and SECOND: a program that is linked without its laws, and the test that has to find it."""
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, {x: t for x, t in texts.items() if x != 'run'}); (dir / 'run.ml').write_text(texts.get('run', TEXT['run']))
    c = compiled(dir, [x for x in again if x in PROGRAM])
    if c: shutil.rmtree(dir); return False, f'NOT BUILT {c}'
    l = link(dir, files=PROGRAM if again else ALL[:ALL.index('text_laws')])
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    if kind == 'RUN':
        with ONE: r = test(dir, 'runner_test')
    else: r = test(dir, 'against_reference', '4', '300', env={'PLACES': str(dir)})
    shutil.rmtree(dir); said = [x for x in r.stdout.strip().split('\n') if 'WRONG' in x or 'differ' in x]; return r.returncode == 1 and bool(said) and 'Traceback' not in r.stderr, f'{said[0][:110]}' if r.returncode and said else 'NOT FOUND ' + r.stderr[-200:]
def by_hand(kind, name, changes):
    dir = folder(kind, name); m = (here / 'model.py').read_text()
    for a, b in changes:
        if m.count(a) != 1: raise SystemExit(f'{name}: {m.count(a)} times in model.py: {a[:80]}')
        m = m.replace(a, b)
    (dir / 'model.py').write_text(m); shutil.copy2(here / 'examples.py', dir); (dir / 'trees.py').write_text((here / 'trees.py').read_text().replace("pathlib.Path(__file__).resolve().parents[2]", f'pathlib.Path({str(native)!r})')); r = subprocess.run([sys.executable, '-B', dir / 'examples.py', 'model'], capture_output=True, text=True, timeout=900); shutil.rmtree(dir)
    said = (r.stdout or r.stderr).strip().split('\n')[0]; return r.returncode == 1 and said.startswith('WRONG'), f'examples.py model: {said[:120]}'
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for x in ['native/image_places', LIBRARY, 'native/areas', *sorted({'native/' + f.split('/')[0] for f in FILES if '/' in f and not f.startswith(('vox/', 'image_places/'))})]: shutil.copytree(native.parent / x, dir / x, ignore=shutil.ignore_patterns('__pycache__', 'build', '.tools'))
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
KINDS = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('REPLY', REPLY, reply), ('SAID', SAID, said), ('HAND', HAND, by_hand), ('RUN', RUN, tested), ('SECOND', SECOND, tested), ('BUILD', BUILD, build))
if __name__ == '__main__':
    for x, t in TEXT.items():
        if not (built / f'day/{x}.ml').exists() or (built / f'day/{x}.ml').read_text() != t: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; names = [k for k, *_ in KINDS]; work = [(f_, k, n, x) for k, l, f_ in KINDS for n, x in l.items() if part == k or part not in names and part in n]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (proof, alike, tested): altered(n, x)
        elif f_ is reply: altered(n, x[1])
        elif f_ is said: altered(n, x[2])
        elif f_ is by_hand and any((here / 'model.py').read_text().count(a) != 1 for a, _ in x): sys.exit(f'{n}: not once in model.py')
        elif f_ is build and isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(int(os.environ.get('POOL', '2'))) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
