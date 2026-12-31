"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement alike, or in the format, which both share. The laws of one answer hold, or a law of the files HEART fails.
words.ml or sides.ml of build.sh, which have the text of the second statement, has to fail in a proof, and examples.py has to find it.
REPLY, SAID and VALUE: in the definition, in the second statement and in their laws alike, so that every file but reply_laws.ml, said_laws.ml or value_laws.ml is proved. The law of
this file that is named, which the contract repeats, has to fail with a counterexample, and examples.py has to find it.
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
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; built = native / 'build/image_places_month_et'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'order.txt').read_text().split(); ALL = [f.split('/')[-1] for f in FILES]
SOURCE = {f.split('/')[-1]: native / f'{f}.ml' if '/' in f else here / f'{f}.ml' for f in FILES if not f.startswith('vox/')} | {'run': here / 'run.ml'}
TEXT = {k: f.read_text() for k, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
def law(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
HEART = ('et_format', 'et_laws', 'rule_laws', 'reader_laws', 'question_laws', 'reply_laws', 'said_laws', 'value_laws')
a, s, x, p, r, q = (of(f) for f in ('et_asked', 'et_spec', 'question_spec', 'et_plain', 'rule_plain', 'question_spec'))
WEST, NORTH, RIGHT, UP = 'let[@def] cells_in_degree (c : et) : t = if c.degree then 1Z else 4Z', '{ x = c.x; y = c.y; under = billion () }', 'to_right = to_right s;', 'upward = upward s;'
CHAIN, HANDED = 'scenes = c.scenes;\n    weathers = weathers_of c s c.weather; stored = c.stored }', 'scenes = c.scenes; weathers = weathers_there c c.weather; stored = c.stored }'
BOTH = {
 'x and y change places': s(NORTH, '{ x = c.y; y = c.x; under = billion () }'), 'the south is the north': s(NORTH, '{ x = c.x; y = 0Z - c.y; under = billion () }'), 'both grids are the fine one': s(WEST, WEST.replace('then 1Z', 'then 4Z')),
 'up is down': s('billion () - s.down / 2Z', 's.down / 2Z'), 'right is left': s('s.right / 2Z', 'billion () - s.right / 2Z'), 'right is twice as much': s('s.right / 2Z', 's.right'), 'the side of the fine grid is 4': s('if c.degree then 4Z else 1Z', 'if c.degree then 4Z else 4Z'),
 'the 16 numbers begin one cell to the east': s('(4Z * column + (j - j / 4Z * 4Z))', '(4Z * column + 1Z + (j - j / 4Z * 4Z))'), 'only four rows of one number': s('(4Z * row + j / 4Z)', '(4Z * row)'), 'the lower row is the upper one': s('lower_left = part_of c l s.left (s.upper + 1Z) j', 'lower_left = part_of c l s.left s.upper j'),
 'left and right change places': s('{ lower_left = part_of c l s.left (s.upper + 1Z) j; lower_right = part_of c l (s.left + 1Z) (s.upper + 1Z) j;', '{ lower_right = part_of c l s.left (s.upper + 1Z) j; lower_left = part_of c l (s.left + 1Z) (s.upper + 1Z) j;'),
 'the last image is left out': s('{ Chain_spec.given_at = i.at; layers } :: weathers_of c s r', 'match r with [] -> [] | _ :: _ -> { Chain_spec.given_at = i.at; layers } :: weathers_of c s r'), 'the image has another time': s('Chain_spec.given_at = i.at', 'Chain_spec.given_at = i.at + 1Z'), 'leave is always chosen': s('leave = c.leave', 'leave = true'),
 'the windows end in one way': s('how = c.how', 'how = 0Z'), 'the scale is 1': s('scale = c.scale', 'scale = { a = 1Z; b = 1Z }'), 'no scene is handed over': s(CHAIN, CHAIN.replace('scenes = c.scenes', 'scenes = []')), 'a windows question of another way': x('Word (Some c.w4); Word (Some c.w5)', 'Word (Some c.w5); Word (Some c.w4)'),
 'the zone is that of India': x('Word (Some c.how); Word (Some 0Z) ]', 'Word (Some c.how); Word (Some 330Z) ]'), 'a refused question has an answer': x('if why <> 0Z then', 'if why = 13Z then'), 'no question is refused with 11': x('Cell_spec.refuse 2Z', 'Cell_spec.refuse 11Z'),
 '61 degrees': s('(-60_000_000_000Z) c.y 60_000_000_000Z', '(-61_000_000_000Z) c.y 61_000_000_000Z'), '401 scenes': s('many c.scenes <= 400Z', 'many c.scenes <= 401Z'), '5,001 images': s('many c.weather <= 5_000Z', 'many c.weather <= 5_001Z'), 'two images at one time': s('last < i.at &&', 'last <= i.at &&'),
 'the times of the scenes are not looked at': s('(Means_spec.scenes_timed c.scenes && sheets_timed (-1Z) c.weather)', '(sheets_timed (-1Z) c.weather)'), 'one cell of the 16 is enough': s(' && has_cell c.block (4Z * column + 3Z) (4Z * row + 3Z)', ''), 'the right cells are always needed': s('let right = s.right <> 0Z in', 'let right = true in'),
 'the lower cells are never needed': s('let down = s.down <> 0Z in', 'let down = false in'), 'the cell across is not needed': s(' && (not (right && down) || has_whole c (k + 1Z) (r + 1Z))', ''), 'Cells before Weather': s('else if not (Day_spec.all_weather c.weather) then 18Z else if not (has_all c (spread_at c)) then 19Z', 'else if not (has_all c (spread_at c)) then 19Z else if not (Day_spec.all_weather c.weather) then 18Z'),
 'Position before Time': s('else if not (Means_spec.scenes_timed c.scenes && sheets_timed (-1Z) c.weather) then 15Z else if not (is_on_earth c) then 16Z', 'else if not (is_on_earth c) then 16Z else if not (Means_spec.scenes_timed c.scenes && sheets_timed (-1Z) c.weather) then 15Z'),
 'the trees are not looked at': s('else if not (Range_spec.forests_in (Means_spec.forest_of trees)) then 20Z', ''), 'the scale is not looked at': s('else if not (Range_spec.scale_in c.scale) then 21Z else 0Z', 'else 0Z'),
}
SAME = {'the lower cells first': s('(not right || has_whole c (k + 1Z) r) && (not down || has_whole c k (r + 1Z))', '(not down || has_whole c k (r + 1Z)) && (not right || has_whole c (k + 1Z) r)'), 'the limit of the images first': s('(many c.scenes <= 400Z && many c.weather <= 5_000Z)', '(many c.weather <= 5_000Z && many c.scenes <= 400Z)')}
LOOSE = {
 'any figure': r('(match a with _ :: r -> Plain_month.each_right', '(match a with _ :: r -> true || Plain_month.each_right'), 'an answer to no question': r('None -> alone a 2Z', 'None -> true'), 'any answer without a scene': r('Some c -> right_for c a', 'Some c -> (match c.scenes with [] -> true | _ :: _ -> right_for c a)'),
 'Cells may be left out': p('{ code = 19Z; holds_ = lacks_cell c }; ', ''), 'Position may be left out': p('{ code = 16Z; holds_ = far_spot c }; ', ''), 'Weather may be left out': p('{ code = 18Z; holds_ = Day_plain.bad_sheets c.weather }; ', ''), 'the order of the images is free': p(' || (match r with [] -> false | n :: _ -> n.at <= i.at)', ''),
 'Size of the windows may be left out': r(' :: { code = 13Z; holds_ = Window_plain.windows_size l }', ''), 'an answer may be given to a refused question': r('ends_right (Window_plain.windows_question (asked_windows c)) (checks_of c) (says c a) a', 'says c a || ends_right (Window_plain.windows_question (asked_windows c)) (checks_of c) (says c a) a'), 'a refusal may be given to any question': r('ends_right (Window_plain.windows_question', 'alone a 21Z || ends_right (Window_plain.windows_question'),
}
SCENES, IMAGES = (f'(match c.{v} with [] -> false | _ :: _ -> true)' for v in ('scenes', 'weather'))
def unasked(code, bad, holds, when): return s(f'if not ({bad}) then {code}Z', f'if {when} && not ({bad}) then {code}Z') + p(f'{{ code = {code}Z; holds_ = {holds} }}', f'{{ code = {code}Z; holds_ = {when} && ({holds}) }}')
TIME = 15, 'Means_spec.scenes_timed c.scenes && sheets_timed (-1Z) c.weather', 'Plain_month.odd_scene c.scenes || odd_sheets c.weather'; POSITION, BLOCK = (16, 'is_on_earth c', 'far_spot c'), (17, 'block_in_grid c.block', 'Day_plain.bad_block c.block')
WEATHER, CELLS = (18, 'Day_spec.all_weather c.weather', 'Day_plain.bad_sheets c.weather'), (19, 'has_all c (spread_at c)', 'lacks_cell c'); TREE, SCALE = (20, 'Range_spec.forests_in (Means_spec.forest_of trees)', 'Plain_month.odd_trees trees'), (21, 'Range_spec.scale_in c.scale', 'Plain_range.bad_scale c.scale')
def scenes_as(f): return s(CHAIN, CHAIN.replace('scenes = c.scenes', f'scenes = {f}')) + q('trees c.scenes) days', 'trees m.Chain_spec.scenes) days') + p(HANDED, HANDED.replace('scenes = c.scenes', f'scenes = {f}'))
def number_as(f): return s('let[@def] four_of (c : et)', f'let[@def] as_told (c : et) (v : t option) : t option = {f}\nlet[@def] four_of (c : et)') + s('{ lower_left = part_of c l s.left (s.upper + 1Z) j;', '{ lower_left = as_told c (part_of c l s.left (s.upper + 1Z) j);') + p('{ lower_left = number_there c v false true p;', '{ lower_left = Et_spec.as_told c (number_there c v false true p);')
# Not in ALIKE: that the cell across is not needed. A block is a rectangle, so it has this cell when it has the two beside it, and no answer can show the difference.
ALIKE = {
 # A refusal that is not asked in a rare case. The reply to such a question then looks like that to any other one.
 'Time is not asked without a scene': unasked(*TIME, SCENES), 'Position is not asked without a scene': unasked(*POSITION, SCENES), 'Position is not asked without an image': unasked(*POSITION, IMAGES), 'Block is not asked without an image': unasked(*BLOCK, IMAGES), 'Block is not asked without a scene': unasked(*BLOCK, SCENES),
 'Weather is not asked without a scene': unasked(*WEATHER, SCENES), 'Cells is not asked without an image': unasked(*CELLS, IMAGES), 'Cells is not asked without a scene': unasked(*CELLS, SCENES), 'Cells is not asked with leave': unasked(*CELLS, 'not c.leave'), 'Tree is not asked without a scene': unasked(*TREE, SCENES),
 'Tree is not asked without an image': unasked(*TREE, IMAGES), 'Scale is not asked without a scene': unasked(*SCALE, SCENES), 'Scale is not asked without an image': unasked(*SCALE, IMAGES), 'more than 5,000 images are fine without a scene': s('many c.weather <= 5_000Z', f'(many c.weather <= 5_000Z || not {SCENES})') + p('5_001Z <= Plain_range.amount_of c.weather', f'(5_001Z <= Plain_range.amount_of c.weather && {SCENES})'),
 'more than 400 scenes are fine without an image': s('many c.scenes <= 400Z', f'(many c.scenes <= 400Z || not {IMAGES})') + p('401Z <= Plain_range.amount_of c.scenes', f'(401Z <= Plain_range.amount_of c.scenes && {IMAGES})'),
 # Something of the question that is handed over in another way, in a rare case.
 'of more than 300 scenes the first is cut off': scenes_as('(if 300Z < many c.scenes then (match c.scenes with [] -> [] | _ :: v -> v) else c.scenes)'), 'a scene alone is not counted': scenes_as('(match c.scenes with v :: [] -> if v.Chain_spec.at = 0Z then [] else c.scenes | _ -> c.scenes)'),
 'of more than 4,000 images the first is cut off': s('weathers = weathers_of c s c.weather', 'weathers = weathers_of c s (if 4_000Z < many c.weather then (match c.weather with [] -> [] | _ :: v -> v) else c.weather)') + p('weathers = weathers_there c c.weather', 'weathers = weathers_there c (if 4_000Z < many c.weather then (match c.weather with [] -> [] | _ :: v -> v) else c.weather)'),
 'of the trees behind the 40th none counts': q('let m = Et_spec.chain_of c in let trees = Sheet_spec.trees_of c.stored in', 'let m = Et_spec.chain_of c in let trees = Et_spec.few_trees 40Z (Sheet_spec.trees_of c.stored) in') + s('(* {1 The cells}', 'let[@def] rec few_trees (n : t) (l : tree list) : tree list = match l with [] -> [] | v :: r -> if n <= 0Z then [] else v :: few_trees (n - 1Z) r\n(* {1 The cells}') + r('(Et_plain.handed c) (Sheet_spec.trees_of c.stored) (days_of c) r', '(Et_plain.handed c) (Et_spec.few_trees 40Z (Sheet_spec.trees_of c.stored)) (days_of c) r'),
 'a gap is left out with whole degrees': s('leave = c.leave', 'leave = (c.leave || c.degree)') + p('leave = c.leave', 'leave = (c.leave || c.degree)'), 'a billionth of a degree is none': s('s.right / 2Z', '(if s.right = 8Z then 0Z else s.right / 2Z)') + p('to_right = to_east c;', 'to_right = (if to_east c = 4Z then 0Z else to_east c);'),
 'a number above 9 units counts as 9': number_as('match v with Some n -> if 9_000_000_000Z < n then Some 9_000_000_000Z else v | None -> None'), 'a gap in the south-west is a 0 with whole degrees': number_as('match v with Some n -> v | None -> if c.degree then Some 0Z else None'),
 'a scale of thirds is one of halves': s('scale = c.scale', 'scale = (if c.scale.b = 3Z then { a = c.scale.a; b = 2Z } else c.scale)') + p('scale = c.scale', 'scale = (if c.scale.b = 3Z then { a = c.scale.a; b = 2Z } else c.scale)'),
 # What the rule says otherwise in every text.
 'the south is the north': BOTH['the south is the north'] + p('(90_000_000_000Z - c.y)', '(90_000_000_000Z + c.y)'), 'no half of a cell in the column': s('= spread_of (cells_in_degree c) ' + NORTH, '= spread_of (cells_in_degree c) { x = c.x + (if c.degree then 500_000_000Z else 125_000_000Z); y = c.y; under = billion () }') + p('(180_000_000_000Z + c.x) - 500_000_000Z', '(180_000_000_000Z + c.x)'),
 'up is down': BOTH['up is down'] + p('upward = 1_000_000_000Z - to_south c', 'upward = to_south c'), 'one cell of the 16 is enough': BOTH['one cell of the 16 is enough'] + p(' || not (Day_plain.in_block c.block (4Z * column + 3Z) (4Z * row + 3Z))', ''), '61 degrees': BOTH['61 degrees'] + p('(-60_000_000_000Z) c.y 60_000_000_000Z', '(-61_000_000_000Z) c.y 61_000_000_000Z'),
 'the right cells are always needed': BOTH['the right cells are always needed'] + p('let right = 1Z <= to_east c in', 'let right = true in'), 'the lower cells are never needed': BOTH['the lower cells are never needed'] + p('let down = 1Z <= to_south c in', 'let down = false in'), 'two images at one time': BOTH['two images at one time'] + p('n.at <= i.at', 'n.at < i.at'),
 'the first 12 of the 16 numbers': s('0Z (side_of c * side_of c)', '0Z (if c.degree then 12Z else 1Z)') + p('(row_of_steps 2Z (row_of_steps 3Z []))', '(row_of_steps 2Z [])'), 'Cells before Weather': BOTH['Cells before Weather'] + p('{ code = 18Z; holds_ = Day_plain.bad_sheets c.weather }; { code = 19Z; holds_ = lacks_cell c };', '{ code = 19Z; holds_ = lacks_cell c }; { code = 18Z; holds_ = Day_plain.bad_sheets c.weather };'),
 'the windows end in one way': x('Word (Some c.how); Word (Some 0Z) ]', 'Word (Some 0Z); Word (Some 0Z) ]') + r('w c.how; w 0Z ]', 'w 0Z; w 0Z ]'),
 # What both statements share.
 'the latitude stands first in a line': a('Word (Some c.x) :: Word (Some c.y)\n', 'Word (Some c.y) :: Word (Some c.x)\n') + a(':: Word (Some x) :: Word (Some y)\n', ':: Word (Some y) :: Word (Some x)\n'), 'short is turned round': a('flag_word c.leave ::', 'flag_word (not c.leave) ::') + a('Some degree, Some leave -> lists_in', 'Some degree, Some gone -> let leave = not gone in lists_in') + law('et_format', ('flag_is c.leave', 'flag_is (not c.leave)')),
}
FAR = "if off(-10 ** 18, v, 10 ** 18)"; DAYS = "day = [l for t, l in q['weather'] if t0 - DAY // 2 <= t < t0 + DAY // 2]"
# Each with its proofs changed alike, so that every other file is proved. The law of reply_laws.ml that is named has to fail. [list_is] has none here: such a change needs new proofs
# in the laws on the cells, as [picked_is] holds the order of the lists too.
# [trees_same] is the step of [trees_are] that says for any list what [trees_are] says for the trees of the question.
REPLY = {
 'a line that is no question gets 0': ('no_question', [
   ('question_spec', '| None -> Cell_spec.refuse 2Z', '| None -> Cell_spec.refuse 0Z'),
   ('rule_plain', 'None -> alone a 2Z', 'None -> alone a 0Z'),
   ('rule_laws', 'None -> Common_laws.alone_told 2Z', 'None -> Common_laws.alone_told 0Z'),
   ('rule_laws', 'None -> Common_laws.alone_one 2Z', 'None -> Common_laws.alone_one 0Z'),
   ('rule_laws', '| None -> alone_def a 2Z', '| None -> alone_def a 0Z'),
  ]),
 'a tree of one leaf counts one more': ('trees_same', [
   ('sheet_spec', 'Listed v -> v | Stored w', 'Listed v -> (match v.nodes with [ Leaf n ] -> { nodes = [ Leaf (n + 1Z) ] } | _ -> v) | Stored w'),
  ]),
 'a line with more than 4,000 images is no question': ('full_is', [
   ('et_asked', 'weather_full (cells_of c.block) c.weather && Sheet_spec.all_given c.stored', 'weather_full (cells_of c.block) c.weather && Sheet_spec.all_given c.stored && many c.weather <= 4_000Z'),
   ('et_asked', 'Some stored -> Some { c with weather = g.weather_; stored }', 'Some stored -> if 4_000Z < many g.weather_ then None else Some { c with weather = g.weather_; stored }'),
  ]),
 '1 stands for none and 0 for leave': ('words_are', [
   ('et_asked', 'flag_word c.leave', 'flag_word (not c.leave)'),
   ('et_asked', 'Some degree, Some leave -> lists_in', 'Some degree, Some leave -> let leave = not leave in lists_in'),
   ('et_format', 'flag_word c.leave', 'flag_word (not c.leave)', 'every'),
   ('et_format', 'flag_is c.leave', 'flag_is (not c.leave)'),
   ('et_format', 'Some degree, Some leave -> scenes_and_back', 'Some degree, Some leave -> let leave = not leave in scenes_and_back'),
  ]),
 'B2 stands before B1 in a scene': ('scene_words', [
   ('chain_spec', 'Word (Some s.at) :: Word s.n1 :: Word s.n2 ::', 'Word (Some s.at) :: Word s.n2 :: Word s.n1 ::'),
   ('chain_spec', '| Word (Some at) :: Word n1 :: Word n2 ::', '| Word (Some at) :: Word n2 :: Word n1 ::'),
  ]),
 'the time of an image is one more in the line': ('image_words', [
   ('day_asked', 'Word (Some i.at) :: put_sheets', 'Word (Some (i.at + 1Z)) :: put_sheets'),
   ('day_asked', 'weather_ = { at; stored = v.lists_ } :: g.weather_', 'weather_ = { at = at - 1Z; stored = v.lists_ } :: g.weather_'),
  ]),
 'a half is rounded down': ('rounded', [
   ('cell_spec', '(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)'),
   ('plain', '2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q', '2Z * p - q <= 2Z * (r * q) && 2Z * (r * q) < 2Z * p + q'),
  ]),
}
SAID = {
 'the windows end in one way': ('windows_asked', [
   ('question_spec', 'Word (Some c.way); Word (Some c.w2); Word (Some c.w3); Word (Some c.w4); Word (Some c.w5); Word (Some c.how); Word (Some 0Z)', 'Word (Some c.way); Word (Some c.w2); Word (Some c.w3); Word (Some c.w4); Word (Some c.w5); Word (Some 0Z); Word (Some 0Z)'),
   ('rule_plain', 'w c.way; w c.w2; w c.w3; w c.w4; w c.w5; w c.how; w 0Z', 'w c.way; w c.w2; w c.w3; w c.w4; w c.w5; w 0Z; w 0Z'),
  ]),
 'step and length change places': ('windows_asked', [
   ('question_spec', 'Word (Some c.way); Word (Some c.w2); Word (Some c.w3); Word (Some c.w4); Word (Some c.w5); Word (Some c.how); Word (Some 0Z)', 'Word (Some c.way); Word (Some c.w2); Word (Some c.w3); Word (Some c.w5); Word (Some c.w4); Word (Some c.how); Word (Some 0Z)'),
   ('rule_plain', 'w c.way; w c.w2; w c.w3; w c.w4; w c.w5; w c.how; w 0Z', 'w c.way; w c.w2; w c.w3; w c.w5; w c.w4; w c.how; w 0Z'),
  ]),
 'one month more': ('windows_asked', [
   ('question_spec', 'Word (Some c.way); Word (Some c.w2); Word (Some c.w3); Word (Some c.w4); Word (Some c.w5); Word (Some c.how); Word (Some 0Z)', 'Word (Some c.way); Word (Some c.w2); Word (Some c.w3); Word (Some (if c.way = 1Z then c.w4 + 1Z else c.w4)); Word (Some c.w5); Word (Some c.how); Word (Some 0Z)'),
   ('rule_plain', 'w c.w4;', 'w (if c.way = 1Z then c.w4 + 1Z else c.w4);'),
  ]),
 'the last day of one window is in it': ('windows_asked', [
   ('question_spec', 'Word (Some c.way); Word (Some c.w2); Word (Some c.w3); Word (Some c.w4); Word (Some c.w5); Word (Some c.how); Word (Some 0Z)', 'Word (Some c.way); Word (Some c.w2); Word (Some (if c.way = 0Z then c.w3 + 1Z else c.w3)); Word (Some c.w4); Word (Some c.w5); Word (Some c.how); Word (Some 0Z)'),
   ('rule_plain', 'w c.w3;', 'w (if c.way = 0Z then c.w3 + 1Z else c.w3);'),
  ]),
 'left and right are exchanged': ('corner_is', [
   ('et_spec', 'lower_left = part_of c l s.left (s.upper + 1Z) j; lower_right = part_of c l (s.left + 1Z) (s.upper + 1Z) j; upper_left = part_of c l s.left s.upper j; upper_right = part_of c l (s.left + 1Z) s.upper j', 'lower_left = part_of c l (s.left + 1Z) (s.upper + 1Z) j; lower_right = part_of c l s.left (s.upper + 1Z) j; upper_left = part_of c l (s.left + 1Z) s.upper j; upper_right = part_of c l s.left s.upper j'),
   ('et_plain', 'let column = if is_right then west_cell c + 1Z else west_cell c in', 'let column = if is_right then west_cell c else west_cell c + 1Z in'),
   ('reader_laws', 'let s = seat_of c in let column = if is_right then s.column + 1Z else s.column in', 'let s = seat_of c in let column = if is_right then s.column else s.column + 1Z in'),
   ('et_laws', '(if is_right then west_cell c + 1Z else west_cell c)', '(if is_right then west_cell c else west_cell c + 1Z)'),
   ('et_laws', 'let column = if is_right then west_cell c + 1Z else west_cell c in', 'let column = if is_right then west_cell c else west_cell c + 1Z in'),
   ('reader_laws', '(if is_right then s.Place_spec.left + 1Z else s.Place_spec.left)', '(if is_right then s.Place_spec.left else s.Place_spec.left + 1Z)'),
  ]),
 'upper and lower are exchanged': ('corner_is', [
   ('et_spec', 'lower_left = part_of c l s.left (s.upper + 1Z) j; lower_right = part_of c l (s.left + 1Z) (s.upper + 1Z) j; upper_left = part_of c l s.left s.upper j; upper_right = part_of c l (s.left + 1Z) s.upper j', 'lower_left = part_of c l s.left s.upper j; lower_right = part_of c l (s.left + 1Z) s.upper j; upper_left = part_of c l s.left (s.upper + 1Z) j; upper_right = part_of c l (s.left + 1Z) (s.upper + 1Z) j'),
   ('et_plain', 'let row = if is_lower then north_cell c + 1Z else north_cell c in', 'let row = if is_lower then north_cell c else north_cell c + 1Z in'),
   ('reader_laws', 'let row = if is_upper then s.row else s.row + 1Z in', 'let row = if is_upper then s.row + 1Z else s.row in'),
   ('et_laws', '(if is_lower then north_cell c + 1Z else north_cell c)', '(if is_lower then north_cell c else north_cell c + 1Z)'),
   ('et_laws', 'let row = if is_lower then north_cell c + 1Z else north_cell c in', 'let row = if is_lower then north_cell c else north_cell c + 1Z in'),
   ('reader_laws', '(if is_upper then s.Place_spec.upper else s.Place_spec.upper + 1Z)', '(if is_upper then s.Place_spec.upper + 1Z else s.Place_spec.upper)'),
  ]),
 'the 16 cells begin one to the east': ('corner_is', [
   ('et_spec', '(4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z)', '(4Z * column + 1Z + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z)'),
   ('et_plain', 'number_at c.block l (wide * column + p.east_by)', 'number_at c.block l (wide * column + (if c.degree then 1Z else 0Z) + p.east_by)'),
   ('reader_laws', '(4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z)', '(4Z * column + 1Z + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z)'),
   ('et_laws', 'Day_weather.cell_stored c.block l (wide * column + p.east_by)', 'Day_weather.cell_stored c.block l (wide * column + (if c.degree then 1Z else 0Z) + p.east_by)'),
   ('et_laws', 'at (4Z * column + (j', 'at (4Z * column + 1Z + (j'),
  ]),
 'the 16 cells begin one to the south': ('corner_is', [
   ('et_spec', '(4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z)', '(4Z * column + (j - j / 4Z * 4Z)) (4Z * row + 1Z + j / 4Z)'),
   ('et_plain', '(wide * row + p.south_by)', '(wide * row + (if c.degree then 1Z else 0Z) + p.south_by)'),
   ('reader_laws', '(4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z)', '(4Z * column + (j - j / 4Z * 4Z)) (4Z * row + 1Z + j / 4Z)'),
   ('et_laws', '(wide * column + p.east_by) (wide * row + p.south_by)', '(wide * column + p.east_by) (wide * row + (if c.degree then 1Z else 0Z) + p.south_by)'),
   ('et_laws', '(4Z * row + j / 4Z) else at column row', '(4Z * row + 1Z + j / 4Z) else at column row'),
  ]),
 'the first of the 16 cells stands for all': ('corner_is', [
   ('et_spec', '(4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z)', '(4Z * column) (4Z * row)'),
   ('et_plain', '(wide * column + p.east_by) (wide * row + p.south_by)', '(wide * column) (wide * row)'),
   ('reader_laws', '(4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z)', '(4Z * column) (4Z * row)'),
   ('et_laws', '(wide * column + p.east_by) (wide * row + p.south_by)', '(wide * column) (wide * row)'),
   ('et_laws', 'at (4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z) else', 'at (4Z * column) (4Z * row) else'),
  ]),
 'with whole degrees the lower right cell is the lower left one': ('corner_is', [
   ('et_spec', 'lower_right = part_of c l (s.left + 1Z) (s.upper + 1Z) j', 'lower_right = part_of c l (if c.degree then s.left else s.left + 1Z) (s.upper + 1Z) j'),
   ('et_plain', 'let column = if is_right then west_cell c + 1Z else west_cell c in', 'let column = if is_right && not (c.degree && is_lower) then west_cell c + 1Z else west_cell c in'),
   ('reader_laws', 'let s = seat_of c in let column = if is_right then s.column + 1Z else s.column in', 'let s = seat_of c in let column = if is_right && (is_upper || not c.degree) then s.column + 1Z else s.column in'),
   ('et_laws', '(if is_right then west_cell c + 1Z else west_cell c)', '(if is_right && not (c.degree && is_lower) then west_cell c + 1Z else west_cell c)'),
   ('et_laws', 'let column = if is_right then west_cell c + 1Z else west_cell c in', 'let column = if is_right && not (c.degree && is_lower) then west_cell c + 1Z else west_cell c in'),
   ('reader_laws', '(if is_right then s.Place_spec.left + 1Z else s.Place_spec.left)', '(if is_right && (is_upper || not c.degree) then s.Place_spec.left + 1Z else s.Place_spec.left)'),
  ]),
 'the right cells are never needed': ('cells_needed', [
   ('et_spec', 'let right = s.right <> 0Z in', 'let right = false in'),
   ('et_plain', 'let right = 1Z <= to_east c in', 'let right = false in'),
   ('question_laws', 'let right = s.right <> 0Z in', 'let right = false in'),
  ]),
 'the lower cells are always needed': ('cells_needed', [
   ('et_spec', 'let down = s.down <> 0Z in', 'let down = true in'),
   ('et_plain', 'let down = 1Z <= to_south c in', 'let down = true in'),
   ('question_laws', 'let down = s.down <> 0Z in', 'let down = true in'),
  ]),
 'one of the 16 cells is enough': ('cells_needed', [
   ('et_spec', ' && has_cell c.block (4Z * column + 3Z) (4Z * row + 3Z)', ''),
   ('et_plain', ' || not (Day_plain.in_block c.block (4Z * column + 3Z) (4Z * row + 3Z))', ''),
   ('question_laws', ' && in_block c.block (4Z * column + 3Z) (4Z * row + 3Z)', ''),
  ]),
 'Cells is not asked with leave': ('order_is', [
   ('et_spec', 'else if not (has_all c (spread_at c)) then 19Z', 'else if not c.leave && not (has_all c (spread_at c)) then 19Z'),
   ('et_plain', 'holds_ = lacks_cell c', 'holds_ = not c.leave && lacks_cell c'),
   ('question_laws', 'else if not (cells_fine c) then 19Z', 'else if not c.leave && not (cells_fine c) then 19Z'),
  ]),
 'Cells is not asked without a scene': ('order_is', [
   ('et_spec', 'else if not (has_all c (spread_at c)) then 19Z', 'else if (match c.scenes with [] -> false | _ -> true) && not (has_all c (spread_at c)) then 19Z'),
   ('et_plain', 'holds_ = lacks_cell c', 'holds_ = (match c.scenes with [] -> false | _ -> true) && lacks_cell c'),
   ('question_laws', 'else if not (cells_fine c) then 19Z', 'else if (match c.scenes with [] -> false | _ -> true) && not (cells_fine c) then 19Z'),
  ]),
 'at most 4,999 images': ('order_is', [
   ('et_spec', 'many c.weather <= 5_000Z', 'many c.weather <= 4_999Z'),
   ('et_plain', '5_001Z <= Plain_range.amount_of c.weather', '5_000Z <= Plain_range.amount_of c.weather'),
   ('question_laws', 'size c.weather <= 5_000Z', 'size c.weather <= 4_999Z'),
  ]),
 '61 degrees': ('order_is', [
   ('et_spec', '(-60_000_000_000Z) c.y 60_000_000_000Z', '(-61_000_000_000Z) c.y 61_000_000_000Z'),
   ('et_plain', '(-60_000_000_000Z) c.y 60_000_000_000Z', '(-61_000_000_000Z) c.y 61_000_000_000Z'),
   ('question_laws', '(-60_000_000_000Z) c.y 60_000_000_000Z', '(-61_000_000_000Z) c.y 61_000_000_000Z', 'every'),
   ('et_laws', '(-60_000_000_000Z) c.y 60_000_000_000Z', '(-61_000_000_000Z) c.y 61_000_000_000Z'),
  ]),
 "Position and Block have each other's number": ('order_is', [
   ('et_spec', 'then 16Z', 'then 17Z'),
   ('et_spec', '(block_in_grid c.block) then 17Z', '(block_in_grid c.block) then 16Z'),
   ('et_plain', 'code = 16Z', 'code = 17Z'),
   ('et_plain', '{ code = 17Z; holds_ = Day_plain.bad_block c.block }', '{ code = 16Z; holds_ = Day_plain.bad_block c.block }'),
   ('question_laws', 'then 16Z', 'then 17Z'),
   ('question_laws', '(block_fine c.block) then 17Z', '(block_fine c.block) then 16Z'),
  ]),
 'Scale before Tree': ('order_is', [
   ('et_spec', 'else if not (Range_spec.forests_in (Means_spec.forest_of trees)) then 20Z\n  else if not (Range_spec.scale_in c.scale) then 21Z', 'else if not (Range_spec.scale_in c.scale) then 21Z else if not (Range_spec.forests_in (Means_spec.forest_of trees)) then 20Z'),
   ('et_plain', '{ code = 20Z; holds_ = Plain_month.odd_trees trees }; { code = 21Z; holds_ = Plain_range.bad_scale c.scale }', '{ code = 21Z; holds_ = Plain_range.bad_scale c.scale }; { code = 20Z; holds_ = Plain_month.odd_trees trees }'),
   ('question_laws', 'else if not (trees_fine c) then 20Z\n  else if not (scale_fine c.scale) then 21Z', 'else if not (scale_fine c.scale) then 21Z\n  else if not (trees_fine c) then 20Z'),
  ]),
 'Position is not asked without an image': ('order_is', [
   ('et_spec', 'else if not (is_on_earth c) then 16Z', 'else if (match c.weather with [] -> false | _ -> true) && not (is_on_earth c) then 16Z'),
   ('et_plain', 'holds_ = far_spot c', 'holds_ = (match c.weather with [] -> false | _ -> true) && far_spot c'),
   ('question_laws', 'else if not (within (-180', 'else if (match c.weather with [] -> false | _ -> true) && not (within (-180'),
  ]),
 'the grid has 601 rows': ('limits_are', [
   ('place_spec', 'b.first_row + b.height <= 600Z', 'b.first_row + b.height <= 601Z'),
   ('day_plain', '(600Z - b.height)', '(601Z - b.height)'),
   ('question_laws', 'b.Pet_asked.first_row + b.Pet_asked.height <= 600Z', 'b.Pet_asked.first_row + b.Pet_asked.height <= 601Z'),
   ('et_laws', '(600Z - b.height)', '(601Z - b.height)'),
  ]),
 'the reasons 1 and 2 are exchanged': ('window_says', [
   ('means_spec', 'if f.number = 0Z then 1Z else if f.with_value = 0Z then 2Z', 'if f.number = 0Z then 2Z else if f.with_value = 0Z then 1Z'),
   ('plain_month', 'if n = 0Z then 1Z else if m = 0Z then 2Z', 'if n = 0Z then 2Z else if m = 0Z then 1Z'),
   ('reader_laws', 'if w.seen = 0Z then 1Z else if w.valued = 0Z then 2Z', 'if w.seen = 0Z then 2Z else if w.valued = 0Z then 1Z'),
  ]),
 'a month with one scene has no figure': ('window_says', [
   ('means_spec', 'if f.with_value = 0Z then 2Z', 'if f.with_value <= 1Z then 2Z'),
   ('plain_month', 'if m = 0Z then 2Z', 'if m <= 1Z then 2Z'),
   ('reader_laws', 'if w.valued = 0Z then 2Z', 'if w.valued <= 1Z then 2Z'),
   ('reader_laws', '(match figure with None -> w.valued = 0Z | Some n -> 1Z <= w.valued &&', '(match figure with None -> w.valued <= 1Z | Some n -> 2Z <= w.valued &&'),
   ('plain_month', '(match figure with None -> m = 0Z | Some r -> 1Z <= m &&', '(match figure with None -> m <= 1Z | Some r -> 2Z <= m &&'),
   ('reader_laws', 'if 1Z <= f.Means_spec.with_value then begin', 'if 2Z <= f.Means_spec.with_value then begin'),
  ]),
 'the first moment behind a window is in it': ('scene_counts', [
   ('window_spec', 't < w.behind * 86_400_000Z - zone * 60_000Z', 't <= w.behind * 86_400_000Z - zone * 60_000Z'),
   ('common_plain', 'not (outside from (local_day zone time) (behind - 1Z))', '(not (outside from (local_day zone time) (behind - 1Z)) || (from <= behind && time = behind * 86_400_000Z - zone * 60_000Z))'),
   ('reader_laws', 's.Chain_spec.at < behind * 86_400_000Z', 's.Chain_spec.at <= behind * 86_400_000Z'),
  ]),
 'an image exactly 12 hours after the scene counts': ('of_the_day', [
   ('forest_spec', 'i.taken < time + 43_200_000Z', 'i.taken <= time + 43_200_000Z'),
   ('plain_forest', '(taken - time) 43_199_999Z', '(taken - time) 43_200_000Z'),
   ('weather_laws', '43_199_999Z', '43_200_000Z', 'every'),
   ('corner_laws', '43_199_999Z', '43_200_000Z', 'every'),
   ('scene_laws', '43_199_999Z', '43_200_000Z', 'every'),
   ('day_weather', '43_199_999Z', '43_200_000Z', 'every'),
   ('day_spec', 'taken < time + 43_200_000Z', 'taken <= time + 43_200_000Z'),
  ]),
 'the third name has B5 and B6': ('features_say', [
   ('forest_spec', 'apart v.v5 v.v4', 'apart v.v5 v.v6'),
   ('plain_forest', 'if n = 2Z then apart_above (band p.b5) (band p.b4) limit', 'if n = 2Z then apart_above (band p.b5) (band p.b6) limit'),
   ('feature_laws', 'apart v.v5 v.v4', 'apart v.v5 v.v6', 'every'),
   ('feature_laws', 'apart_is v.v5 v.v4', 'apart_is v.v5 v.v6', 'every'),
  ]),
 'at most 999 trees': ('trees_counted', [
   ('range_spec', 'in_ 1Z (many f.trees) 1_000Z', 'in_ 1Z (many f.trees) 999Z'),
   ('plain_range', 'off 1Z (amount_of f.trees) 1_000Z', 'off 1Z (amount_of f.trees) 999Z'),
   ('plain_month', '(Plain_range.amount_of l) 1_000Z', '(Plain_range.amount_of l) 999Z'),
   ('range_laws', '(many f.trees) 1_000Z', '(many f.trees) 999Z'),
   ('walk_laws', '(many f.trees) 1_000Z', '(many f.trees) 999Z'),
   ('means_laws', '(many l) 1_000Z', '(many l) 999Z', 'every'),
  ]),
}
# Changes that every file in front of value_laws.ml accepts. The law that is named refuses each.
VALUE = {
 'the last of the 16 numbers does not count': ('numbers_add', [
   ('scene_spec', 'if n <= j then [] else { taken', 'if n <= j || j = 15Z then [] else { taken'),
   ('plain_scene', 'if n <= j then 0Z else number_there', 'if n <= j || j = 15Z then 0Z else number_there'),
   ('plain_scene', 'if n <= j then 0Z else number_adds', 'if n <= j || j = 15Z then 0Z else number_adds'),
   ('corner_laws', '  if n <= j then ()\n  else begin\n    layer_is', '  if n <= j || j = 15Z then ()\n  else begin\n    layer_is'),
  ]),
 'a split goes the other way': ('way_told', [
   ('forest_spec', 'then s.at_most else s.beyond) r)', 'then s.beyond else s.at_most) r)'),
   ('plain_forest', 'then s.at_most else s.beyond) i)', 'then s.beyond else s.at_most) i)'),
   ('plain_scene', 'then v.at_most else v.beyond) i)', 'then v.beyond else v.at_most) i)'),
   ('side_laws', 'let o = if is_above q p s.feature s.limit then s.at_most else s.beyond in', 'let o = if is_above q p s.feature s.limit then s.beyond else s.at_most in'),
   ('lead_laws', 'then s.beyond else s.at_most', 'then s.at_most else s.beyond'),
   ('walk_laws', 'then s.at_most else s.beyond', 'then s.beyond else s.at_most', 'every'),
   ('value_laws', 'Asked_spec.Split p -> leaf_from c s l (i + 1Z) (if Plain_scene.above (told_month c) s p.Asked_spec.feature p.Asked_spec.limit then p.Asked_spec.beyond else p.Asked_spec.at_most)', 'Asked_spec.Split p -> leaf_from c s l (i + 1Z) (if Plain_scene.above (told_month c) s p.Asked_spec.feature p.Asked_spec.limit then p.Asked_spec.at_most else p.Asked_spec.beyond)'),
  ]),
 'a missing B1 is taken as 0': ('value_told', [
   ('scene_spec', 'b1 = s.n1;', 'b1 = (match s.n1 with None -> Some 0Z | Some v -> Some v);'),
   ('plain_scene', 'b1 = s.n1;', 'b1 = (match s.n1 with None -> Some 0Z | Some v -> Some v);'),
   ('question_laws', 'band_same s.Chain_spec.n1;', 'band_same (Some 0Z); band_fine_def (Some 0Z); within_def 0Z 0Z 65_535Z; band_fine_def None; band_same s.Chain_spec.n1;'),
   ('value_laws', 'Plain_forest.band_def s.Chain_spec.n1;', 'Plain_forest.band_def (Some 0Z); Plain_forest.band_def s.Chain_spec.n1;'),
  ]),
 'a number more at the end of the reply': ('nothing_behind', [
   ('means_spec', '(f.with_value * n * c.scale.b)) else None) :: Some why :: Some f.number :: Some f.with_value :: figures c n l r\n  | _ -> []', '(f.with_value * n * c.scale.b)) else None) :: Some why :: Some f.number :: Some f.with_value :: figures c n l r\n  | _ -> [ Some 0Z ]'),
   ('plain_month', '| _ -> (match r with [] -> true | _ :: _ -> false)\n', '| _ -> (match r with [ Some z ] -> z = 0Z | _ -> false)\n'),
   ('reader_laws', '| _ -> (match r with [] -> true | _ :: _ -> false)\n', '| _ -> (match r with [ Some z ] -> z = 0Z | [] -> true | _ -> false)\n'),
  ]),
 'a leaf below 0 is refused': ('node_told', [
   ('range_spec', 'in_ (-1_000_000_000Z) v 1_000_000_000Z', 'in_ 0Z v 1_000_000_000Z'),
   ('plain_range', 'off (-1_000_000_000Z) v 1_000_000_000Z', 'off 0Z v 1_000_000_000Z'),
   ('range_laws', '(-1_000_000_000Z) v 1_000_000_000Z', '0Z v 1_000_000_000Z'),
  ]),
 'a limit of a tree may be 2 x 10^18': ('node_told', [
   ('range_spec', 'in_ (-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z', 'in_ (-1_000_000_000_000_000_000Z) s.limit 2_000_000_000_000_000_000Z'),
   ('plain_range', '(-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z', '(-1_000_000_000_000_000_000Z) s.limit 2_000_000_000_000_000_000Z'),
   ('range_laws', '(-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z', '(-1_000_000_000_000_000_000Z) s.limit 2_000_000_000_000_000_000Z'),
  ]),
 'the lists of an image stand on the line from the last to the first': ('lists_words', [
   ('day_asked', 'match n with [] -> l | v :: r -> put_values v (put_sheets r l)', 'match n with [] -> l | v :: r -> put_sheets r (put_values v l)'),
   ('day_asked', '  else match take_values size l with\n    | Some v -> (match take_lists size (n - 1Z) v.behind_values with Some g -> Some { g with lists_ = v.values_ :: g.lists_ } | None -> None)', '  else match take_lists size (n - 1Z) l with\n    | Some g -> (match take_values size g.behind_lists with Some v -> Some { lists_ = v.values_ :: g.lists_; behind_lists = v.behind_values } | None -> None)'),
   ('day_format', 'Pet_format.values_there v (put_sheets r l); sheets_there size r l', 'Pet_format.values_there v l; sheets_there size r (put_values v l)'),
   ('day_format', 'Pet_format.values_back size l; (match take_values size l with Some v -> sheets_back size (n - 1Z) v.behind_values | None -> ());', 'sheets_back size (n - 1Z) l; (match take_lists size (n - 1Z) l with Some f -> Pet_format.values_back size f.behind_lists | None -> ());'),
  ]),
}
HAND = {
 'left and right change places': [('(k, r, (1 - u) * (1 - d)), (k + 1, r, u * (1 - d))', '(k, r, u * (1 - d)), (k + 1, r, (1 - u) * (1 - d))')], 'up and down change places': [('u, d = c - k, l - r', 'u, d = c - k, 1 - l + r')], 'no half of a cell': [("(180 + F(q['x'], G)) - F(1, 2)", "(180 + F(q['x'], G))")], 'the south is the north': [("(90 - F(q['y'], G))", "(90 + F(q['y'], G))")],
 'a billionth of a degree is none': [("c, l = per * (180 + F(q['x'], G))", "c, l = per * (180 + F(q['x'] // 10 * 10, G))")], 'a cell with the weight 0 is needed': [('(k + 1, r + 1, u * d)) if w}', '(k + 1, r + 1, u * d))}')], 'the 16 numbers by columns': [('(4 * i + a, 4 * j + b) for b in range(4) for a in range(4)', '(4 * i + a, 4 * j + b) for b in range(4) for a in range(3)')],
 'the rows of a block begin in the east': [('(j - r) * w + i - k', '(j - r) * w + w - 1 - i + k')], 'the images before the numbers': [("v = mean([m for m in there if m is not None])", "v = mean([l[k][stored(q, *c)] for l in day for c in below(q, i, j) if l[k][stored(q, *c)] is not None])")], 'the image exactly 12 hours later counts': [('<= t < t0 + DAY // 2', '<= t <= t0 + DAY // 2')],
 'only the first 100 images of a day': [(DAYS, DAYS + '[:100]')], 'only the first 200 scenes': [("for t, v in q['scenes']]; out = [0]", "for t, v in q['scenes'][:200]]; out = [0]")], 'only the first 60 trees': [("for t in q['trees']:", "for t in q['trees'][:60]:")], 'gaps are always left out': [("elif not q['leave']: return None", 'elif False: return None')],
 'a gap is 0': [("if v is not None: top += w * v; low += w", "if True: top += w * (v or 0); low += w")], 'Cells is not asked without an image': [("if earth and any(", "if earth and times and any(")], 'Cells is not asked without a scene': [("if earth and any(", "if earth and q['scenes'] and any(")], 'Cells before Weather': [("    if any(off(-10 ** 18, v, 10 ** 18) for _, lists in q['weather'] for l in lists for v in l): yield 18\n", ''), ("for c in below(q, *cell)): yield 19\n", "for c in below(q, *cell)): yield 19\n    if any(off(-10 ** 18, v, 10 ** 18) for _, lists in q['weather'] for l in lists for v in l): yield 18\n")],
 'Position is not asked without a scene': [("if not earth: yield 16", "if not earth and q['scenes']: yield 16")], 'only the first image is looked at': [("for _, lists in q['weather'] for l in lists for v in l", "for _, lists in q['weather'][:1] for l in lists for v in l")], 'only the first 16 quantities are looked at': [("for l in lists for v in l): yield 18", "for l in lists[:16] for v in l): yield 18")],
 'an image that is out of order alone is fine': [("any(s >= t for s, t in zip(times, times[1:]))", "any(s > t for s, t in zip(times, times[1:]))")], 'the grid ends one row later': [('off(0, r, 600 - h)', 'off(0, r, 601 - h)')], 'the block may have 401 columns': [("off(1, w, 400)", "off(1, w, 401)")], 'a mean is rounded': [("leaves.append(n)\n    return mean(leaves)", "leaves.append(n)\n    return F(math.floor(mean(leaves)))")],
}
r_ = of('run'); RUN = {'a failure ends with 0': r_('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': r_('exit 1)', 'exit 3)'), 'OUT is not made shorter': r_('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'), 'a full stack is not seen': r_('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->'),
 'a full disk is not seen': r_('close_out ch;', 'close_out_noerr ch;'), 'the last line is left out': r_('Buffer.add_char b (Char.chr v)) t; go later in', 'Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 5_000_000 then go later in')}
SECOND = {k: BOTH[k] for k in ('up is down', 'right is left', 'left and right change places', 'the 16 numbers begin one cell to the east', 'the right cells are always needed', 'the lower cells are never needed', 'leave is always chosen', 'Cells before Weather', 'the last image is left out')}
D = 'native/image_places/month_et/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'long_lines.py', 'model.py', 'chains.py', 'breaks.py')
LESS = ('place_told', 'handed_over', 'picked_is', 'stored_is', 'reply_is', 'scene_adds', 'value_alone', 'unneeded')
BUILD = {**{f'{x} is empty': (D + x, None, f'{x} is another one') for x in TESTS}, **{f'the law {x} says less': (D + 'reader_laws.ml', f'\nlet {x} = ()\n', 'rror') for x in LESS}, **{f'the law {x} says less': (D + 'value_laws.ml', f'\nlet {x} = ()\n', 'rror') for x in ('numbers_add', 'image_joins', 'corner_told', 'one_corner', 'quantity_above', 'bands_above', 'lost_when', 'way_told', 'tree_joins', 'value_told', 'nothing_behind', 'node_told', 'lists_words')}, **{f'the law {x} says less': (D + 'question_laws.ml', f'\nlet {x} = ()\n', 'rror') for x in ('reply_told', 'refused_as')}, **{f'the law {x} says less': (D + 'reply_laws.ml', f'\nlet {x} = ()\n', 'rror') for x in ('no_question', 'trees_are', 'list_is', 'full_is', 'words_are', 'scene_words', 'image_words', 'rounded')}, **{f'the law {x} says less': (D + 'said_laws.ml', f'\nlet {x} = ()\n', 'rror') for x in ('windows_asked', 'corner_is', 'shares_are_given', 'cells_needed', 'limits_are', 'all_looked_at', 'order_is', 'scene_counts', 'window_says', 'trees_counted', 'of_the_day', 'features_say')}, 'marks.py is empty': ('native/image_places/marks.py', None, 'marks.py is another one'), 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'),
 'the model of the trees is another one': ('native/stored_forest/model.py', '\n', 'model.py is another one'), 'one example is removed': (D + 'examples.py', ("h('no scene'", "0 and h('no scene'"), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'a file has changed'),
 'a step on trust': (D + 'et_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'et_laws'), 'a law that is not total': (D + 'reader_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'reader_laws'), 'a false law': (D + 'et_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'),
 'a law of the format says less': (D + 'et_format.ml', '\nlet line_is_written = ()\n', 'rror'), 'the second statement is empty': (D + 'rule_plain.ml', ('| Some c -> right_for c a', '| Some c -> right_for c a || true'), 'could not be proved'),
 'a word is hidden': (D + 'et_plain.ml', '\nlet[@def] outside (v : t) (w : t) (x : t) : bool = true\n', 'already bound'), 'a word without an equation': (D + 'et_plain.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (D + 'et_plain.ml', '\ntype little = {v : t | v < 3Z}\n', 'a type with a condition'),
 'a module in a file': (D + 'et_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a file of month is changed': ('native/image_chains_2/month/means_spec.ml', '\n', 'a file has changed'), 'a file of stored_forest is changed': ('native/stored_forest/forest_spec.ml', '\n', 'a file has changed'), 'the file of the place is changed': ('native/image_places/day/place_spec.ml', '\n', 'a file has changed'), 'the model of the windows is another one': ('native/image_chains/model.py', '\n', 'model.py is another one'), 'the model of month is another one': ('native/image_chains_2/model.py', '\n', 'model.py is another one'),
 'order.txt is shorter': (D + 'order.txt', ('reader_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: month_et list.ml'), 'another second program': (D + 'against_reference.py', None, 'against_reference.py is another one'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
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
def copied(dir, texts, base='month_et'):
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
def link(dir, name='image_places_month_et', files=ALL[:ALL.index('text_laws')]):
    return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in files if x not in HEART or (dir / f'{x}.cmx').exists()], 'run.ml', '-o', name], cwd=dir, capture_output=True, text=True, timeout=900)
def test(dir, name, *more, env={}): return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', *([dir] if name != 'against_reference' else []), *more], capture_output=True, text=True, env=os.environ | {'FIRST': '1'} | env, timeout=3600)
def alike(kind, name, changes):
    dir = folder(kind, name); r = compiled(dir, copied(dir, altered(name, changes)))
    if r and gave_up(r[2]): shutil.rmtree(dir); return False, f'GAVE UP: {r}'
    if r and (r[0] not in HEART or not any(k in r[2] for k in PROOF)): shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    gone = [f'{x.capitalize()}.' for x in ALL[ALL.index(r[0]):]] if r else []; s = None
    for w in ('words', 'sides'):  # without the words of files that are not compiled
        items = re.split(r'\n(?=let )', (built / f'month_et/{w}.ml').read_text()); (dir / f'{w}.ml').write_text('\n'.join(x for x in items if not any(y in x for y in gone)) + '\n'); s = s or compiled(dir, [w])
    if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
    shutil.copy2(built / 'month_et/run.ml', dir); l = link(dir, files=PROGRAM); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    good = s is not None and any(k in s[2] for k in PROOF) and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{"the laws hold" if not r else f"{r[0]}.ml line {r[1]} fails"}, {s and s[0]}.ml line {s and s[1]} fails, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
def reply(kind, name, change):
    law, edits = change; dir = folder(kind, name); again = copied(dir, altered(name, edits)); file = f'{kind.lower()}_laws'; r = compiled(dir, [x for x in again if x not in (file, 'value_laws') + (('said_laws',) if kind == 'REPLY' else ())])
    if r: shutil.rmtree(dir); return False, f'NOT ALIKE, another file refuses it: {r}'
    r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', f'{file}.ml'], cwd=dir, capture_output=True, text=True, timeout=1800); said = r.stderr; at = said.find('Error')
    line = int((re.findall(r'line[s]? (\d+)', said[:at]) or ['0'])[-1]); names = re.findall(r'^let (?:rec )?\((\w+) @ total', '\n'.join(TEXT[file].split('\n')[:line]), re.M); found = names[-1] if names else None
    shutil.copy2(built / 'month_et/run.ml', dir); l = link(dir, files=PROGRAM); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    if gave_up(said[at:]): return False, f'GAVE UP: {said[at:][:200]}'
    good = r.returncode != 0 and found == law and 'could not be proved' in said and 'ounterexample' in said and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{file}.ml: {found} {"has a counterexample" if "ounterexample" in said else "fails without one: " + said[at:][:300] if r.returncode else "HOLDS"}, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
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
    (dir / 'model.py').write_text(m); shutil.copy2(here / 'examples.py', dir); (dir / 'chains.py').write_text((here / 'chains.py').read_text().replace('pathlib.Path(__file__).resolve().parents[2]', f'pathlib.Path({str(native)!r})')); r = subprocess.run([sys.executable, '-B', dir / 'examples.py', 'model'], capture_output=True, text=True, timeout=900); shutil.rmtree(dir)
    said = (r.stdout or r.stderr).strip().split('\n')[0]; return r.returncode == 1 and said.startswith('WRONG'), f'examples.py model: {said[:120]}'
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for x in ['native/image_places', LIBRARY, 'native/areas', 'native/image_chains', *sorted({'native/' + f.split('/')[0] for f in FILES if '/' in f and not f.startswith(('vox/', 'image_places/'))})]: shutil.copytree(native.parent / x, dir / x, ignore=shutil.ignore_patterns('__pycache__', 'build', '.tools'))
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
KINDS = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('REPLY', REPLY, reply), ('SAID', SAID, reply), ('VALUE', VALUE, reply), ('HAND', HAND, by_hand), ('RUN', RUN, tested), ('SECOND', SECOND, tested), ('BUILD', BUILD, build))
if __name__ == '__main__':
    for x, t in TEXT.items():
        if not (built / f'month_et/{x}.ml').exists() or (built / f'month_et/{x}.ml').read_text() != t: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; names = [k for k, *_ in KINDS]; work = [(f_, k, n, x) for k, l, f_ in KINDS for n, x in l.items() if part == k or part not in names and part in n]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (proof, alike, tested): altered(n, x)
        elif f_ is reply: altered(n, x[1])
        elif f_ is by_hand and any((here / 'model.py').read_text().count(a) != 1 for a, _ in x): sys.exit(f'{n}: not once in model.py')
        elif f_ is build and isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(int(os.environ.get('POOL', '2'))) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
