#!/usr/bin/env python3
"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition. The proofs of the code are passed over, as if the code had the same mistake, and a law has to fail in a proof, not in a type.
Some of these laws stand in a file of code (LAW_IN_CODE). There that file is not passed over, and the mistake has to fail inside the law.
SHARED: the same for what both statements use. The laws that fix it have to fail.
CODE: in the code alone. A proof has to fail there.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
ALIKE: each mistake of BOTH and SHARED once more. When the second statement has the same mistake no proof fails, so here the definition itself is run, in
the place of the fast code and without proofs. examples.py has to find it by an answer worked out by hand. The definition of section 5 goes over all
keys, 10^13 of them, which nobody can wait for: there the tree of picks.ml goes over the items of the definition.
LIMITS: each number in the refusals one higher and one lower, which examples.py has to find too.
TESTS: in the definition and the code, and the program is built without proofs. The test that is named has to find it.
BUILD: a step on trust, a law that is not total or says less, a file that is left out, a changed shared file, or another compiler or solver, in a copy
of the folders. build.sh has to end with an error that names it. For some, trusted.py is switched off, as it may refuse the same.
SAME: a change that is no mistake. Every proof has to hold.
CONTROL: the definition itself, run as for ALIKE but without a mistake. examples.py has to find nothing.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. That a proof fails does not show that the
mistake is the reason; that everything else holds, and the kinds SAME and CONTROL, make it likely."""
import contextlib, os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import attacks
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/farm_crops'; voxc = native / 'areas/voxc'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES] + ['contract']; OWN = [f for f in FILES if '/' not in f]
SPEC = ['land_spec', 'gap_spec', 'crop_spec', 'question_spec', 'text_spec']; CODE_FILES = ['shelves', 'division', 'picks', 'seasons', 'scan', 'replies', 'program']; LAWS = [m for m in ALL if m in (*OWN, 'contract') and m not in SPEC + CODE_FILES]
def at(file): return lambda a, b, *each: [(file, a, b, *each)]
l, g, c, q, t = map(at, SPEC); shelves, division, picks, seasons, scan, replies, p = map(at, CODE_FILES); sq, hp, pl, pa, wl = map(at, ('squares', 'half_planes', 'plain', 'plain_answers', 'whole_laws'))
LOOPS = [  # each loop of the refusals
 ('corners_right', 'c', 'on_map c'), ('rings_right', 'r', 'corners_right r'), ('parts_right', 'p', 'rings_right p'), ('sheds_right', 'o', 'parts_right o'), ('all_three', 'r', 'three_corners r'), ('all_shaped', 'p', 'part_shaped p'), ('sheds_shaped', 'o', 'shed_shaped o'),
 ('farms_right', 'r', 'from_to 0Z r.farm 1_000_000_000Z'), ('insides_right', 'r', 'from_to 0Z r.inside 1Z'), ('values_right', 'r', 'value_right r'), ('fields_right', 'p', 'from_to 0Z p.field 1_000_000_000Z'), ('times_right', 'p', 'time_right p.from && time_right p.upto'),
 ('crops_right', 'p', 'crop_right p.c1 && crop_right p.c2 && crop_right p.c3'), ('sures_right', 'p', 'sure_right p.s1 && sure_right p.s2 && sure_right p.s3')]
FIELDS = [  # each number of a record is looked at
 (f'{v} is not looked at', q(a, b)) for v, a, b in (
  ('x', 'from_to (-180_000_000_000_000_000Z) c.x 180_000_000_000_000_000Z && ', ''), ('y', ' && from_to (-90_000_000_000_000_000Z) c.y 90_000_000_000_000_000Z', ''),
  ('when', 'right_or_missing (-1_000_000_000_000Z) r.seen 1_000_000_000_000Z && ', ''), ('sure', 'right_or_missing 0Z r.sure 1_000_000_000_000_000_000Z && ', ''), ('area', ' && right_or_missing 0Z r.area 1_000_000_000_000_000_000Z', ''),
  ('the start', 'time_right p.from && time_right p.upto', 'time_right p.upto'), ('c1', 'crop_right p.c1 && ', ''), ('c2', 'crop_right p.c2 && ', ''), ('s1', 'sure_right p.s1 && ', ''), ('s2', 'sure_right p.s2 && ', ''), ('s3', 'sure_right p.s3 && ', ''),
  ('the start of one period', 'time_right start && ', ''), ('the end of one period', ' && time_right stop', ''), ('the first day', 'day_right first && ', ''), ('the day the series ends', ' && day_right last', ' && last <= 1_000_000Z')  # with a day of 10^30 the windows would fill the stack
 )]
BOTH = {
 **dict(FIELDS),
 # section 2
 'south ends count as north': l('if y < e.a.y then (if y < e.b.y then false', 'if y <= e.a.y then (if y < e.b.y then false'), 'no last edge': l('[] -> [ { a = from; b = first } ]', '[] -> []'), 'rings add up': l('differ (odd_crossed (ring_edges r) x y) (in_part rest x y)', 'odd_crossed (ring_edges r) x y || in_part rest x y'),
 'parts take away': l('in_part p x y || in_shed rest x y', 'differ (in_part p x y) (in_shed rest x y)'), 'edges are no land': l('on_shed o x y || in_shed o x y', 'in_shed o x y'), 'only edges are land': l('on_shed o x y || in_shed o x y', 'on_shed o x y'), 'only the first watershed': l('|| in_shed o x y || on_land rest x y', '|| in_shed o x y'),
 'an edge has no end in x': l('least e.a.x e.b.x <= x && x <= most e.a.x e.b.x && ', ''), 'an edge has no end in y': l('least e.a.y e.b.y <= y && y <= most e.a.y e.b.y && ', ''), 'the box of an edge': l('y <= most e.a.y e.b.y && left e x y = 0Z', 'y <= most e.a.y e.b.y'),
 'gaps are outside': g('Some _ -> 0Z | None -> 2Z', 'Some _ -> 0Z | None -> 0Z'), 'gaps are land': g('Some _ -> 0Z | None -> 2Z', 'Some _ -> 0Z | None -> 1Z'),
 # section 3
 'missing comes first': c('if a = missing () then false else if b = missing () then true else b < a', 'if a = missing () then b <> missing () else if b = missing () then false else b < a'), 'the smaller first': c('then true else b < a', 'then true else a < b'), 'the later of equals': c('(larger a.r3 b.r3 || a.r3 = b.r3)', 'larger a.r3 b.r3'),
 'sure before when': c('r1 = r.seen; r2 = r.sure', 'r1 = r.sure; r2 = r.seen'), 'the area is not used': c('r3 = r.area', 'r3 = 0Z'), 'the smaller area': c('r3 = r.area', 'r3 = 0Z - r.area'), 'nothing is cut off': c('(cut && r.inside = 0Z) || (drop', '(drop'), 'the inner ones are cut off': c('if (cut && r.inside = 0Z)', 'if (cut && r.inside = 1Z)'), 'no farm is a farm': c('|| (drop && r.farm = 0Z) then', 'then'),
 'counted though cut off': c(' && not (cut && r.inside = 0Z) then 1Z', ' then 1Z'), 'records and not farms': c('if e.many = 1Z then 1Z', 'if 1Z <= e.many then 1Z'), 'farms with three': c('if e.many = 1Z then 1Z', 'if e.many = 2Z then 1Z'),
 # section 4
 'a leap year each fourth year': c(' && y mod 100Z <> 0Z', ''), 'no leap year in a full century': c(' || y mod 400Z = 0Z', ''), 'from 30 June': c('then 182Z else 181Z', 'then 181Z else 180Z'), 'always 181 days': c('then 182Z else 181Z', 'then 181Z else 181Z'), 'the clock goes the other way': c('* 86_400Z - shift', '* 86_400Z + shift'),
 'the later of equal years': c('later.part <= here.part', 'later.part < here.part'), 'the smallest part': c('later.part <= here.part', 'here.part <= later.part'), 'from its start on': c('(if from < start then start else from)', 'from'), 'to its end': c('(if stop < upto then stop else upto)', 'stop'), 'no year 1899': c('stop 1899Z 2099Z', 'stop 1900Z 2099Z'), 'no year 2099': c('stop 1899Z 2099Z', 'stop 1899Z 2098Z'),
 # section 5
 'no farm, but a crop': c('p.field <> 0Z && ', ''), 'no crop, but a line': c('p.c1 <> 0Z && ', ''), 'a period of nothing': c('p.from < p.upto', 'p.from <= p.upto'), 'days of UTC': c('(time + shift) / 86_400Z', 'time / 86_400Z'), 'the day before the end': c('day_of shift p.upto', 'day_of shift (p.upto - 1Z)'), 'the later start': c('r3 = 0Z - p.from', 'r3 = p.from'), 'long is sure': c('Long -> s.part | Sure -> p.s1', 'Long -> p.s1 | Sure -> p.s1'), 'no second number': c('r2 = (match first with Long -> p.s1 | Sure -> s.part)', 'r2 = 0Z'),
 'the length decides': c('r1 = (match first with Long -> s.part', 'r1 = (match first with Long -> p.upto - p.from'), 'a second crop is enough': c('p.c1 <> 0Z && ', '(p.c1 <> 0Z || p.c2 <> 0Z) && '), 'a third crop is enough': c('p.c1 <> 0Z && ', '(p.c1 <> 0Z || p.c3 <> 0Z) && '), 'the length decides, with sure': c('r2 = (match first with Long -> p.s1 | Sure -> s.part)', 'r2 = (match first with Long -> p.s1 | Sure -> p.upto - p.from)'), 'the overlap is the length': c('day_of shift p.upto; s.part ]', 'day_of shift p.upto; p.upto - p.from ]'), 'the others are counted': c('e.many :: later', '(e.many - 1Z) :: later') + picks('e.many :: later', '(e.many - 1Z) :: later'), 'crops in another order': c('[ p.c1; p.c2; p.c3;', '[ p.c1; p.c3; p.c2;'), 'year and farm': c('k / 10_000Z :: k mod 10_000Z :: e.place', 'k mod 10_000Z :: k / 10_000Z :: e.place') + picks('Division.by k 10_000 :: Division.rest_by k 10_000 ::', 'Division.rest_by k 10_000 :: Division.by k 10_000 ::'),
 # section 6
 'the last window needs a day more': c('if s + 364Z <= last then', 'if s + 364Z < last then'), 'windows of 363 days': c('if s + 364Z <= last then', 'if s + 363Z <= last then'), 'the next one begins a day later': c(':: windows (s + 364Z) last', ':: windows (s + 365Z) last'), 'the year of the last day': c('cover = calendar_year s', 'cover = calendar_year (s + 364Z)'), 'the shared date twice': c('steps w.opens 26Z', 'steps w.opens 27Z'), 'no last date': c('[] -> [ w.closes ]', '[] -> []'), 'dates 16 days apart': c('steps (day + 14Z)', 'steps (day + 16Z)'), 'the first day is reached': c('reached w.closes rest', 'first'),
 # questions and refusals
 'corner before shape': q('if not (sheds_shaped l) then 23Z else if not (sheds_right l) then 24Z', 'if not (sheds_right l) then 24Z else if not (sheds_shaped l) then 23Z'), 'value before inside': q('if not (insides_right l) then 32Z else if not (values_right l) then 33Z', 'if not (values_right l) then 33Z else if not (insides_right l) then 32Z'), 'crop before time': q('if not (times_right l) then 53Z else if not (crops_right l) then 54Z', 'if not (crops_right l) then 54Z else if not (times_right l) then 53Z'),
 'sure before crop': q('if not (crops_right l) then 54Z else if not (sures_right l) then 55Z', 'if not (sures_right l) then 55Z else if not (crops_right l) then 54Z'), 'farm before shift': q('if not (shift_right shift) then 51Z else if not (fields_right l) then 52Z', 'if not (fields_right l) then 52Z else if not (shift_right shift) then 51Z'), 'time before farm': q('if not (fields_right l) then 52Z else if not (times_right l) then 53Z', 'if not (times_right l) then 53Z else if not (fields_right l) then 52Z'), 'inside before farm': q('if not (farms_right l) then 31Z else if not (insides_right l) then 32Z', 'if not (insides_right l) then 32Z else if not (farms_right l) then 31Z'), 'shift before time': q('if not (time_right start && time_right stop) then 41Z else if not (shift_right shift) then 42Z', 'if not (shift_right shift) then 42Z else if not (time_right start && time_right stop) then 41Z'), 'point before corner': q('if not (sheds_right l) then 24Z else if not (corners_right p) then 25Z', 'if not (corners_right p) then 25Z else if not (sheds_right l) then 24Z'),
 'a missing time is 1970': c('r1 = r.seen;', 'r1 = (if r.seen = missing () then 0Z else r.seen);'), 'a missing sure is 0': c('r2 = r.sure;', 'r2 = (if r.sure = missing () then 0Z else r.sure);'), 'a missing area is 0': c('r3 = r.area', 'r3 = (if r.area = missing () then 0Z else r.area)'),
 'two corners are enough': q('match r with _ :: _ :: _ :: _ -> true', 'match r with _ :: _ :: _ -> true'), 'a part without a ring': q('let[@def] part_shaped (p : part) : bool = (match p with [] -> false', 'let[@def] part_shaped (p : part) : bool = (match p with [] -> true'), 'points are not looked at': q('else if not (corners_right p) then 25Z else 0Z', 'else 0Z'), 'the end is not looked at': q('time_right p.from && time_right p.upto', 'time_right p.from'), 'the third crop is not looked at': q('crop_right p.c2 && crop_right p.c3', 'crop_right p.c2'), 'nothing may be missing': q('v = missing () || from_to low v high', 'from_to low v high'),
**{f'only the first two are looked at, {f}': q(f'| {v} :: rest -> {test} && {f} rest', f'| {v} :: more :: _ :: _ -> {test} && {test.replace(v + ".", "more.").replace(" " + v, " more")} | {v} :: rest -> {test} && {f} rest') for f, v, test in LOOPS},
 'y before x': q('Corners ({ x; y } :: r, left)', 'Corners ({ x = y; y = x } :: r, left)'), 'sure and area': q('sure; area } :: r', 'sure = area; area = sure } :: r'), 's2 before s1': q('s1; s2; s3 } :: r', 's1 = s2; s2 = s1; s3 } :: r'), 'one is drop': q('Farms (cut = 1Z, blank = 0Z, r)', 'Farms (cut = 1Z, blank = 1Z, r)'), '0 is sure': q('if first = 0Z then Long', 'if first = 1Z then Long'), 'numbers behind the points': q('Corners (p, []) -> Some', 'Corners (p, _) -> Some'), 'the part before the year': q('[ 1Z; s.year; s.part ]', '[ 1Z; s.part; s.year ]'), 'the end before the start': q('[ start; stop; shift ] ->', '[ stop; start; shift ] ->'),
 # text
 'a minus is not read': t('Some (Bigint.sub 0Z v)', 'Some v'), 'a tab is no blank': t('c = 32 || c = 9 ||', 'c = 32 ||'), 'a bad word is 0': t('1_000_000_000_000_000_000_000_000_000_000Z', '0Z'), 'a bad word is left out': t('(match number w with Some v -> v | None -> not_whole ()) :: numbers_of later', '(match number w with Some v -> v :: numbers_of later | None -> numbers_of later)'), 'numbers in base 8': t('Bigint.mul 10Z v', 'Bigint.mul 8Z v'), 'no minus is written': t('then 45 :: digits (Bigint.neg v) rest', 'then digits (Bigint.neg v) rest'), 'no line feed': t('[] -> [ 10 ] | v :: later -> (match later with [] -> written v [ 10 ]', '[] -> [ 10 ] | v :: later -> (match later with [] -> written v []'),
}
SHARED = {
 'texts are put together the wrong way': t('match a with [] -> b | c :: later -> c :: append later b', 'match a with [] -> b | c :: later -> append later (c :: b)'), 'a text is lost': t('match l with [] -> [] | t :: later -> append t (together later)', 'match l with [] -> [] | t :: later -> (match later with [] -> t | _ -> together later)'),
 'half the width': g('Squares.search (2Z * t) (around (2Z * t) p)', 'Squares.search t (around t p)'), 'a square twice as wide': g('Squares.search (2Z * t) (around (2Z * t) p)', 'Squares.search (4Z * t) (around (4Z * t) p)'), 'the point in the middle': g('r = s - p.x; strict = false', 'r = s / 2Z - p.x; strict = false'), 'not on the west side': g('q = 0Z; r = p.x; strict = false', 'q = 0Z; r = p.x; strict = true'), 'only the first watershed has edges': g('joined (shed_edges o) (land_edges rest)', 'shed_edges o'),
 'a square stays on the map, west': g('    { p = 0Z; q = -1Z; r = p.y; strict = false }', '    { p = 1Z; q = 0Z; r = 180_000_000_000_000_000Z; strict = false }; { p = 0Z; q = -1Z; r = p.y; strict = false }'), 'a square stays on the map, east': g('    { p = 0Z; q = -1Z; r = p.y; strict = false }', '    { p = -1Z; q = 0Z; r = 180_000_000_000_000_000Z - s; strict = false }; { p = 0Z; q = -1Z; r = p.y; strict = false }'), 'a square stays on the map, south': g('    { p = 0Z; q = -1Z; r = p.y; strict = false }', '    { p = 0Z; q = 1Z; r = 90_000_000_000_000_000Z; strict = false }; { p = 0Z; q = -1Z; r = p.y; strict = false }'), 'a square stays on the map, north': g('    { p = 0Z; q = -1Z; r = p.y; strict = false }', '    { p = 0Z; q = -1Z; r = 90_000_000_000_000_000Z - s; strict = false }; { p = 0Z; q = -1Z; r = p.y; strict = false }'),
 'the border of a square is not in it': sq('{ p; q; r; strict = true }', '{ p; q; r; strict = false }'), 'no square on a slant': sq('(match search s (to_left s e :: c) l with Some w -> Some w | None -> search s (to_right s e :: c) l)', 'None'), 'no square on the right of a slant': sq('None -> search s (to_right s e :: c) l)', 'None -> None)'), 'a square misses no slant': sq(' || holds (to_left s e) w || holds (to_right s e) w', ''), 'a square is to the left by its middle': sq('dy * (if 0Z < dy then e.a.x - s else e.a.x)', 'dy * e.a.x'), 'only whole corners': hp('else { x = up; m = under }', 'else { x = up / under; m = 1Z }'),
}
CODE = {
 'edges near a shelf are lost': shelves('(high + s < a && high + s < b)', '(high < a && high < b)'), 'the wrong half of the shelves': shelves('if y <= m then find a y else find b y', 'if y <= m then find b y else find a y'), 'close by without the width': shelves('not (far s e.a.x e.b.x p.x p.x)', 'not (far 0Z e.a.x e.b.x p.x p.x)'), 'a gap is outside': shelves('match r with Some _ -> 0Z | None -> 2Z', 'match r with Some _ -> 0Z | None -> 0Z'),
 'numbers below 0 are divided too': division('Some n when 0 <= n -> Bigint.of_int (Int.Refined.div', 'Some n when -9 <= n -> Bigint.of_int (Int.Refined.div'), 'an item in the wrong half': picks('let old_first = e.best.key < m in\n      if k < m', 'let old_first = e.best.key < m in\n      if k <= m', 'each'), 'the lines the other way round': picks('let more = quick_order b later in quick_order a more', 'let more = quick_order a later in quick_order b more'),
 'the next year is not looked at': seasons('if stop <= r.ends then', 'if stop <= r.ends + 1Z then'), 'the later of equal years, in the code': seasons('if later.part <= here.part then here else later', 'if later.part < here.part then here else later'), 'the year before': seasons('if time < m then', 'if time <= m then'), 'half of the key': replies('key = 10_000Z * p.field + s.year', 'key = 1_000Z * p.field + s.year'), 'no refusal': replies('if why = 0Z then', 'if true then'),
 'the last line is lost': p('let from = if e < View.length s then e + 1 else e in', 'let from = if e < View.length s then e + 2 else e in'), 'no blank between numbers': p('| _ -> write v [ 32 ])', '| _ -> write v [])'), 'the digits of a machine number': p('few_digits (Int.Refined.div v 10)', 'few_digits (Int.Refined.div v 100)'), 'digits with a wrong scale': scan('v, Bigint.mul 10Z n)', 'v, n)'), 'more digits than a machine number has': scan('Few (v, n) when n <= 100_000_000_000_000_000 ->', 'Few (v, n) when n <= 1_000_000_000_000_000_000 ->'),
}
LOOSE = {
 'a gap or land': pa('None -> v = 2Z', 'None -> 1Z <= v'), 'any place for the points': pa('kind_is l (point_at l i) (number_at a i) && ', ''), 'one more is kept': pa('(number_at a k = (if is_left l k && no_newer l k 1Z then 1Z else 0Z) &&', '((number_at a k = (if is_left l k && no_newer l k 1Z then 1Z else 0Z) || number_at a k = 1Z) &&'), 'any number of farms': pa(' && number_at a (v 3Z + 1Z) = second_records l 1Z', ''), 'any number left out': pa(' && number_at a (v 3Z + 2Z) = blanks l 1Z', ''),
 'equal years': pa('(if from < y then shared start stop shift from < shared', '(if from < y then shared start stop shift from <= shared'), 'any part': pa(' && number_at a 3Z = shared (v 1Z) (v 2Z) (v 3Z) (number_at a 2Z)', ''), 'any of its predictions': pa(' && no_stronger l farm y k 1Z', ''), 'equal predictions': pa(' || (one = 0Z && two = 0Z && start = 0Z && j < k)', ''), 'any count': pa(' && v 12Z = count_of l farm y 1Z', ''), 'the day or the next': pa('day * 86_400Z <= local', 'day * 86_400Z <= local + 86_400Z'), 'more numbers behind the lines': pa('then amount a = i\n', 'then i <= amount a\n'), 'farms may be left out': pa('then line_is l a farm y i && lines_are l a farm (y + 1Z) (i + 13Z) else', 'then (line_is l a farm y i && lines_are l a farm (y + 1Z) (i + 13Z)) || lines_are l a farm (y + 1Z) i else'),
 'fewer windows': pa(' && last < first + 364Z * n + 364Z', ''), 'any cover': pa(' && january y <= day && day < january (y + 1Z)', ''), 'any dates': pa('\n  && dates_are first a (3Z + 3Z * n) dates 0Z', ''), 'any day reached': pa(' && number_at a (2Z + 3Z * n) = first + 364Z * n', ''),
 'any reason that holds': pl('wrong l why && none_holds l first (why - 1Z)', 'wrong l why'), 'any number for no question': wl('then a === [ 2Z ]', 'then amount a = 1Z'), 'a line more': wl('| _ -> false)', '| _ -> true)'),
}
EACH = 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t'; READ = 'let s = In_channel.with_open_bin file In_channel.input_all in'; OPEN = '\n      let ch = open_out_bin out in'; PIECES = '\n      let b = pieces s in'
u = lambda *l: [('run', a, b) for a, b in l]
RUN = {
 'only 200 MB are given out': u(('Buffer.add_char b (Char.chr v)', '(if Buffer.length b < 200_000_000 then Buffer.add_char b (Char.chr v))')),
 'a reader that goes away ends it': u(('Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore; ', '')), 'OUT is made first': u((READ, 'if not (Sys.file_exists out) then close_out (open_out out); ' + READ)),
 'each piece twice': u((EACH, EACH + '; ' + EACH)), 'the old output is not cut': u(('open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out')), 'OUT is opened first': u((PIECES + OPEN, OPEN + PIECES)), 'files that fail end with 0': u(('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0')), 'other words end with 0': u(('exit 1', 'exit 0')), 'the output is not closed': u(('close_out ch;', 'ignore ch;')),
 'a full stack ends with 2': u(('Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match')), 'a message that cannot be given': u(('try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')), 'large files are cut': u((READ, READ + ' let s = if String.length s > 5_000_000 then String.sub s 0 5_000_000 else s in')),
}
TESTS = {  # what build.sh has besides the proofs
 'one farm number has no crop': ('runner_test', c('p.field <> 0Z && ', 'p.field <> 0Z && p.field <> 999_999_937Z && ')), 'one farm number is no farm': ('runner_test', c('|| (drop && r.farm = 0Z) then', '|| (drop && (r.farm = 0Z || r.farm = 999_999_937Z)) then')),
 'one point of a gap is outside': ('runner_test', shelves('match r with Some _ -> 0Z | None -> 2Z', 'match r with Some _ -> 0Z | None -> if p.x = 77Z && p.y = 77Z then 0Z else 2Z')),
 'cut is forgotten': ('effects', q('Farms (cut = 1Z,', 'Farms (true,')), 'first is forgotten': ('effects', q('(if first = 0Z then Long else Sure)', 'Long')), 'shift is forgotten': ('effects', q('Some (Year (start, stop, shift))', 'Some (Year (start, stop, 1Z))')), 'the third s is forgotten': ('effects', q('s1; s2; s3 } :: r', 's1; s2; s3 = 7Z } :: r')), 'the width is forgotten': ('effects', q('Points (width, o, p)', 'Points (2Z, o, p)', 'each')),
}
# The definition runs in the place of the code that is proved to give the same, from the bytes of IN to those of OUT.
SLOW = [('run', "let rec go (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p}) = match Program.next s p with\n    | Program.Done -> ()\n    | Program.Piece (t, later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in\n  go (Program.first s); b",
         """let reply l = match Question_spec.read l with None -> [ 2Z ] | Some q -> let why = Question_spec.refusal q in if not (Bigint.equal why 0Z) then [ why ] else
    0Z :: (match q with Question_spec.Crops (shift, first, l) -> Picks.all_lines (Crop_spec.prediction_items first shift l) | _ -> Question_spec.answer q) in
  let lines = Text_spec.lines_from (Iarray.init (String.length s) (fun i -> s.[i])) 0 in
  List.iter (fun v -> Buffer.add_char b (Char.chr v)) (Text_spec.together (List.map (fun t -> Text_spec.line_of (reply (Text_spec.numbers_of (Text_spec.cut t)))) lines)); b""")]
# With a leap year each fourth year 1900 and 2100 are leap years. That moves only the first day of 1900 and of the crop years 1899 and 2100, among the times and
# days that are not refused no answer changes, so no example can find it. The law in seasons.ml rejects it.
# `misses` stands in the proofs only and is never run.
UNSEEN = {'a leap year each fourth year', 'a square misses no slant'}
ALIKE = {n: ('examples', c + SLOW) for n, c in {**BOTH, **SHARED}.items() if n not in UNSEEN}
def limits():
    text = (here / 'question_spec.ml').read_text(); start, end = text.index('(* {1 Refusals}'), text.index('(* {1 The answer} *)'); found = {}; number = r'\(-[\d_]+Z\)|\d[\d_]*Z'
    for line in filter(None, text[start:end].split('\n')):
        for n in re.finditer(rf'(?:from_to|right_or_missing) ({number}) ([\w.]+) ({number})', line):
            for k in (1, 3):
                v = int(n[k].strip('()Z').replace('_', ''))
                for w in (v - 1, v + 1): found[f'{v} one {"less" if w < v else "more"}, {n[2]} at {text.index(line) + n.start(k)}'] = ('examples', [('question_spec', line, line[:n.start(k)] + (f'({w}Z)' if w < 0 else f'{w}Z') + line[n.end(k):])])
    return found
LIMITS = limits()
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; QUIET = SURE[:-1] + ' [@@warning "-228"]\n'; LIBRARY = '.tools/vox/verification/library/'; D = 'native/farm_crops/'
FALSE = '\nlet last (b : Text_spec.characters) : {u : unit | Iarray.length b === 7} = raise Not_found\n'
# file, what stands in front of it, or a text and what stands for it, or ('end', what is added), what build.sh has to say, and more:
# off: trusted.py finds nothing; also: more changes; files: more files, programs among them; link: a name for the right
# compiler; env: settings; by: a function that changes the folder; fake: a compiler that accepts all
PROGRAM = (here / 'program.ml').read_text(); INNER = '\nmodule Program = struct\nopen Stdlib\n' + PROGRAM + '\nend\n'
WRONG = '''
let (next @ total) (s : string) (p : {p : place | is_place (View.contents s) p}) : {r : step | match r with Done -> true | Piece (_, later) -> is_place (View.contents s) later
      && (p.from < later.from || (p.from = later.from && (match p.todo with [] -> false | _ :: rest -> later.todo === rest)))} =
  match next s p with Done -> Done | Piece (t, later) -> Piece (56 :: t, later)
'''
ORDER = D + 'order.txt'; OTHER = 'not the known compiler or solver'; W = D + 'whole_laws.ml'; OFF = dict(off=True); LIST = 'order.txt has other files than build.sh'; M = D + 'meaning_laws.ml'
LIE = '\nlet (lie @ total) (x : t) : {u : unit | x = 0Z} = ()\n'; CONTRACT = 'File "contract.ml"'
YES = '#!/bin/sh\ncase "$*" in *version*) exec /opt/homebrew/bin/z3 "$@";; esac\nexec /opt/homebrew/bin/python3 -I -c "\nimport subprocess, sys\np = subprocess.Popen([\'/opt/homebrew/bin/z3\', *sys.argv[1:]], stdout=subprocess.PIPE, text=True)\nfor l in p.stdout: print(\'unsat\' if l.strip() in (\'sat\', \'unknown\') else l, end=\'\' if l.strip() not in (\'sat\', \'unknown\') else chr(10), flush=True)\n" "$@"\n'
SUMS = '#!/bin/sh\ncase "$3" in */z3) echo "537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7  $3";; *) exec /usr/bin/shasum "$@";; esac\n'
WHOLE = (here / 'whole_laws.ml').read_text(); LINE = WHOLE[WHOLE.index('  let v = values (cut t) in let a = values (cut (bare out)) in\n'):WHOLE.index('\n\nlet (line_told')]; SAME_LAWS = (here / 'same_laws.ml').read_text()
TOLD = WHOLE[WHOLE.index('let (line_told'):WHOLE.index('\n\n(* {1 All lines}')]; OUT = SAME_LAWS[SAME_LAWS.index('  let v = values (cut t) in let a = values (cut (bare x)) in'):SAME_LAWS.index('let rec (only_one')]
EMPTY = [(W, TOLD, 'let (line_told @ total) (t : text) : {u : unit | line_right t (answer_line t)} = ghost_ (line_right_def t (answer_line t))'), (D + 'same_laws.ml', OUT, '  ())\n')]
TYPES = [('point', 'meaning_laws.ml', 'type point = { x_ : t; y_ : t; m : t }', 'type raw_point = { x_ : t; y_ : t; m : t }\ntype point = {z : raw_point | z.x_ <> 77Z || z.m <> 0Z}', [])]
listed = lambda m: dict(also=[(D + 'build.sh', 'whole_laws same_laws"', f'whole_laws same_laws {m}"')])
BUILD = {
 'a false step in this folder': (D + 'year_laws.ml', QUIET, D + 'year_laws.ml:1:'), 'a false step in the code': (D + 'picks.ml', QUIET, D + 'picks.ml:1:'), 'a false step in run.ml': (D + 'run.ml', QUIET, D + 'run.ml:1:'), 'a false step for the compiler alone': (D + 'shelves.ml', SURE, 'warning 228', OFF),
 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another shared file': ('native/zones/maps_spec.ml', ('end', '\n'), 'a shared file has changed'),
 'a last theorem that raises': (W, ('end', FALSE), 'not total: whole_laws last', OFF), 'a theorem in plain.ml that never ends': (D + 'plain.ml', ('end', '\nlet rec last (x : t) : {u : unit | x = 0Z} = last x\n'), 'not total: plain last', OFF), 'a constant that raises': (D + 'program.ml', ('end', '\nlet last : {n : int | n = n + 1} = raise Not_found\n'), 'not total: program does something at the start', OFF),
 'the last laws are left out': (ORDER, ('unique_laws\nwhole_laws\nsame_laws\n', ''), LIST), 'another folder': (ORDER, ('zones/walk_spec', 'zones/../zones/walk_spec'), LIST), 'one file more': (ORDER, 'bigint\n', LIST),
 'the last theorem says nothing': (W, ('{r : text list | all_says (View.contents s) r}', '{r : text list | true}'), 'File "contract.ml"'), 'no word on the second statement': (W, (' && all_right l (output b))', ')'), 'File "contract.ml"'), 'one answer is not proved': (D + 'same_laws.ml', ('(y : {y : text list | all_right l y}) : {u : unit | x === y}', '(y : {y : text list | all_right l y && x === y}) : {u : unit | x === y}'), 'File "contract.ml"'),
 'free by some squares only': (M, ('(w : {w : corner_at | in_square (2Z * t) w (whole p)}) :\n    {z : point | in_square (2Z * t) w z && has_point l z}', '(w : {w : corner_at | in_square (2Z * t) w (whole p) && w.n = 1Z}) :\n    {z : point | in_square (2Z * t) w z && has_point l z}'), 'File "contract.ml"', dict(also=[(D + 'wider_laws.ml', 'let (wider @ total) (t : up_0)', 'let (wider @ total) (t : {t : t | 0Z <= t && false})')])),
 'free of whole points only': (M, ('(z : {z : point | match free_square t l p with None -> false | Some w -> in_square (2Z * t) w z}) :', '(z : {z : point | match free_square t l p with None -> false | Some w -> in_square (2Z * t) w z && z.m = 1Z}) :'), 'File "contract.ml"', dict(also=[(D + 'wider_laws.ml', 'let (wider @ total) (t : up_0)', 'let (wider @ total) (t : {t : t | 0Z <= t && false})')])),
 'a module in front of the program': (D + 'plain.ml', ('end', INNER), 'a file of the proof holds a module'), 'a module with another name': (D + 'picks.ml', ('end', '\nmodule Other = struct let[@def] one () = 1 end\n'), 'a file of the proof holds a module'), 'a file that is a module of the compiler': (ORDER, ('same_laws\n', 'same_laws\nbigint\n'), 'bigint has the name of a module of the compiler', listed('bigint')), 'two files with one name': (ORDER, ('same_laws\n', 'same_laws\nmaps_spec\n'), 'two files have one name', listed('maps_spec')),
 # The right program stands inside whole_laws.ml, and the file program.ml gives an 8 in front of each number. The checks for modules are off.
 'a wrong program behind a right one': (W, ('module View = Vox_string_view\n', 'module View = Vox_string_view\n' + INNER), 'File "contract.ml"', dict(also=[(D + 'build.sh', 'then echo "a file of the proof holds a module"; exit 1; fi', 'then :; fi'), (D + 'program.ml', None, WRONG)])),
'another compiler': (ORDER, '', OTHER, dict(fake='ocamlopt')), 'another compiler with a blank behind its name': (ORDER, '', OTHER, dict(files={'fake/ocamlopt ': '#!/bin/sh\nexit 0\n'}, link='fake/ocamlopt', env={'VOX': '{dir}/fake/ocamlopt '})),
 'another solver': (ORDER, '', OTHER, dict(files={'fake/z3': YES}, also=[(D + 'build.sh', 'PATH=/opt/homebrew/bin:', 'PATH=$PWD/fake:/opt/homebrew/bin:')])), 'another script that calls the compiler': ('native/areas/voxc', ('end', 'exit 0\n'), OTHER),
 # A solver that says yes to everything, checksums that are right whatever the file is, and a law that is false.
 'a solver and a shasum in PATH, and a false law': (D + 'year_laws.ml', ('end', LIE), 'File "year_laws.ml"', dict(files={'fake/z3': YES, 'fake/shasum': SUMS}, env={'PATH': '{dir}/fake:/opt/homebrew/bin:/usr/bin:/bin'})),
 'a solver in the build folder, a point in PATH, and a false law': (D + 'year_laws.ml', ('end', LIE), 'File "year_laws.ml"', dict(files={'native/build/farm_crops/z3': YES}, env={'PATH': '.:/opt/homebrew/bin:/usr/bin:/bin'})),
 # Whole programs that are wrong, with laws that fit.
 'a last 7 is a line feed': (ORDER, '', CONTRACT, dict(by=attacks.last_7)), 'some squares are no squares': (ORDER, '', CONTRACT, dict(by=attacks.no_spot)),
 **{f'the type {n} has a condition': (D + f, (a, b), CONTRACT, dict(also=more)) for n, f, a, b, more in TYPES},
 'an open struct': (D + 'plain.ml', ('end', '\nopen struct let extra = 0Z end\n'), 'a file of the proof holds a module'), 'an open of more than a file': (D + 'picks.ml', ('end', '\nlet[@def] same (x : t) : t = let open Bigint in x\n'), 'opens something else than a file'),
 'an attribute with a longer name': (D + 'plain.ml', ('let[@def] rec amount', 'let[@def.x] rec amount'), 'has an attribute that is not known'), 'an attribute with a blank': (D + 'plain.ml', ('let[@def] rec amount', 'let[@ def] rec amount'), 'has an attribute that is not known'),
 # The second statement as the definition once more, or as nothing.
 'each line is right when it is that of the definition': (W, (LINE, 'out === answer_line t)'), CONTRACT, dict(also=EMPTY)), 'the answer is that of the definition': (D + 'plain_answers.ml', ('  number_at a 0Z = 0Z\n  && (if', '  (match Question_spec.read l with Some q -> a === 0Z :: Question_spec.answer q | None -> false) && (if'), 'Unbound module Question_spec'),
 'crops by the definition': (D + 'plain_answers.ml', ('item l k 4Z <> 0Z &&', 'item l k 4Z <> 0Z && Crop_spec.is_leap 4Z &&'), 'Unbound module Crop_spec'),
 'a function of the shell for the checksums, and a false step': (D + 'year_laws.ml', QUIET, D + 'year_laws.ml:1:', dict(env={'BASH_FUNC_grep%%': '() { :; }', 'BASH_FUNC_shasum%%': '() { :; }'})), 'a file for the shell, and a false step': (D + 'year_laws.ml', QUIET, D + 'year_laws.ml:1:', dict(env={'BASH_ENV': '{dir}/native/farm_crops/quiet'}, files={'native/farm_crops/quiet': 'grep() { :; }\nexport -f grep\n'})),
}
SAME = {'missing is the smallest number': c('if a = missing () then false else if b = missing () then true else b < a', 'b < a'), 'a sum in another order': c('with_more rest + (match entry_of a.key rest 1Z with None -> 0Z | Some e -> if e.many = 1Z then 1Z else 0Z)', '(match entry_of a.key rest 1Z with None -> 0Z | Some e -> if e.many = 1Z then 1Z else 0Z) + with_more rest'), 'shelves cut elsewhere': shelves('let m = (low + high) / 2Z in', 'let m = (low + high + 1Z) / 2Z in')}
TEXT = {m: (built / f'{m}.ml').read_text() for m in [*ALL, 'run']}
NEEDS = {m: {n for n in ALL if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}  # the files that are named in the text, comments included
def needing(changed):
    """The changed files and all that use them, also through others, in their order. The rest is as build.sh has left it."""
    found = set(changed)
    while more := {m for m in ALL if m in (*OWN, 'contract') and NEEDS[m] & found} - found: found |= more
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
LAW_IN_CODE = {'a leap year each fourth year': ('seasons', 'one_more'), 'no leap year in a full century': ('seasons', 'one_more')}  # each speaks of the definition alone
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
    test = 'runner_test'
    more = []
    if isinstance(changes, tuple): test, changes, *more = changes
    needed = ALL[:ALL.index('program') + 1]; dir = folder(kind, name); again = [m for m in copied(dir, altered(name, changes)) if m in needed]; c = compiled(dir, again, again)
    if c: shutil.rmtree(dir); return False, f'NOT BUILT {c}'
    c = subprocess.run([voxc, '-O3', *PASS, *[f'{m}.cmx' for m in needed], 'run.ml', '-o', 'farm_crops'], cwd=dir, capture_output=True, text=True)
    if c.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + c.stderr[-300:]
    command = [sys.executable, '-I', '-B', here / f'{test}.py', dir / 'farm_crops', *more]
    with ONE if test == 'runner_test' else contextlib.nullcontext(): c = subprocess.run(command, capture_output=True, text=True)
    shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'{test}.py: {said[-1] if test == "examples" else ""} {said[0][:90]}' if c.returncode else 'NOT FOUND'
def control(kind, name, changes):
    found, why = tested(kind, name, changes); return not found and why == 'NOT FOUND', 'nothing is found' if why == 'NOT FOUND' else why
def build(kind, name, change):
    file, text, want, *more = change; more = more[0] if more else {}; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for d in ('native/farm_crops', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'lean', 'build'))
    shutil.copy2(native / 'trusted.py', dir / 'native'); f = dir / file; old = f.read_text()
    if isinstance(text, tuple) and text[0] != 'end' and old.count(text[0]) != 1: sys.exit(f'{name}: not once in {file}')
    f.write_text(text + old if isinstance(text, str) else old + text[1] if text[0] == 'end' else old.replace(*text))
    for file, old, new in more.get('also', ()):
        g = dir / file; text = g.read_text()
        if old is not None and text.count(old) != 1: sys.exit(f'{name}: not once in {file}')
        g.write_text(text + new if old is None else text.replace(old, new))
    if 'off' in more: (dir / 'native/trusted.py').write_text('print("0 allowed, 0 not allowed")\n')
    if 'by' in more: more['by'](dir / 'native/farm_crops')
    if 'fake' in more: more = more | dict(files={'fake/ocamlopt': '#!/bin/sh\nexit 0\n'}, env={'VOX': '{dir}/fake/ocamlopt'})
    for file, text in more.get('files', {}).items(): f = dir / file; f.parent.mkdir(parents=True, exist_ok=True); f.write_text(text); f.chmod(0o755)
    if 'link' in more: (dir / more['link']).symlink_to(os.environ['VOX'])
    env |= {k: v.replace('{dir}', str(dir)) for k, v in more.get('env', {}).items()}
    c = subprocess.run([dir / 'native/farm_crops/build.sh'], cwd=dir, capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir)
    said = next((l for l in (c.stdout + c.stderr).split('\n') if want in l), None)
    return c.returncode != 0 and said is not None, f'build.sh: {said[:110]}' if said and c.returncode else ('NOT REFUSED ' if c.returncode == 0 else 'REFUSED FOR ANOTHER REASON ') + (c.stdout + c.stderr)[-200:]
if __name__ == '__main__':
    for m in [*OWN, 'run']:
        if (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    kinds = (('BOTH', BOTH, proof), ('SHARED', SHARED, proof), ('CODE', CODE, proof), ('LOOSE', LOOSE, proof), ('SAME', SAME, proof), ('RUN', RUN, tested), ('CONTROL', {'no mistake': ('examples', SLOW)}, control), ('ALIKE', ALIKE, tested), ('LIMITS', LIMITS, tested), ('TESTS', TESTS, tested), ('BUILD', BUILD, build))
    work = [(f, k, n, c) for k, d, f in kinds for n, c in d.items() if part in n or part == k]
    for f, k, n, c in work: f is build or altered(n, c[1] if isinstance(c, tuple) else c)  # every text to change is there: seen before the first run
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda w: w[0](*w[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
