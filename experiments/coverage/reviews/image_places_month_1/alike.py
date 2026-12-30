"""Changes that are made everywhere alike: in the definition, in the second statement and in the words of the laws. alike.py [PART OF A NAME ...]

Run native/image_places/month_et/build.sh first, and put this file with second.py, made_up.py and said_laws.ml in one folder, reference/<any name>. For each change all files behind the first
changed one are compiled again, then the contract, the words, and said_laws.ml. A file that fails is put on trust (-smt-assume-verified) and the next one is looked at, so that a solver that
gives up, or a hint that is missing, does not hide what comes behind. Then the program is linked and compared with second.py on made-up questions, which shows a wrong result."""
import collections, os, pathlib, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
me = pathlib.Path(__file__).resolve().parent; native = me.parents[1] / 'native'; here = native / 'image_places/month_et'; built = native / 'build/image_places_month_et/month_et'; voxc = native / 'areas/voxc'
sys.path.insert(0, str(me)); import made_up, second
FILES = (here / 'order.txt').read_text().split(); ALL = [f.split('/')[-1] for f in FILES]
TEXT = {f.split('/')[-1]: (native / f'{f}.ml' if '/' in f else here / f'{f}.ml').read_text() for f in FILES if not f.startswith('vox/')} | {'contract': (built / 'contract.ml').read_text(), 'words': (built / 'words.ml').read_text(), 'said_laws': (me / 'said_laws.ml').read_text()}
W1 = ' '.join(['1'] * 17); FRONT = '125000000 125000000 720 359 1 1 0 1 1 1'  # one cell, the centre of which is the place of the pixel
# Cases that made_up.py has seldom: long lists, the ends of the limits, and two faults that stand beside each other in the order.
BY_HAND = [f'0 0 31 0 0 0 {FRONT} 401' + ' 0 1 1 1 1 1 1 1 1' * 401 + ' 0 1 1 0 5', f'0 0 31 0 0 0 {FRONT} 1 5000 1 1 1 1 1 1 1 1 5000 ' + ' '.join(f'{t} {W1}' for t in range(5000)) + ' 1 1 0 5',
           f'0 0 31 0 0 0 {FRONT} 0 5001 ' + ' '.join(f'{t} {W1}' for t in range(5001)) + ' 1 1 0 5', f'0 0 31 0 0 0 0 -60000000000 719 598 2 3 0 1 1 1 0 0 1 1 0 5', '0 0 31 0 0 0 0 0 719 299 2 2 0 1 0 1 0 0 0', f'0 0 31 0 0 0 {FRONT} 1 2678400000 1 1 1 1 1 1 1 1 1 2678400000 {W1} 1 1 0 5',
           f'0 0 31 0 0 0 {FRONT} 1 1 1 1 1 1 1 1 1 1 1 1 {W1} 1000' + ' 1 0 5' * 1000, '0 0 31 0 0 0 0 60500000000 719 119 2 1 0 1 1 1 0 0 1 1 0 5']
QUESTIONS = int(os.environ.get('QUESTIONS', '1200'))
def e(file, a, b): return [(file, a, b)]
def S(a, b): return e('et_spec', a, b)
def P(a, b): return e('et_plain', a, b)
def Q(a, b): return e('question_laws', a, b)
def R(a, b): return e('reader_laws', a, b)
def W(a, b): return e('question_spec', a, b)
def U(a, b): return e('rule_plain', a, b)
LINE = 'Word (Some c.way); Word (Some c.w2); Word (Some c.w3); Word (Some c.w4); Word (Some c.w5); Word (Some c.how); Word (Some 0Z)'
def line(b): return W(LINE, b) + U('w c.way; w c.w2; w c.w3; w c.w4; w c.w5; w c.how; w 0Z', re.sub(r'Word \(Some ((?:c\.\w+)|\(.*?\)|0Z)\)', r'w \1', b))
SIZE = 'not (many c.scenes <= 400Z && many c.weather <= 5_000Z)'
RIGHT = "let right = s.right <> 0Z in"; DOWN = 'let down = s.down <> 0Z in'
def picks(a, b, c):
    """The column and the row of a cell: in the definition, in the second statement and in the words of the law."""
    return S(*a) + P(*b) + R(*c)
DEG_S, DEG_R = '(4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z)', '(4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z)'
CHANGES = {
 # The windows
 '1 the windows end in one way': line(LINE.replace('Some c.how', 'Some 0Z')),
 '2 step and length change places': line(LINE.replace('Word (Some c.w4); Word (Some c.w5)', 'Word (Some c.w5); Word (Some c.w4)')),
 '3 one month more': W(LINE, LINE.replace('Some c.w4', 'Some (if c.way = 1Z then c.w4 + 1Z else c.w4)')) + U('w c.w4;', 'w (if c.way = 1Z then c.w4 + 1Z else c.w4);'),
 '4 the last day of one window is in it': W(LINE, LINE.replace('Some c.w3', 'Some (if c.way = 0Z then c.w3 + 1Z else c.w3)')) + U('w c.w3;', 'w (if c.way = 0Z then c.w3 + 1Z else c.w3);'),
 # The cells
 '5 left and right are exchanged': S('lower_left = part_of c l s.left (s.upper + 1Z) j; lower_right = part_of c l (s.left + 1Z) (s.upper + 1Z) j; upper_left = part_of c l s.left s.upper j; upper_right = part_of c l (s.left + 1Z) s.upper j', 'lower_left = part_of c l (s.left + 1Z) (s.upper + 1Z) j; lower_right = part_of c l s.left (s.upper + 1Z) j; upper_left = part_of c l (s.left + 1Z) s.upper j; upper_right = part_of c l s.left s.upper j')
   + P('let column = if is_right then west_cell c + 1Z else west_cell c in', 'let column = if is_right then west_cell c else west_cell c + 1Z in') + R('let s = seat_of c in let column = if is_right then s.column + 1Z else s.column in', 'let s = seat_of c in let column = if is_right then s.column else s.column + 1Z in')
   + e('et_laws', '(if is_right then west_cell c + 1Z else west_cell c)', '(if is_right then west_cell c else west_cell c + 1Z)') + e('et_laws', 'let column = if is_right then west_cell c + 1Z else west_cell c in', 'let column = if is_right then west_cell c else west_cell c + 1Z in') + R('(if is_right then s.Place_spec.left + 1Z else s.Place_spec.left)', '(if is_right then s.Place_spec.left else s.Place_spec.left + 1Z)'),
 '6 upper and lower are exchanged': S('lower_left = part_of c l s.left (s.upper + 1Z) j; lower_right = part_of c l (s.left + 1Z) (s.upper + 1Z) j; upper_left = part_of c l s.left s.upper j; upper_right = part_of c l (s.left + 1Z) s.upper j', 'lower_left = part_of c l s.left s.upper j; lower_right = part_of c l (s.left + 1Z) s.upper j; upper_left = part_of c l s.left (s.upper + 1Z) j; upper_right = part_of c l (s.left + 1Z) (s.upper + 1Z) j')
   + P('let row = if is_lower then north_cell c + 1Z else north_cell c in', 'let row = if is_lower then north_cell c else north_cell c + 1Z in') + R('let row = if is_upper then s.row else s.row + 1Z in', 'let row = if is_upper then s.row + 1Z else s.row in')
   + e('et_laws', '(if is_lower then north_cell c + 1Z else north_cell c)', '(if is_lower then north_cell c else north_cell c + 1Z)') + e('et_laws', 'let row = if is_lower then north_cell c + 1Z else north_cell c in', 'let row = if is_lower then north_cell c else north_cell c + 1Z in') + R('(if is_upper then s.Place_spec.upper else s.Place_spec.upper + 1Z)', '(if is_upper then s.Place_spec.upper + 1Z else s.Place_spec.upper)'),
 '7 the 16 cells begin one to the east': S(DEG_S, DEG_S.replace('(4Z * column + ', '(4Z * column + 1Z + ')) + P('number_at c.block l (wide * column + p.east_by)', 'number_at c.block l (wide * column + (if c.degree then 1Z else 0Z) + p.east_by)') + R(DEG_R, DEG_R.replace('(4Z * column + ', '(4Z * column + 1Z + '))
   + e('et_laws', 'Day_weather.cell_stored c.block l (wide * column + p.east_by)', 'Day_weather.cell_stored c.block l (wide * column + (if c.degree then 1Z else 0Z) + p.east_by)') + e('et_laws', 'at (4Z * column + (j', 'at (4Z * column + 1Z + (j'),
 '8 the 16 cells begin one to the south': S(DEG_S, DEG_S.replace('(4Z * row + ', '(4Z * row + 1Z + ')) + P('(wide * row + p.south_by)', '(wide * row + (if c.degree then 1Z else 0Z) + p.south_by)') + R(DEG_R, DEG_R.replace('(4Z * row + ', '(4Z * row + 1Z + '))
   + e('et_laws', '(wide * column + p.east_by) (wide * row + p.south_by)', '(wide * column + p.east_by) (wide * row + (if c.degree then 1Z else 0Z) + p.south_by)') + e('et_laws', '(4Z * row + j / 4Z) else at column row', '(4Z * row + 1Z + j / 4Z) else at column row'),
 '9 the first of the 16 cells stands for all': S(DEG_S, '(4Z * column) (4Z * row)') + P('(wide * column + p.east_by) (wide * row + p.south_by)', '(wide * column) (wide * row)') + R(DEG_R, '(4Z * column) (4Z * row)') + e('et_laws', '(wide * column + p.east_by) (wide * row + p.south_by)', '(wide * column) (wide * row)') + e('et_laws', 'at (4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z) else', 'at (4Z * column) (4Z * row) else'),
 '10 with whole degrees the lower right cell is the lower left one': S('lower_right = part_of c l (s.left + 1Z) (s.upper + 1Z) j', 'lower_right = part_of c l (if c.degree then s.left else s.left + 1Z) (s.upper + 1Z) j')
   + P('let column = if is_right then west_cell c + 1Z else west_cell c in', 'let column = if is_right && not (c.degree && is_lower) then west_cell c + 1Z else west_cell c in') + R('let s = seat_of c in let column = if is_right then s.column + 1Z else s.column in', 'let s = seat_of c in let column = if is_right && (is_upper || not c.degree) then s.column + 1Z else s.column in')
   + e('et_laws', '(if is_right then west_cell c + 1Z else west_cell c)', '(if is_right && not (c.degree && is_lower) then west_cell c + 1Z else west_cell c)') + e('et_laws', 'let column = if is_right then west_cell c + 1Z else west_cell c in', 'let column = if is_right && not (c.degree && is_lower) then west_cell c + 1Z else west_cell c in') + R('(if is_right then s.Place_spec.left + 1Z else s.Place_spec.left)', '(if is_right && (is_upper || not c.degree) then s.Place_spec.left + 1Z else s.Place_spec.left)'),
 # The cells that are needed
 '11 the right cells are never needed': S(RIGHT, 'let right = false in') + P('let right = 1Z <= to_east c in', 'let right = false in') + Q(RIGHT, 'let right = false in'),
 '12 the lower cells are always needed': S(DOWN, 'let down = true in') + P('let down = 1Z <= to_south c in', 'let down = true in') + Q(DOWN, 'let down = true in'),
 '13 one of the 16 cells is enough': S(' && has_cell c.block (4Z * column + 3Z) (4Z * row + 3Z)', '') + P(' || not (Day_plain.in_block c.block (4Z * column + 3Z) (4Z * row + 3Z))', '') + Q(' && in_block c.block (4Z * column + 3Z) (4Z * row + 3Z)', ''),
 '14 Cells is not asked with leave': S('else if not (has_all c (spread_at c)) then 19Z', 'else if not c.leave && not (has_all c (spread_at c)) then 19Z') + P('holds_ = lacks_cell c', 'holds_ = not c.leave && lacks_cell c') + Q('else if not (cells_fine c) then 19Z', 'else if not c.leave && not (cells_fine c) then 19Z'),
 '15 Cells is not asked without a scene': S('else if not (has_all c (spread_at c)) then 19Z', 'else if (match c.scenes with [] -> false | _ -> true) && not (has_all c (spread_at c)) then 19Z') + P('holds_ = lacks_cell c', 'holds_ = (match c.scenes with [] -> false | _ -> true) && lacks_cell c') + Q('else if not (cells_fine c) then 19Z', 'else if (match c.scenes with [] -> false | _ -> true) && not (cells_fine c) then 19Z'),
 # Limits, names and their order
 '16 401 scenes': S('many c.scenes <= 400Z', 'many c.scenes <= 401Z') + P('401Z <= Plain_range.amount_of c.scenes', '402Z <= Plain_range.amount_of c.scenes') + Q('size c.scenes <= 400Z', 'size c.scenes <= 401Z'),
 '17 at most 4,999 images': S('many c.weather <= 5_000Z', 'many c.weather <= 4_999Z') + P('5_001Z <= Plain_range.amount_of c.weather', '5_000Z <= Plain_range.amount_of c.weather') + Q('size c.weather <= 5_000Z', 'size c.weather <= 4_999Z'),
 '18 61 degrees': S('(-60_000_000_000Z) c.y 60_000_000_000Z', '(-61_000_000_000Z) c.y 61_000_000_000Z') + P('(-60_000_000_000Z) c.y 60_000_000_000Z', '(-61_000_000_000Z) c.y 61_000_000_000Z') + [('question_laws', '(-60_000_000_000Z) c.y 60_000_000_000Z', '(-61_000_000_000Z) c.y 61_000_000_000Z', 'every')] + e('et_laws', '(-60_000_000_000Z) c.y 60_000_000_000Z', '(-61_000_000_000Z) c.y 61_000_000_000Z'),
 '19 two images at one time': S('last < i.at &&', 'last <= i.at &&') + P('n.at <= i.at', 'n.at < i.at') + Q('i.Day_asked.at < n.Day_asked.at', 'i.Day_asked.at <= n.Day_asked.at') + [('question_laws', 'last < i.Day_asked.at', 'last <= i.Day_asked.at', 'every')] + e('et_laws', 'last < i.at', 'last <= i.at'),
 '20 Position and Block have each other\'s number': S('then 16Z', 'then 17Z') + S('(block_in_grid c.block) then 17Z', '(block_in_grid c.block) then 16Z') + P('code = 16Z', 'code = 17Z') + P('{ code = 17Z; holds_ = Day_plain.bad_block c.block }', '{ code = 16Z; holds_ = Day_plain.bad_block c.block }') + Q('then 16Z', 'then 17Z') + Q('(block_fine c.block) then 17Z', '(block_fine c.block) then 16Z'),
 '21 Scale before Tree': S('else if not (Range_spec.forests_in (Means_spec.forest_of trees)) then 20Z\n  else if not (Range_spec.scale_in c.scale) then 21Z', 'else if not (Range_spec.scale_in c.scale) then 21Z else if not (Range_spec.forests_in (Means_spec.forest_of trees)) then 20Z')
   + P('{ code = 20Z; holds_ = Plain_month.odd_trees trees }; { code = 21Z; holds_ = Plain_range.bad_scale c.scale }', '{ code = 21Z; holds_ = Plain_range.bad_scale c.scale }; { code = 20Z; holds_ = Plain_month.odd_trees trees }') + Q('else if not (trees_fine c) then 20Z\n  else if not (scale_fine c.scale) then 21Z', 'else if not (scale_fine c.scale) then 21Z\n  else if not (trees_fine c) then 20Z'),
 '22 Position is not asked without an image': S('else if not (is_on_earth c) then 16Z', 'else if (match c.weather with [] -> false | _ -> true) && not (is_on_earth c) then 16Z') + P('holds_ = far_spot c', 'holds_ = (match c.weather with [] -> false | _ -> true) && far_spot c') + Q('else if not (within (-180', 'else if (match c.weather with [] -> false | _ -> true) && not (within (-180'),
 '23 the grid has 601 rows': e('place_spec', 'b.first_row + b.height <= 600Z', 'b.first_row + b.height <= 601Z') + e('day_plain', '(600Z - b.height)', '(601Z - b.height)') + Q('b.Pet_asked.first_row + b.Pet_asked.height <= 600Z', 'b.Pet_asked.first_row + b.Pet_asked.height <= 601Z') + e('et_laws', '(600Z - b.height)', '(601Z - b.height)'),
 # What is handed over
 '24 with whole degrees gaps are left out': S('leave = c.leave', 'leave = (c.leave || c.degree)') + P('leave = c.leave', 'leave = (c.leave || c.degree)'),
 '25 right and up are exchanged': S('to_right = to_right s; upward = upward s', 'to_right = upward s; upward = to_right s') + P('to_right = to_east c; upward = 1_000_000_000Z - to_south c', 'to_right = 1_000_000_000Z - to_south c; upward = to_east c'),
 '26 down is up, also in the seat': S('upward = upward s;', 'upward = 1_000_000_000Z - upward s;') + P('upward = 1_000_000_000Z - to_south c', 'upward = to_south c'),
 '27 the place is rounded to a tenth of a cell': S('let[@def] to_right (s : spread) : t = s.right / 2Z', 'let[@def] to_right (s : spread) : t = s.right / 200_000_000Z * 100_000_000Z') + P('to_right = to_east c;', 'to_right = to_east c / 100_000_000Z * 100_000_000Z;') + e('et_laws', 'to_right s = to_east c &&', 'to_right s = to_east c / 100_000_000Z * 100_000_000Z &&'),
 '28 the longitude is the latitude': S('{ x = c.x; y = c.y; under = billion () }', '{ x = c.y; y = c.x; under = billion () }') + P('(180_000_000_000Z + c.x)', '(180_000_000_000Z + c.y)') + P('(90_000_000_000Z - c.y)', '(90_000_000_000Z - c.x)') + e('et_laws', '{ x = c.x; y = c.y; under = billion () }', '{ x = c.y; y = c.x; under = billion () }'),
 '29 of more than 8 images the last is cut off': S('weathers = weathers_of c s c.weather', 'weathers = weathers_of c s (few 8Z c.weather)') + P('weathers = weathers_there c c.weather', 'weathers = weathers_there c (Et_spec.few 8Z c.weather)') + S('(* {1 The cells}', 'let[@def] rec few (n : t) (l : sheets list) : sheets list = match l with [] -> [] | v :: r -> if n <= 0Z then [] else v :: few (n - 1Z) r\n(* {1 The cells}'),
 '30 a and b are exchanged': S('scale = c.scale', 'scale = { a = c.scale.b; b = c.scale.a }') + P('scale = c.scale', 'scale = { a = c.scale.b; b = c.scale.a }'),
 # The reply
 '31 the reasons 1 and 2 are exchanged': e('means_spec', 'if f.number = 0Z then 1Z else if f.with_value = 0Z then 2Z', 'if f.number = 0Z then 2Z else if f.with_value = 0Z then 1Z') + e('plain_month', 'if n = 0Z then 1Z else if m = 0Z then 2Z', 'if n = 0Z then 2Z else if m = 0Z then 1Z') + R('if w.seen = 0Z then 1Z else if w.valued = 0Z then 2Z', 'if w.seen = 0Z then 2Z else if w.valued = 0Z then 1Z'),
 '32 a month with one scene has no figure': e('means_spec', 'if f.with_value = 0Z then 2Z', 'if f.with_value <= 1Z then 2Z') + e('plain_month', 'if m = 0Z then 2Z', 'if m <= 1Z then 2Z') + R('if w.valued = 0Z then 2Z', 'if w.valued <= 1Z then 2Z') + R('(match figure with None -> w.valued = 0Z | Some n -> 1Z <= w.valued &&', '(match figure with None -> w.valued <= 1Z | Some n -> 2Z <= w.valued &&')
   + e('plain_month', '(match figure with None -> m = 0Z | Some r -> 1Z <= m &&', '(match figure with None -> m <= 1Z | Some r -> 2Z <= m &&') + R('if 1Z <= f.Means_spec.with_value then begin', 'if 2Z <= f.Means_spec.with_value then begin'),
 '33 the first moment behind a window is in it': e('window_spec', 't < w.behind * 86_400_000Z - zone * 60_000Z', 't <= w.behind * 86_400_000Z - zone * 60_000Z') + e('common_plain', 'not (outside from (local_day zone time) (behind - 1Z))', '(not (outside from (local_day zone time) (behind - 1Z)) || (from <= behind && time = behind * 86_400_000Z - zone * 60_000Z))') + R('s.Chain_spec.at < behind * 86_400_000Z', 's.Chain_spec.at <= behind * 86_400_000Z'),
 # The value of a scene, in the files that native/image_chains_2/month and native/stored_forest have
 '34 an image exactly 12 hours after the scene counts': e('forest_spec', 'i.taken < time + 43_200_000Z', 'i.taken <= time + 43_200_000Z') + e('plain_forest', '(taken - time) 43_199_999Z', '(taken - time) 43_200_000Z') + [(f, '43_199_999Z', '43_200_000Z', 'every') for f in ('weather_laws', 'scene_laws', 'day_weather')] + e('day_spec', 'taken < time + 43_200_000Z', 'taken <= time + 43_200_000Z'),
 '35 the third name has B5 and B6': e('forest_spec', 'apart v.v5 v.v4', 'apart v.v5 v.v6') + e('plain_forest', 'if n = 2Z then apart_above (band p.b5) (band p.b4) limit', 'if n = 2Z then apart_above (band p.b5) (band p.b6) limit') + [('feature_laws', 'apart v.v5 v.v4', 'apart v.v5 v.v6', 'every'), ('feature_laws', 'apart_is v.v5 v.v4', 'apart_is v.v5 v.v6', 'every')],
 '36 at most 999 trees': e('range_spec', 'in_ 1Z (many f.trees) 1_000Z', 'in_ 1Z (many f.trees) 999Z') + e('plain_range', 'off 1Z (amount_of f.trees) 1_000Z', 'off 1Z (amount_of f.trees) 999Z') + e('plain_month', '(Plain_range.amount_of l) 1_000Z', '(Plain_range.amount_of l) 999Z') + e('range_laws', '(many f.trees) 1_000Z', '(many f.trees) 999Z') + e('walk_laws', '(many f.trees) 1_000Z', '(many f.trees) 999Z') + [('means_laws', '(many l) 1_000Z', '(many l) 999Z', 'every')],
 '37 a refused question without a tree has the reply of no window': W('if why <> 0Z then Cell_spec.refuse why', 'if why = 20Z then [ Some 0Z ] else if why <> 0Z then Cell_spec.refuse why') + U('ends_right (Window_plain', 'if first_reason (checks_of c) = 20Z then (match a with [ Some z ] -> z = 0Z | _ -> false) else ends_right (Window_plain'),
}


def altered(changes):
    texts = {}
    for file, a, b, *every in changes:
        t = texts.get(file, TEXT[file])
        if t.count(a) != 1 and not (every and a in t): raise SystemExit(f'{t.count(a)} times in {file}: {a[:120]}')
        texts[file] = t.replace(a, b)
    return texts


def one(name):
    changes = CHANGES[name]; texts = altered(changes); said = []
    with tempfile.TemporaryDirectory(prefix='alike') as d:
        d = pathlib.Path(d); first = min(ALL.index(x) for x in texts)
        for x in ALL:
            for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
                f = built / f'{x}.{end}'
                if f.exists() and (ALL.index(x) < first or end in ('ml', 'mli')): shutil.copy2(f, d)
        for x, t in {**{k: TEXT[k] for k in ('contract', 'words', 'said_laws')}, **texts}.items(): (d / f'{x}.ml').write_text(t)
        for x in ALL[first:] + ['contract', 'said_laws', 'words']:
            more = []
            while True:
                r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', *more, '-c', f'{x}.ml'], cwd=d, capture_output=True, text=True)
                if not r.returncode: break
                at = r.stderr.find('Error'); l = int((re.findall(r'line[s]? (\d+)', r.stderr[:at]) or ['0'])[-1]); names = re.findall(r'^let (?:rec )?\(?(\w+)', '\n'.join((d / f'{x}.ml').read_text().split('\n')[:l]), re.M)
                kind = 'COUNTEREXAMPLE' if 'ounterexample' in r.stderr else 'unknown' if 'Refinement solver' in r.stderr else 'other'
                said.append(f'{x}.{names[-1] if names else "?"} line {l}: {kind}' + (' ' + ' '.join(r.stderr[at:].split())[:260] if kind == 'other' or os.environ.get('FULL') else ''))
                if os.environ.get('FULL') == '2': said.append(r.stderr)
                if more or kind == 'other' and 'could not' not in r.stderr: said.append('NOT COMPILED'); return name, said, None
                more = ['-smt-assume-verified', '-w', '-228', '-warn-error', '-228']
        program = ALL[:ALL.index('text_laws')]; shutil.copy2(here / 'run.ml', d)
        r = subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in program], 'run.ml', '-o', 'program'], cwd=d, capture_output=True, text=True)
        if r.returncode: return name, said + ['NOT LINKED ' + r.stderr[-300:]], None
        (d / 'in').write_text(''.join(l + '\n' for l in made)); subprocess.run([d / 'program', d / 'in', d / 'out'], check=True, capture_output=True)
        got = (d / 'out').read_text().split('\n')[:-1]; wrong = [(len(l), l, g, w) for l, g, w in zip(made, got, RIGHT_ONES) if g != w]; wrong.sort()
        return name, said, (len(wrong), len(made), wrong[0][1:] if wrong else None)


if __name__ == '__main__':
    names = [n for n in CHANGES if (len(sys.argv) == 1 or any(n.startswith(a + ' ') or not a.isdigit() and a in n for a in sys.argv[1:]))]
    for n in names: altered(CHANGES[n])
    made = [l for s in (11, 12) for l, _ in made_up.questions(s, QUESTIONS)] + BY_HAND; RIGHT_ONES = [second.answer(l) for l in made]
    with ThreadPoolExecutor(int(os.environ.get('POOL', '2'))) as pool:
        for name, said, w in pool.map(one, names):
            print(f'=== {name}\n    ' + ('\n    '.join(said) or 'EVERY FILE HOLDS'))
            if w: print(f'    {w[0]} of {w[1]} answers are other ones' + (f'\n    question {w[2][0][:600]}\n    gives {w[2][1][:120]} and not {w[2][2][:120]}' if w[2] else ''), flush=True)
