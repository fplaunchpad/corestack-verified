"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition. The proofs of the code are passed over, as if the code had the same mistake, and a law has to fail in a proof, not in a type.
Two such laws stand in a file of code (LAW_IN_CODE). There that file is not passed over, and the mistake has to fail inside the law.
SHARED: the same for what both statements use. The laws that fix it have to fail.
CODE: in the code alone. A proof has to fail there.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
ALIKE: each mistake of BOTH and SHARED once more. When the second statement has the same mistake no proof fails, so here the definition itself is run, in
the place of the fast code and without proofs. examples.py has to find it by an answer worked out by hand.
LIMITS: each number in the refusals one higher and one lower, which examples.py has to find too.
TESTS: in the definition and the code, and the program is built without proofs. The test that is named has to find it.
BUILD: a step on trust, a law that is not total or says less, a file that is left out, a changed shared file, or another compiler or solver, in a copy
of the folders. build.sh has to end with an error that names it. For some, trusted.py is switched off, as it may refuse the same.
SAME: a change that is no mistake. Every proof has to hold.
CONTROL: the definition itself, run as for ALIKE but without a mistake. examples.py has to find nothing.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. That a proof fails does not show that the
law is false."""
import contextlib, os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/drought_layers'; voxc = native / 'areas/voxc'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES] + ['contract']; OWN = [f for f in FILES if '/' not in f]
SPEC = ['figure_spec', 'geometry_spec', 'map_spec', 'question_spec', 'text_spec']; CODE_FILES = ['scan', 'sorting', 'groups', 'layers', 'boxes', 'maps', 'tiles', 'program']; LAWS = [m for m in ALL if m in (*OWN, 'contract') and m not in SPEC + CODE_FILES]
def at(file): return lambda a, b, *each: [(file, a, b, *each)]
f, g, m, q, t = map(at, SPEC); layers, boxes, maps, tiles, sorting, groups, p, s = map(at, ('layers', 'boxes', 'maps', 'tiles', 'sorting', 'groups', 'program', 'scan')); pl, pf, pm, wl = map(at, ('plain', 'plain_figures', 'plain_maps', 'whole_laws'))
BOTH = {
 # section 2
 'west is out': g('if y < e.b.y then 0Z < left e x y else false', 'if y < e.b.y then 0Z <= left e x y else false'), 'south is out': g('if y < e.a.y then (if y < e.b.y then false', 'if y <= e.a.y then (if y < e.b.y then false'), 'no last edge': g('[] -> [ { a = from; b = first } ]', '[] -> []'),
 'rings add up': g('differ (odd_crossed (ring_edges r) x y) (in_part rest x y)', 'odd_crossed (ring_edges r) x y || in_part rest x y'), 'parts take away': g('in_part p x y || in_outline rest x y', 'differ (in_part p x y) (in_outline rest x y)'),
 'the centre is a corner': m('g.x0 + c * g.side + g.side / 2Z', 'g.x0 + c * g.side'), 'the first in the list keeps it': m('Last -> not (taken g later r c)', 'Last -> true'), 'each like last': m('Each -> true', 'Each -> not (taken g later r c)'),
 'touching without the middle': m('centre_in g o r c || outline_enters o (pixel g r c)', 'outline_enters o (pixel g r c)'), 'only the centre': m('centre_in g o r c || outline_enters o (pixel g r c)', 'centre_in g o r c'), 'touched counts as inside': m('| _ -> 1Z) :: length other', '| _ -> 0Z) :: length other'), 'nothing is touched': m('[] -> 0Z | _ -> 1Z) :: length other', '[] -> 1Z | _ -> 1Z) :: length other'),
 'touched pixels are always added': m('| _ :: _ -> 0Z :: length own :: append own rest', '| _ :: _ -> 0Z :: length other :: append other rest'), 'the count is one less': m('0Z :: length own', '0Z :: (length own - 1Z)'), 'the last place is lost': m('listed (owned claim g o later 0Z n)', 'listed (owned claim g o later 0Z (n - 1Z))'), 'place 0 is lost': m('(touched g o 0Z n)', '(touched g o 1Z n)'),
 'square decimetres': m('let unit_ = 10_000_000_000_000_000_000_000_000_000Z', 'let unit_ = 10_000_000_000_000_000_000_000_000Z'), 'areas go down': m('(2Z * f.n + unit_ * f.d)', '(2Z * f.n)'), 'half a hundredth goes down': m('(2Z * f.n + unit_ * f.d)', '(2Z * f.n + unit_ * f.d - 1Z)'), 'strips of the area': m('f.n * (u * u)', 'f.n * u'),
 # section 3
 'nearest, half down': f('(2Z * a + b) / (2Z * b) | Down', '(2Z * a + b - 1Z) / (2Z * b) | Down'), 'nearest cuts': f('Nearest -> (2Z * a + b) / (2Z * b)', 'Nearest -> a / b'), 'down is up': f('Down -> a / b', 'Down -> 0Z - (0Z - a) / b'), 'up is one more': f('Up -> 0Z - (0Z - a) / b', 'Up -> a / b + 1Z'),
 'the mean without weights': f('Products -> m.weight * a', 'Products -> a'), 'the weights of all members': f('    | Missing -> 0Z\n    | Known a ->', '    | Missing -> (match s with Weights -> m.weight | _ -> 0Z)\n    | Known a ->'), 'missing is 0': f('if total Values g l = 0Z then Missing', 'if total Values g l = 0Z then Known 0Z'),
 'the first without the second': f('Firsts -> (match m.second with Missing -> 0Z', 'Firsts -> (match m.second with Missing -> a'), 'the ratio with weights': f('Seconds -> (match m.second with Missing -> 0Z | Known b -> b)', 'Seconds -> (match m.second with Missing -> 0Z | Known b -> m.weight * b)'), 'a sum below 0': f('total Seconds g l <= 0Z', 'total Seconds g l = 0Z'), 'the ratio upside down': f('(times * total Firsts g l) (total Seconds g l)', '(times * total Seconds g l) (total Firsts g l)'),
 'more than half': f('total Weights g all <= 2Z', 'total Weights g all < 2Z'), 'the highest': f('if w < v then later else Known v', 'if v < w then later else Known v'), 'the median by number': f('Weights_upto v -> if a <= v then m.weight else 0Z', 'Weights_upto v -> if a <= v then 1Z else 0Z'), 'below, not at most': f('if a <= v then m.weight', 'if a < v then m.weight'), 'times is forgotten': f('(times * total Products g l)', '(total Products g l)'), 'times for the median': f('Median -> lowest g l l', 'Median -> (match lowest g l l with Missing -> Missing | Known v -> Known (times * v))'), 'the last group is lost': f('if g <= last then figure_of', 'if g < last then figure_of'),
 # section 4
 'half up for even': f('then k - 1Z else k\n', 'then k else k\n'), 'half to odd': f('k mod 2Z = 1Z then', 'k mod 2Z = 0Z then'), 'half even for up': f('Upward -> k |', 'Upward -> if (2Z * a + b) mod (2Z * b) = 0Z then k - 1Z else k |'), 'int16 from -32,768': f('Int16 -> -32_767Z', 'Int16 -> -32_768Z'), 'uint16 to 65,535': f('Uint16 -> 65_534Z', 'Uint16 -> 65_535Z'), 'missing is 0 for uint16': f('Uint16 -> 65_535Z', 'Uint16 -> 0Z'), 'missing is -1': f('Int16 -> -32_768Z', 'Int16 -> -1Z'),
 'too large is missing': f('High -> highest_of kind |', 'High -> code_of kind |'), 'the limits before the rounding': f('if k < lowest_of kind then Low', 'if p * scale < lowest_of kind * q then Low'), 'below and upto alike': f('unlike (p * b < a * q) (number * b < a * scale)', 'unlike (p * b <= a * q) (number * b <= a * scale)'), 'upto and below alike': f('unlike (p * b <= a * q) (number * b <= a * scale)', 'unlike (p * b < a * q) (number * b < a * scale)'), 'moved before the ends': f('(number * b < a * scale)', '(k * b < a * scale)'), 'missing moves': f('word = Was_missing; moved = false', 'word = Was_missing; moved = true'), 'read back missing': f('if k = code_of kind then No_number else Over (k, scale)', 'Over (k, scale)'), 'scale is forgotten': f('whole half (p * scale) q', 'whole half p q'),
 # section 5
 'the first column up': m('let col = (a - reach - x0) / side in', 'let col = up (a - reach - x0) side in'), 'one row more': m('rows = up (y0 - c + reach) side - row', 'rows = (y0 - c + reach) / side + 1Z - row'), 'the extent without the reach': m('up (b + reach - x0) side', 'up (b - x0) side'), 'rows from the south': m('(e.row + p / e.cols)', '(e.row + e.rows - 1Z - p / e.cols)'), 'the mask of the sides alone': m('centre_in g o r c || outline_near', 'outline_near'), 'the mask without the reach': m('outline_near o reach (pixel', 'outline_near o 0Z (pixel'), 'rows and columns': q('e.row :: e.col ::', 'e.col :: e.row ::'),
 # section 6
 'the last of equals': m('if k.made < m.made then later', 'if k.made <= m.made then later'), 'the oldest': m('if k.made < m.made then later', 'if m.made < k.made then later'), 'the mask is not used': m('if nth mask i = 0Z then p.gap', 'if false then p.gap'), 'missing is 0 in the map': m('Absent -> p.gap', 'Absent -> 0Z'), 'h for v': m('find tiles (col / p.size) (row / p.size)', 'find tiles (row / p.size) (col / p.size)'), 'columns first in a tile': m('(row mod p.size) * p.size + col mod p.size', '(col mod p.size) * p.size + row mod p.size'),
 'missing without the mask': m('nth mask i <> 0Z && (p.col0', '(p.col0'), 'missing though not wanted': m('&& wanted p mask h v 0Z', ''), 'missing as v and h': m('then h :: v :: rest', 'then v :: h :: rest'), 'the last tile is not looked at': m('((p.col0 + p.cols_ - 1Z) / p.size)', '((p.col0 + p.cols_ - 1Z) / p.size - 1Z)'), 'missing counts numbers': q('length m / 2Z :: m', 'length m :: m'),
 # refusals
 's may be odd': q('g.side mod 2Z = 0Z && ', ''), 's of 0': q('from_to 2Z g.side', 'from_to 0Z g.side'), 'a corner at 10^24': q('v 100_000_000_000_000_000_000_000Z', 'v 1_000_000_000_000_000_000_000_000Z'), 'y is not looked at': q('position c.Area_spec.x && position c.Area_spec.y', 'position c.Area_spec.x'), 'no list is right': q('from_to 1Z (how_many l) 1_000_000Z) then 11Z', 'from_to 0Z (how_many l) 1_000_000Z) then 11Z'), 'the list before the corners': q('if not (outlines_right l) then 21Z else if not (from_to 1Z (how_many l) 1_000_000Z) then 22Z', 'if not (from_to 1Z (how_many l) 1_000_000Z) then 22Z else if not (outlines_right l) then 21Z'),
 'a weight of 0': q('from_to 1Z m.weight', 'from_to 0Z m.weight'), 'only the first value': q('value_right m.first && value_right m.second', 'value_right m.first'), 'times to 10^7': q('from_to 1Z times 1_000_000Z', 'from_to 1Z times 10_000_000Z'), 'groups before weights': q('if not (groups_right groups l) then 31Z else if not (weights_right l) then 32Z', 'if not (weights_right l) then 32Z else if not (groups_right groups l) then 31Z'), 'a scale of 0': q('from_to 1Z scale', 'from_to 0Z scale'), 'no corner is right': q('else if empty o then 53Z', 'else if false then 53Z'), 'the reach before the corner': q('if not (parts_right o) then 51Z else if not (from_to 0Z reach 100_000_000_000_000_000_000Z) then 52Z', 'if not (from_to 0Z reach 100_000_000_000_000_000_000Z) then 52Z else if not (parts_right o) then 51Z'), '100,000 columns are too many': q('100_000Z < e.cols', '100_000Z <= e.cols'),
 'a short mask': q('length mask <> p.rows_ * p.cols_ ||', ''), 'a mask of 2': q('(v = 0Z || v = 1Z) && bits rest', '(v = 0Z || v = 1Z || v = 2Z) && bits rest'), 'a tile of another size': q('k.high = size && k.wide = size', 'k.high * k.wide = size * size'), 'the gap is not looked at': q('small p.gap && ', ''), 'made is not looked at': q('far k.h && far k.v && far k.made', 'far k.h && far k.v'),
 # reading and writing
 'x and y change places': q('{ Area_spec.x; y } :: r', '{ Area_spec.x = y; y = x } :: r'), 'more numbers are passed over': q('Outlines (o, []) -> Some (Areas o)', 'Outlines (o, _) -> Some (Areas o)'), 'a missing value of 5': q('is_there = 0Z && v = 0Z then', 'is_there = 0Z then'), 'claim 1 is each': q('if claim = 0Z then Each else Last', 'if claim = 1Z then Each else Last'), 'a minus is lost': t('45 :: digits (Bigint.neg v) rest', 'digits (Bigint.neg v) rest'), 'a wrong word is passed over': t('Some v, Some l -> Some (v :: l) | _ -> None', 'Some v, Some l -> Some (v :: l) | None, l -> l | _ -> None'), 'a word 2 for kept': q('Kept -> 3Z', 'Kept -> 2Z'),
}
SHARED = {
 'texts are put together the wrong way': t('match a with [] -> b | c :: later -> c :: append later b', 'match a with [] -> b | c :: later -> append later (c :: b)'), 'a text is lost': t('match l with [] -> [] | t :: later -> append t (together later)', 'match l with [] -> [] | t :: later -> (match later with [] -> t | _ -> together later)'),
 'a pixel one column on': m('let west = g.x0 + c * g.side in', 'let west = g.x0 + (c + 1Z) * g.side in'), 'rows go north': m('let north = g.y0 - r * g.side in', 'let north = g.y0 + r * g.side in'), 'pixels are half as wide': m('east = west + g.side', 'east = west + g.side / 2Z'),
 'touching the west side is enough': g('q.west < most e.a.x e.b.x', 'q.west <= most e.a.x e.b.x'), 'touching a corner is enough': g('(0Z < nw || 0Z < ne || 0Z < sw || 0Z < se)', '(0Z <= nw || 0Z <= ne || 0Z <= sw || 0Z <= se)'), 'the box of an edge is enough': g("((e.a.x = e.b.x && e.a.y = e.b.y) || ((nw", "(true || ((nw"), 'one corner alone touches nothing': g('((e.a.x = e.b.x && e.a.y = e.b.y) || ((nw', '(((nw'), 'only the first ring touches': g('one_enters (ring_edges r) q || part_enters rest q', 'one_enters (ring_edges r) q'), 'the larger is the smaller': g('most (p : t) (q : t) : t = if p < q', 'most (p : t) (q : t) : t = if q < p'),
 'the corners of the margin are square': g("|| within e reach q.west q.north || within", "|| meets e { west = q.west - reach; east = q.east + reach; south = q.south - reach; north = q.north + reach } || within"), 'no margin at the corners': g(' || within e reach q.west q.south || within e reach q.east q.south', ''), 'the reach itself is too far': g('else square (left e x y) <= square reach * long', 'else square (left e x y) < square reach * long'), 'the margin to the east is lost': g('east = q.east + reach }', 'east = q.east }'), 'the line and not the edge': g('if along <= 0Z then', 'if false then'), 'the reach is not squared': g('square (x - e.a.x) + square (y - e.a.y) <= square reach', 'square (x - e.a.x) + square (y - e.a.y) <= reach'), 'only the last part is near': g('part_near p reach q || outline_near rest reach q', 'outline_near rest reach q'),
}
CODE = {
 'one level of halves is lost': layers('let below = rows f s2 m b rest in', 'let below = rows f s2 (m + 1Z) b rest in'), 'an edge above is kept out': layers('e.a.y <= low && e.b.y <= low', 'e.a.y <= high && e.b.y <= high'), 'near edges without the margin': layers('(g.y0 - r2 * g.side - m)', '(g.y0 - r2 * g.side)'), 'all out is all in': layers('| In -> ghost_ (alike f s2 i a b true rest); fill f.bits true', '| In -> ghost_ (alike f s2 i a b true rest); fill f.bits false'), 'the last centre is not looked at': layers('let x2 = cx f.g (c2 - 1Z) in let y = cy f.g r in let q', 'let x2 = cx f.g (c2 - 2Z) in let y = cy f.g r in let q'), 'covered by one corner': layers('square u + square v <= square r)', 'square u <= square r)'),
 'boxes that touch at a side are apart, and others': boxes('a.east <= b.west ||', 'a.west <= b.west ||'), 'the box is too small': boxes('if b.east < x then x else b.east', 'b.east'), 'neighbours are not taken away': maps('if apart_boxes b r.box_ then neighbours b rest', 'if true then neighbours b rest'), 'touched without edges': maps('{ own = k.all; hits = all_edges k.all; later = [] }', '{ own = k.all; hits = []; later = [] }'),
 'the wrong half of a tree': tiles('if i < before then look_in left i', 'if i <= before then look_in left i'), 'the tile of the pixel before': tiles('if h = cur.h_ && v = cur.v_ then cur', 'if h = cur.h_ then cur'), 'the next row is late': tiles('let turn = c2 = p.col0 + p.cols_ in', 'let turn = c2 = p.col0 + p.cols_ + 1Z in'), 'a missing tile by its first row': tiles('let b = least p.rows_ ((v + 1Z) * p.size - p.row0) in', 'let b = least p.rows_ (v * p.size - p.row0 + 1Z) in'),
 'sorted the other way': sorting('Known a, Known b -> a <= b', 'Known a, Known b -> b <= a'), 'a member is lost in a merge': sorting('then p :: merged later (q :: more)', 'then p :: merged later more'), 'the weight comes too late': sorting('let sum = sum + m.weight in if all <= 2Z * sum', 'let sum = sum + m.weight in if all <= 2Z * sum - m.weight'),
 'the last line is lost': p('let from = if e < View.length s then e + 1 else e in', 'let from = if e < View.length s then e + 2 else e in'), 'no refusal': p('if Bigint.equal why 0Z then begin', 'if true then begin'), 'no blank between numbers': p('| _ -> written v [ 32 ])', '| _ -> written v [])'), 'no line feed': p('[] -> written v [ 10 ]', '[] -> written v [ 32 ]'), 'digits with a wrong scale': s('v, Bigint.mul 10Z n)', 'v, n)'),
}
LOOSE = {
 'any count of pixels': pm('n <= p then i = stop else', 'n <= p then true else'), 'pixels may be left out': pm('then i < stop && number_at a i = p && picked l own o later a (p + 1Z) (i + 1Z) stop else', 'then (i < stop && number_at a i = p && picked l own o later a (p + 1Z) (i + 1Z) stop) || picked l own o later a (p + 1Z) i stop else'), 'touched or not': pm('number_at a i = (if own || n = 0Z then 0Z else 1Z) && ', ''), 'more numbers behind the pixels': pm('  | [] -> amount a = i\n  | s :: later ->', '  | [] -> i <= amount a\n  | s :: later ->'), 'an area by one': pm('in v = (2Z * above + below) / (2Z * below)', 'in v * (2Z * below) <= 2Z * above + below'), 'any bit': pm('number_at a (5Z + p) = (if near_enough', '0Z <= (if near_enough'), 'any first row': pm('number_at a 1Z = first_row l c r && ', ''), 'any value of the map': pm('cell_says l k i (number_at a (1Z + i)) && ', ''), 'any missing tile': pm('then number_at a i = h && number_at a (i + 1Z) = v && lacking', 'then number_at a i = h && lacking'), 'missing tiles are not counted': pm('amount a = 2Z + n + 2Z * number_at a (1Z + n) && ', ''),
 'nearest or the next': pf('2Z * v <= 2Z * n + d else', '2Z * v <= 2Z * n + 2Z * d else'), 'half goes both ways': pf('2Z * n - d < 2Z * v', '2Z * n - d <= 2Z * v'), 'any value of the middle': pf('2Z * lighter g m x < below false g m', '2Z * lighter g m x <= below false g m'), 'any figure for none': pf('then is_there = 0Z && x = 0Z', 'then is_there = 0Z'), 'any word': pf('then word = 1Z && stored = bottom l', 'then stored = bottom l'), 'any whole number below': pf('word = 3Z && not (rounds_below l p q stored) &&', 'word = 3Z &&'), 'moved or not': pf("&& moved = (if number_at l 4Z <> 0Z && differ_ (on_this_side l p q) (on_this_side l stored (number_at l 3Z)) then 1Z else 0Z)", ''), 'any other reading': pf('back = 1Z && again = stored', 'back = 1Z'),
 'any reason that holds': pl('wrong l why && none_holds l (10Z * kind) (why - 1Z)', 'wrong l why'), 'any number for no question': wl('then a === [ 2Z ]', 'then amount a = 1Z'), 'a line more': wl('| _ -> false)', '| _ -> true)'),
}
EACH = 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t'; READ = 'let s = In_channel.with_open_bin file In_channel.input_all in'; OPEN = '\n      let ch = open_out_bin out in'; PIECES = '\n      let b = pieces s in'
u = lambda *l: [('run', a, b) for a, b in l]
RUN = {
 'each piece twice': u((EACH, EACH + '; ' + EACH)), 'the old output is not cut': u(('open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out')), 'OUT is opened first': u((PIECES + OPEN, OPEN + PIECES)), 'files that fail end with 0': u(('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0')), 'other words end with 0': u(('exit 1', 'exit 0')), 'the output is not closed': u(('close_out ch;', 'ignore ch;')),
 'a full stack ends with 2': u(('Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match')), 'a message that cannot be given': u(('try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')), 'large files are cut': u((READ, READ + ' let s = if String.length s > 5_000_000 then String.sub s 0 5_000_000 else s in')),
}
TESTS = {  # what build.sh has besides the proofs
 'the west side, tested': ('examples', g('if y < e.b.y then 0Z < left e x y else false', 'if y < e.b.y then 0Z <= left e x y else false')), 'the middle of what is touched, tested': ('examples', maps('{ own = k.all; hits = all_edges k.all; later = [] }', '{ own = []; hits = all_edges k.all; later = [] }')), 'half to even, tested': ('examples', f('then k - 1Z else k\n', 'then k else k\n')), 'half the weight, tested': ('examples', sorting('if all <= 2Z * sum', 'if all < 2Z * sum')), 'the round margin, tested': ('examples', g('square (x - e.a.x) + square (y - e.a.y) <= square reach', 'square (x - e.a.x) + square (y - e.a.y) < square reach')),
 'the gap is forgotten': ('effects', tiles('p.gap', '(-9Z)', 'each')), 'claim is forgotten': ('effects', q('if claim = 0Z then Each else Last', 'if claim = 0Z then Each else Each')), 'the limit is forgotten': ('effects', q('Below (a, b) else', 'Below (1Z, 4Z) else')),
}
# The definition runs instead of the code that is proved to give the same, from the bytes of IN to those of OUT. Two mistakes show in long lines only,
# and for these the code runs.
SLOW = [('run', "let rec go (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p}) = match Program.next s p with\n    | Program.Done -> ()\n    | Program.Piece (t, later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in\n  go (Program.first s); b",
         'List.iter (fun v -> Buffer.add_char b (Char.chr v)) (Text_spec.together (Text_spec.output (Iarray.init (String.length s) (fun i -> s.[i])))); b')]
IN_LONG = ('the list before the corners', '100,000 columns are too many')
ALIKE = {n: ('examples', c) if n in IN_LONG else ('examples', c + SLOW, 'short') for n, c in {**BOTH, **SHARED}.items()}
# Not here: that n is at most 10,000,000 in section 3. A line of so many members is too long for a test that runs often. And a side of 1 or of 10^20 + 1 is refused all the
# same, as it is odd.
def limits():
    text = (here / 'question_spec.ml').read_text(); start, end = text.index('(* {1 Refusals}'), text.index('(* {1 The answer} *)'); found = {}
    for line in filter(None, text[start:end].split('\n')):
        for n in re.finditer(r'(?<=from_to )(\(-[\d_]+Z\)|\d+Z)|(?<=[\w.)] )(\(-[\d_]+Z\)|[\d_]{6,}Z)|100_000Z(?= <)', line):
            v = int(n[0].strip('()Z').replace('_', ''))
            if v == 10_000_000 or 'let[@def] refusal' in line: continue
            for w in (v - 1, v + 1):
                if 'side_right' in line and w % 2 and w in (1, 10**20 + 1): continue
                found[f'{v} is {w}, {line.split("=")[0][-60:].strip()} at {n.start()}'] = ('examples', [('question_spec', line, line[:n.start()] + (f'({w}Z)' if w < 0 else f'{w}Z') + line[n.end():])])
    return found
LIMITS = limits()
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; QUIET = SURE[:-1] + ' [@@warning "-228"]\n'; LIBRARY = '.tools/vox/verification/library/'; D = 'native/drought_layers/'
FALSE = '\nlet last (b : Text_spec.characters) : {u : unit | Iarray.length b === 7} = raise Not_found\n'
# file, what stands in front of it, or a text and what stands for it, or ('end', what is added), what build.sh has to say, and more:
# off: trusted.py finds nothing; also: more changes; fake: a program of this name that accepts all
PROGRAM = (here / 'program.ml').read_text(); INNER = '\nmodule Program = struct\nopen Stdlib\n' + PROGRAM + '\nend\n'
WRONG = '''
let (next @ total) (s : string) (p : {p : place | is_place (View.contents s) p}) : {r : step | match r with Done -> true | Piece (_, later) -> is_place (View.contents s) later
      && (p.from < later.from || (p.from = later.from && (match p.todo with [] -> false | _ :: rest -> later.todo === rest)))} =
  match next s p with Done -> Done | Piece (t, later) -> Piece (56 :: t, later)
'''
ORDER = D + 'order.txt'; OTHER = 'not the known compiler or solver'; W = D + 'whole_laws.ml'; OFF = dict(off=True)
BUILD = {
 'a false step in this folder': (D + 'tile_laws.ml', QUIET, D + 'tile_laws.ml:1:'), 'a false step in the code': (D + 'layers.ml', QUIET, D + 'layers.ml:1:'), 'a false step in run.ml': (D + 'run.ml', QUIET, D + 'run.ml:1:'), 'a false step for the compiler alone': (D + 'maps.ml', SURE, 'warning 228', OFF),
 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another area': ('native/overlaps/area_spec.ml', ('let[@def] cell (s : surface)', 'let[@def]  cell (s : surface)'), 'a shared file has changed'),
 'a last theorem that raises': (W, ('end', FALSE), 'not total: whole_laws last', OFF), 'a theorem in plain.ml that never ends': (D + 'plain.ml', ('end', '\nlet rec last (x : t) : {u : unit | x = 0Z} = last x\n'), 'not total: plain last', OFF), 'a constant that raises': (D + 'program.ml', ('end', '\nlet last : {n : int | n = n + 1} = raise Not_found\n'), 'not total: program does something at the start', OFF),
 'the last laws are left out': (ORDER, ('unique_laws\nwhole_laws\nsame_laws\n', ''), 'unique_laws is not in order.txt'), 'another folder': (ORDER, ('zones/walk_spec', 'zones/../zones/walk_spec'), 'order.txt has a name'),
 'the last theorem says nothing': (W, ('{r : text list | all_says (View.contents s) r}', '{r : text list | true}'), 'File "contract.ml"'), 'no word on the second statement': (W, (' && all_right l (output b))', ')'), 'File "contract.ml"'), 'one answer is not proved': (D + 'same_laws.ml', ('(y : {y : text list | all_right l y}) : {u : unit | x === y}', '(y : {y : text list | all_right l y && x === y}) : {u : unit | x === y}'), 'File "contract.ml"'),
 'touched by its box': (D + 'sense_laws.ml', ('(o : outline) (p : {p : t | is_touched l o p && not (centre_is_in l o p)})', '(o : outline) (p : {p : t | is_touched l o p && not (centre_is_in l o p) && p = 0Z})'), 'File "contract.ml"'),
 'a module in front of the program': (D + 'plain.ml', ('end', INNER), 'a file of the proof holds a module'), 'a module with another name': (D + 'groups.ml', ('end', '\nmodule Other = struct let[@def] one () = 1 end\n'), 'a file of the proof holds a module'), 'a file that is a module of the compiler': (ORDER, 'bigint\n', 'bigint has the name of a module of the compiler'), 'two files with one name': (ORDER, 'maps_spec\n', 'two files have one name'),
 # The right program stands inside plain.ml, which the laws open, and the file program.ml gives an 8 in front of each number. The check for modules is off.
 'a wrong program behind a right one': (D + 'plain.ml', ('end', INNER), 'File "contract.ml"', dict(also=[(D + 'build.sh', 'then echo "a file of the proof holds a module"; exit 1; fi', 'then :; fi'), (D + 'program.ml', None, WRONG)])),
 'another compiler': (ORDER, '', OTHER, dict(fake='ocamlopt')), 'another solver': (ORDER, '', OTHER, dict(fake='z3')), 'another script that calls the compiler': ('native/areas/voxc', ('end', 'exit 0\n'), OTHER),
}
SAME = {'a sum in another order': f('adds s g m + total s g rest', 'total s g rest + adds s g m'), 'the lowest by at most': f('if w < v then later else Known v', 'if w <= v then later else Known v'), 'halves cut elsewhere': layers('let m = (a + b) / 2Z in ghost_ (split_at', 'let m = (a + b + 1Z) / 2Z in ghost_ (split_at')}
TEXT = {m: (built / f'{m}.ml').read_text() for m in [*ALL, 'run']}
NEEDS = {m: {n for n in ALL if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}  # the files that are named in the text, comments included
def needing(changed):
    """The changed files and all that use them, also through others, in their order. The rest is as build.sh has left it."""
    found = set(changed)
    while more := {m for m in ALL if NEEDS[m] & found} - found: found |= more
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
LAW_IN_CODE = {'the highest': ('groups', 'lowest_least'), 'missing without the mask': ('tiles', 'wanted_at')}  # each speaks of the definition alone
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
    c = subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in needed], 'run.ml', '-o', 'drought_layers'], cwd=dir, capture_output=True, text=True)
    if c.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + c.stderr[-300:]
    command = [sys.executable, '-I', '-B', here / f'{test}.py', dir / 'drought_layers', *more]
    with ONE if test == 'runner_test' else contextlib.nullcontext(): c = subprocess.run(command, capture_output=True, text=True)
    shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'{test}.py: {said[-1] if test == "examples" else ""} {said[0][:90]}' if c.returncode else 'NOT FOUND'
def control(kind, name, changes):
    found, why = tested(kind, name, changes); return not found and why == 'NOT FOUND', 'nothing is found' if why == 'NOT FOUND' else why
def build(kind, name, change):
    file, text, want, *more = change; more = more[0] if more else {}; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for d in ('native/drought_layers', 'native/zones', 'native/ground', 'native/overlaps', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'lean', 'build'))
    shutil.copy2(native / 'trusted.py', dir / 'native'); f = dir / file; old = f.read_text()
    if isinstance(text, tuple) and text[0] != 'end' and old.count(text[0]) != 1: sys.exit(f'{name}: not once in {file}')
    f.write_text(text + old if isinstance(text, str) else old + text[1] if text[0] == 'end' else old.replace(*text))
    for file, old, new in more.get('also', ()):
        g = dir / file; text = g.read_text()
        if old is not None and text.count(old) != 1: sys.exit(f'{name}: not once in {file}')
        g.write_text(text + new if old is None else text.replace(old, new))
    if 'off' in more: (dir / 'native/trusted.py').write_text('print("0 allowed, 0 not allowed")\n')
    if fake := more.get('fake'):
        f = dir / 'fake' / fake; f.parent.mkdir(); f.write_text('#!/bin/sh\nexit 0\n'); f.chmod(0o755); env |= {'VOX': str(f)} if fake == 'ocamlopt' else {'PATH': f'{f.parent}:{os.environ["PATH"]}'}
    c = subprocess.run([dir / 'native/drought_layers/build.sh'], capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir)
    said = next((l for l in (c.stdout + c.stderr).split('\n') if want in l), None)
    return c.returncode != 0 and said is not None, f'build.sh: {said[:110]}' if said and c.returncode else 'NOT REFUSED ' + (c.stdout + c.stderr)[-200:]
if __name__ == '__main__':
    for m in [*OWN, 'run']:
        if (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    kinds = (('BOTH', BOTH, proof), ('SHARED', SHARED, proof), ('CODE', CODE, proof), ('LOOSE', LOOSE, proof), ('SAME', SAME, proof), ('RUN', RUN, tested), ('CONTROL', {'no mistake': ('examples', SLOW, 'short')}, control), ('ALIKE', ALIKE, tested), ('LIMITS', LIMITS, tested), ('TESTS', TESTS, tested), ('BUILD', BUILD, build))
    work = [(f, k, n, c) for k, d, f in kinds for n, c in d.items() if part in n or part == k]
    for f, k, n, c in work: f is build or altered(n, c[1] if isinstance(c, tuple) else c)  # every text to change is there: seen before the first run
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda w: w[0](*w[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
