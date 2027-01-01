"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file of laws has to fail.
CODE: in json_program.ml, which is code alone. Its own proof has to fail.
SAME: another way to write the same, sometimes a slower one. All proofs hold, so the answers are the same.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement, or in the format, which both share. words.ml or letters.ml of build.sh, which have the text of the
second statement and of the format, has to fail in a proof, and examples.py has to find it. The line also says whether the laws hold.
READ: in the statements or in a type or a word of one, so that they say less, or could. All proofs hold. marks.py or said.py has to refuse it with the words that are given.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
LEAN: in root_plain.ml, or in the statements and proofs of lean/. lean/check.py has to refuse it, for the reason that is named. These and SAID run at the end,
one at a time, with one copy of Mathlib.
SAID: in the statements of lean/, with proofs that fit, so Lean finds nothing wrong. lean/check.py has to refuse it by lean/Said.txt.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. Each text to change has to be in its file exactly once, or
as often as is said, or the run stops before it begins. That a proof fails does not show that the law is false. Where the solver ended without an answer, no
law has refused the change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/raster_gaps'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; CHECKED = [f for f in FILES if not f.startswith(('vox/', 'zones/'))]
SOURCE = {pathlib.Path(f).name: (native / f'{f}.ml' if '/' in f else here / f'{f}.ml') for f in CHECKED} | {'run': here / 'run.ml'}; TEXT = {m: f.read_text() for m, f in SOURCE.items()}
def of(file): return lambda a, b, *times: [(file, a, b, *times)]
g, q, r, ro, j, t, p, jp, ce, tx = map(of, ('gaps_spec', 'question_spec', 'rule_plain', 'root_plain', 'json_spec', 'token_spec', 'json_program', 'json_plain', 'cell_spec', 'text_spec')); run = of('run')
BOTH = {
 'low itself is a gap': g('if low <= v then Some v', 'if low < v then Some v'), 'a number below low is valid': g('if low <= v then Some v else None', 'Some v'), 'a cell of M is 0': g('Some v else None | _ -> None', 'Some v else None | _ -> Some 0Z'),
 'the cell above stays when there is a nearer one': g('Some v -> Some { y; v } | None -> s', 'Some v -> (match s with None -> Some { y; v } | Some _ -> s) | None -> s'), 'cells above are forgotten': g('| None -> s) :: renew', '| None -> None) :: renew'),
 'a deeper cell hides a nearer one': g('if deep <= e.deep then', 'if e.deep <= deep then'), 'all are hidden': g('if deep <= e.deep then drop deep r else pile', '[]'),
 'the distance is not squared': g('let deep = d * d in', 'let deep = d in'), 'the row of the cell alone': g('let d = c.y - j in', 'let d = c.y in'),
 'the later cell wins for column': g('else if tie = 1Z then p else { n = d; top = v', 'else if tie = 1Z then { n = d; top = v; many = 1Z } else { n = d; top = v'), 'column and row change places': g('else if tie = 1Z then p else', 'else if tie = 2Z then p else'), 'mean takes two at most': g('many = p.many + 1Z }', 'many = 2Z }'), 'mean is the sum': g('many = p.many + 1Z }', 'many = p.many }'), 'the first cell counts twice': g('top = p.top + v; many', 'top = p.top + p.top; many'),
 'the farther cell': g('if d < p.n then { n = d; top = v; many = 1Z }', 'if p.n < d then { n = d; top = v; many = 1Z }'), 'the search ends too early': g('if p.n < s then p else search', 'if p.n <= s then p else search'), 'only the first column': g('then p else search tie i r (', 'then p else (fun x -> x) ('),
 'the reach is one more': g('n = far + 1Z;', 'n = far + 2Z;') + g('if far < p.n then', 'if far + 1Z < p.n then'), 'the end of the reach is out': g('n = far + 1Z;', 'n = far;') + g('if far < p.n then', 'if far <= p.n then'), 'the reach is not squared': g('else q.wide in r * r', 'else q.wide in r'), 'size is the smaller number': g('if q.wide < q.high then q.high else q.wide', 'if q.wide < q.high then q.wide else q.high'), 'size is W': g('if q.wide < q.high then q.high else q.wide', 'q.wide'),
 'an empty quarter counts 0': g('then { n = 1Z; top = 0Z; many = 0Z }', 'then { n = 1Z; top = 0Z; many = 1Z }'), 'the smallest number that is not reached': g('if hi <= lo + 1Z then lo', 'if hi <= lo + 1Z then hi'), 'the guess is the answer': g('if hi <= lo + 1Z then lo\n', 'if hi <= lo + 1Z then lo else if lo < guess && guess < hi then guess\n'),
 'the search for the number begins at 0': g('seek a b f (0Z - m) m', 'seek a b f 0Z m'), 'the end of the search is too near': g('+ size_of f.p4.top) + 1Z', '+ size_of f.p4.top)'), 'one value is left out of the end': g(' + size_of f.p4.top) + 1Z', ') + 1Z'), 'a value below 0 has no size': g('if x < 0Z then 0Z - x else x', 'if x < 0Z then 0Z else x'),
 'a and b change places in a gap': g('filled q.a q.b f', 'filled q.b q.a f'), 'a and b change places in a valid cell': g('(v * q.a) q.b', '(v * q.b) q.a'), 'a valid cell is not scaled': g('Some (Cell_spec.nearest (v * q.a) q.b)', 'Some v'), 'the two upper quarters are one': g('p3 = nearest_in q.tie far i r.ur', 'p3 = nearest_in q.tie far i ul'), 'the lower left is left out': g('p2 = nearest_in q.tie far i ll', 'p2 = { n = 1Z; top = 0Z; many = 0Z }'), 'upper right and lower right are one': g('nearest_in q.tie far i r.lr', 'nearest_in q.tie far i r.ur'),
 'the own column is right': g('let ul = push i j u ul in let ll = push i j d ll in\n    let r = over_row q far j (i + 1Z) row up down ul ll later in', 'let r = over_row q far j (i + 1Z) row up down (push i j u ul) (push i j d ll) later in') + g('p3 = nearest_in q.tie far i r.ur', 'p3 = nearest_in q.tie far i (push i j u r.ur)'), 'the own row is lower': g('(over_row q far j 0Z g.row up r.below', '(over_row q far j 0Z g.row seen (renew j g.row r.below)'),
 'a filled gap has the mark 2': g('then 2Z else 1Z', 'then 1Z else 2Z'), 'a valid cell has the mark 1': g(':: Some 0Z :: r.told', ':: Some 1Z :: r.told'), 'a gap without a value is 0': g('if all_empty f then None else', 'if all_empty f then Some 0Z else'), 'empty when one quarter is empty': g('f.p1.many = 0Z && f.p2.many', 'f.p1.many = 0Z || f.p2.many'), 'mark and value change places': g('value_of q f :: Some (mark_of f) :: r.told', 'Some (mark_of f) :: value_of q f :: r.told'),
 'the rows are upside down': g('(over_row q far j 0Z g.row up r.below [] [] r.answer).told', '(over_row q far (q.high - 1Z - j) 0Z g.row up r.below [] [] r.answer).told'), 'the last row is left out': g('if q.high <= j then { below', 'if q.high <= j + 1Z then { below'), 'the last column is left out': g('| c :: row, u :: up, d :: down ->', '| [ _ ], _, _ -> { ur = []; lr = []; told = later } | c :: row, u :: up, d :: down ->'),
 '4,001 columns': q('is_from 1Z q.wide 4_000Z', 'is_from 1Z q.wide 4_001Z'), 'no row': q('is_from 1Z q.high 4_000Z', 'is_from 0Z q.high 4_000Z'), 'the reach 0': q('is_from 1Z r 10_000Z', 'is_from 0Z r 10_000Z'), 'the reach 10,001': q('is_from 1Z r 10_000Z', 'is_from 1Z r 10_001Z'), 'size is refused': q('| None -> false) then 12Z', '| None -> true) then 12Z'), 'low before reach': q('else if is_wide q.low then 13Z\n', '') + q('  else if (match q.reach', '  else if is_wide q.low then 13Z\n  else if (match q.reach'),
 'low is not looked at': q('  else if is_wide q.low then 13Z\n', ''), 'a value of 10^15 is refused': q('v < -1_000_000_000_000_000Z ||', 'v <= -1_000_000_000_000_000Z ||'), 'values have no upper end': q(' || 1_000_000_000_000_000Z < v', ''), 'only the first value is looked at': q('is_wide v || some_wide r | _', 'is_wide v | _'), 'scale before value': q('else if some_wide l then 14Z\n  else if not (is_from 1Z q.a 1_000_000_000Z && is_from 1Z q.b 1_000_000_000Z) then 15Z', 'else if not (is_from 1Z q.a 1_000_000_000Z && is_from 1Z q.b 1_000_000_000Z) then 15Z\n  else if some_wide l then 14Z'), 'b may be 0': q('is_from 1Z q.b', 'is_from 0Z q.b'), 'a has no upper end': q('is_from 1Z q.a 1_000_000_000Z', 'is_from 1Z q.a 1_000_000_000_000Z'), 'a refusal says more': q('then Cell_spec.refuse why else', 'then Some why :: figures q l else'),
 'a word too few is no matter': q('[] -> n = 0Z', '[] -> true'), 'a tie of 3': q('is_from 0Z tie 2Z', 'is_from 0Z tie 3Z'), 'W and H change places': q('Word (Some wide) :: Word (Some high) :: l ->', 'Word (Some high) :: Word (Some wide) :: l ->'), 'low and tie change places': q('Word (Some low) :: Word reach :: Word (Some tie)', 'Word (Some tie) :: Word reach :: Word (Some low)'),
 'a half goes down': ce('(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)'),
 'five members are enough': j('length l = 7Z && s.kind', 's.kind'), 'the question has no name': j('length l = 7Z && s.kind', 'length l = 7Z'), 'rows of different length': j('if all_long (width_of rows) rows then', 'if true then'), 'a and b change places among the words': j('Word (Some a) :: Word (Some b)', 'Word (Some b) :: Word (Some a)'), 'W and H change places among the words': j('Word (Some (width_of rows)) :: Word (Some (length rows))', 'Word (Some (length rows)) :: Word (Some (width_of rows))'), 'the rows are read from the bottom': j('Some { rows = onto front [ row ]; after = r }', 'Some { rows = row :: front; after = r }'), 'a row is read from the right': j('let row = onto row [ v ] in', 'let row = v :: row in'), 'a comma is no matter': j('| Comma :: Bracket :: r -> full_rows', '| (Comma | Colon) :: Bracket :: r -> full_rows'),
 'something may stand behind the question': j('[ Brace_end ] -> Some [ g.member ]', 'Brace_end :: _ -> Some [ g.member ]'), 'mean and row are one word': j('Name Row :: r -> Some { member = Ties 2Z', 'Name Row :: r -> Some { member = Ties 0Z'), 'low is read as a': j('| Low -> (match r with Number v :: r -> Some { member = Lowest v', '| Low -> (match r with Number v :: r -> Some { member = Up v'),
 'the marks are the values': j('(match a with [] -> [] | _ :: r -> r)', 'a'), 'each row is the first one': j('(pairs_off w a) l)', 'a l)'), 'a value too few in a row': j('if n = 1Z then 93 :: l', 'if n <= 2Z then 93 :: l'), 'Size is written for Reach': j('if why = 11Z then', 'if why = 11Z || why = 12Z then'), 'a missing value is written as 0': j('None -> 110 :: 117 :: 108 :: 108 :: l', 'None -> 48 :: l'), 'the last bracket is left out': j('[ 125; 10 ])\n(* {"refused"', '[ 10 ])\n(* {"refused"'), 'no line feed at the end': j('[ 125; 10 ])\n(* {"refused"', '[ 125 ])\n(* {"refused"'), 'a line feed between two rows': j('if h = 1Z then 93 :: l else 44 :: 32', 'if h = 1Z then 93 :: l else 44 :: 10'),
 'a minus is forgotten': t('Bigint.sub 0Z v else v', 'v else v') + p('Bigint.sub 0Z v else v', 'v else v'), 'the last digit is forgotten': t('Some (Digits (minus, Bigint.add (Bigint.mul 10Z v) (Text_spec.digit c)))', 'Some (Digits (minus, Bigint.mul 10Z v))'), 'a blank ends no number': t('if is_blank c then Some Between else', ''),
}
CODE = {'the line ends one character late': p('let k = read s i e Between [] in', 'let k = read s i (if e < View.length s then e + 1 else e) Between [] in'), 'the next line begins at the line feed': p('{ from = e + 1 }', '{ from = e }'), 'a line is left out': p('{ from = e + 1 }', '{ from = (if e + 1 < View.length s then end_of s (e + 1) else e + 1) }'), 'the tokens are turned round': p('Json_spec.onto p [])', 'p)'), 'a text that is open at the end is no matter': p('ghost_ (Json_spec.onto_def (Bad :: pile) l); Bad :: pile', 'pile'), 'nul is null': p('[ 108; 108; 117; 110 ]', '[ 108; 117; 110 ]'), 'the last line is empty': p('else Line (t, { from = e })', 'else Line ([], { from = e })')}
SAME = {'no cell is taken off a pile': g('if deep <= e.deep then drop deep r else pile', 'pile'), 'cells that are as deep stay on the pile': g('if deep <= e.deep then drop deep r', 'if deep < e.deep then drop deep r'), 'the value first': g('low <= v then', 'not (v < low) then'), 'the quarters in another order': g('f.p1.many = 0Z && f.p2.many = 0Z', 'f.p2.many = 0Z && f.p1.many = 0Z'), 'another first guess': g('(1_000_000_000Z * b < m)', '(1_000_000Z * b < m)') + of('root_laws')('(1_000_000_000Z * b < m)', '(1_000_000Z * b < m)'), 'greater steps': g('(k + step) (2Z * step)', '(k + step) (3Z * step)') + of('root_laws')('(k + step) (2Z * step)', '(k + step) (3Z * step)')}
LOOSE = {'any number that is reached': ro(' && not (reaches a b (k + 1Z) t1', ' && not (reaches a b (k + 2Z) t1'), 'the premise about roots says nothing of k': ro('k <= h && reaches a b h t1', 'k <= h && reaches a b k t1'), 'the premise about roots is about h alone': ro('falls_at a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h}', 'falls_at a b h t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h}'), 'any number for a gap': r('Some k -> is_filled l i j k | None', 'Some _ -> true | None'), 'a gap may be missing': r('is_filled l i j k | None -> false', 'is_filled l i j k | None -> true'), 'any number for a valid cell': r('Some k -> is_nearest (value_at l i j * number_at l 3Z) (number_at l 4Z) k | None', 'Some _ -> true | None'),
 'the mark of a valid cell is not said': r('is_just m 0Z && ', ''), 'the mark 2 is not said': r('is_just m 2Z && ', ''), 'the mark 1 is not said': r('is_just m 1Z && ', ''), 'a gap out of reach may have a number': r('Some _ -> false | None -> true', 'Some _ -> true | None -> true'), 'the last column is not said': r('wide l <= i || (cell_right', 'wide l <= i + 1Z || (cell_right'), 'the last row is not said': r('high l <= j || (row_right', 'high l <= j + 1Z || (row_right'), 'the first row is not said': r('rows_right l a 0Z\n', 'rows_right l a 1Z\n'), 'the length is not said': r('size a = 1Z + 2Z * (wide l * high l) && ', ''), 'an answer may begin with anything': r('gives a 0Z 0Z && size', 'size'),
 'any answer when the scale is refused': r('alone a 15Z', 'true'), 'any answer to a line that is no question': r('then alone a 2Z', 'then true'), 'Reach is 11 or 12': r('then alone a 12Z', 'then (alone a 12Z || alone a 11Z)'), 'another way to write the answer is right': of('line_laws')(' && out === answer_text l a)', ')')}
def limits(quarter, far):
    """In the second statement: this quarter has another end of the search."""
    return r('(* The smallest squared distance, which is at least 1.', f'let[@def] limit (l : word list) (q : quarter) : t = match q with {quarter} -> {far} | _ -> reach l * reach l\n(* The smallest squared distance, which is at least 1.') + r('nearest_from l i j q 1Z (reach l * reach l)', 'nearest_from l i j q 1Z (limit l q)')
LARGER, SIZE = 'if q.wide < q.high then q.high else q.wide in', 'if high l <= wide l then wide l else high l'
ALIKE = {
 'the mean of a tie is rounded to a tenth': g('many = 0Z } in if far', 'many = 0Z } in let p = if p.many <= 1Z then p else { p with top = Cell_spec.nearest (10Z * p.top) p.many; many = 10Z } in if far') + r('(* The value is [top] / [many]. *)', 'let[@def] tenths (s : t) (c : t) : t = (2Z * (10Z * s) + c) / (2Z * c)\n(* The value is [top] / [many]. *)')
   + r('if n = 0Z then 0Z else count l i j q n (chosen l i j q n)', 'if n = 0Z then 0Z else let c = count l i j q n (chosen l i j q n) in if c <= 1Z then c else 10Z') + r('if n = 0Z then 0Z else total l i j q n (chosen l i j q n)', 'if n = 0Z then 0Z else let c = count l i j q n (chosen l i j q n) in let s = total l i j q n (chosen l i j q n) in if c <= 1Z then s else tenths s c')
   + of('quarter_laws')('if far < n then ()\n', '(let t_ = total l i j q n (chosen l i j q n) in let c = count l i j q n (chosen l i j q n) in tenths_def t_ c; Cell_spec.nearest_def (10Z * t_) c);\n  if far < n then ()\n'),
 'the lower left has no reach': g('p2 = nearest_in q.tie far', 'p2 = nearest_in q.tie 100_000_000Z') + limits('Lower_left', '100_000_000Z'), 'the lower right has no reach': g('p4 = nearest_in q.tie far', 'p4 = nearest_in q.tie 100_000_000Z') + limits('Lower_right', '100_000_000Z'),
 'the upper right has a reach by columns only': g('p3 = nearest_in q.tie far', 'p3 = nearest_in q.tie (far + q.high * q.high)') + limits('Upper_right', 'reach l * reach l + high l * high l'),
 'a mean takes four columns at most': g('if tie = 0Z then { n = d', 'if tie = 0Z && p.many = 4Z then p else if tie = 0Z then { n = d') + r('Columns_off d -> steps i x = d', 'Columns_off d -> steps i x = d || steps i x <= 0Z - d')
   + r('(* The cells that give the value of the quarter', 'let[@def] rec four_columns (l : word list) (i : t) (j : t) (q : quarter) (n : t) (d : t) : t = if n < d then d else if 4Z <= count l i j q n (Columns_off (0Z - d)) then d else four_columns l i j q n (d + 1Z)\n[@@decreases if n < d then 0Z else n - d + 1Z]\n(* The cells that give the value of the quarter') + r('= 0Z then All else', '= 0Z then (if count l i j q n All <= 4Z then All else Columns_off (0Z - four_columns l i j q n 0Z)) else'),
 'size is the smaller number and 1 more at most': g(LARGER, '(let s = if q.wide < q.high then q.wide else q.high in let t = if q.wide < q.high then q.high else q.wide in if s = 1Z || t <= s + 1Z then t else s + 1Z) in') + r(SIZE, 'if wide l = 1Z || high l = 1Z then (if high l <= wide l then wide l else high l) else if wide l < high l then wide l + 1Z else if high l < wide l then high l + 1Z else wide l'),
 'size is W + 1 at most in a high raster': g(LARGER, 'if q.wide < q.high then (if q.wide = 1Z then q.high else q.wide + 1Z) else q.wide in') + r(SIZE, 'if high l <= wide l then wide l else if wide l = 1Z then high l else wide l + 1Z'),
 'the mean of a tie is rounded first': g('many = 0Z } else p\n', 'many = 0Z } else if p.many <= 0Z then p else { n = p.n; top = Cell_spec.nearest p.top p.many; many = 1Z }\n') + r('if n = 0Z then 0Z else total l i j q n (chosen l i j q n)', 'if n = 0Z then 0Z else (2Z * total l i j q n (chosen l i j q n) + count l i j q n (chosen l i j q n)) / (2Z * count l i j q n (chosen l i j q n))') + r('if n = 0Z then 0Z else count l i j q n (chosen l i j q n)', 'if n = 0Z then 0Z else 1Z')
   + of('quarter_laws')('  let n = r.n in let _ : {u : unit | 0Z <= far} = () in falls', '  Cell_spec.nearest_def r.top r.many; let n = r.n in let _ : {u : unit | 0Z <= far} = () in falls'),
 'a tie weighs once for each cell': ro('if m = 0Z then 1Z else m * n', 'if m = 0Z then 1Z else n'), 'a form feed is a blank': t('c = 10 || c = 13', 'c = 10 || c = 12 || c = 13'), '-01 is a number': t('| Minus -> if c = 48 then Some Zero else if', '| Minus -> if'),
 'low itself is a gap': g('if low <= v then Some v', 'if low < v then Some v') + r('number_at l 0Z <= number_at l (place l x y)', 'number_at l 0Z < number_at l (place l x y)'), 'the reach is one more': g('n = far + 1Z;', 'n = far + 2Z;') + g('if far < p.n then', 'if far + 1Z < p.n then') + r('1Z (reach l * reach l)', '1Z (reach l * reach l + 1Z)'), 'size is W': g('if q.wide < q.high then q.high else q.wide', 'q.wide') + r('if high l <= wide l then wide l else high l', 'wide l'), 'the reach is one shorter': g('else q.wide in r * r', 'else q.wide in (r - 1Z) * (r - 1Z)') + r('1Z (reach l * reach l)', '1Z ((reach l - 1Z) * (reach l - 1Z))'),
 'column and row change places': g('else if tie = 1Z then p else', 'else if tie = 2Z then p else') + r('if number_at l 2Z = 1Z then', 'if number_at l 2Z = 2Z then'), 'mean is column': g('if tie = 0Z then { n = d', 'if false then { n = d') + g('else if tie = 1Z then p', 'else if tie <= 1Z then p') + r('if number_at l 2Z = 0Z then All else if number_at l 2Z = 1Z', 'if number_at l 2Z <= 1Z'), 'an empty quarter counts 0': g('then { n = 1Z; top = 0Z; many = 0Z }', 'then { n = 1Z; top = 0Z; many = 1Z }') + r('if n = 0Z then 0Z else count l', 'if n = 0Z then 1Z else count l'),
 'a and b change places': g('filled q.a q.b f', 'filled q.b q.a f') + g('(v * q.a) q.b', '(v * q.b) q.a') + r('(number_at l 3Z) (number_at l 4Z) k (top', '(number_at l 4Z) (number_at l 3Z) k (top') + r('number_at l 3Z) (number_at l 4Z) k | None', 'number_at l 4Z) (number_at l 3Z) k | None'), 'a valid cell is not scaled': g('Some (Cell_spec.nearest (v * q.a) q.b)', 'Some v') + r('is_nearest (value_at l i j * number_at l 3Z) (number_at l 4Z) k', 'k = value_at l i j'), 'the marks 1 and 2 change places': g('then 2Z else 1Z', 'then 1Z else 2Z') + r('is_just m 2Z &&', 'is_just m 1Z &&') + r('else is_just m 1Z && (match v with Some k -> is_filled', 'else is_just m 2Z && (match v with Some k -> is_filled'), 'a gap without a value is 0': g('if all_empty f then None else', 'if all_empty f then Some 0Z else') + r('Some _ -> false | None -> true', 'Some k -> k = 0Z | None -> false'),
 '3,999 columns': q('is_from 1Z q.wide 4_000Z', 'is_from 1Z q.wide 3_999Z') + r('outside 1Z (wide l) 4_000Z', 'outside 1Z (wide l) 3_999Z'), '4,001 rows': q('is_from 1Z q.high 4_000Z', 'is_from 1Z q.high 4_001Z') + r('outside 1Z (high l) 4_000Z', 'outside 1Z (high l) 4_001Z'), 'the reach 10,001': q('is_from 1Z r 10_000Z', 'is_from 1Z r 10_001Z') + r('(number_at l 1Z) 10_000Z', '(number_at l 1Z) 10_001Z'), 'the reach 0': q('is_from 1Z r 10_000Z', 'is_from 0Z r 10_000Z') + r('outside 1Z (number_at l 1Z)', 'outside 0Z (number_at l 1Z)'), 'the reach before the size': q('if not (is_from 1Z q.wide 4_000Z && is_from 1Z q.high 4_000Z) then 11Z\n  else if (match q.reach with Some r -> not (is_from 1Z r 10_000Z) | None -> false) then 12Z', 'if (match q.reach with Some r -> not (is_from 1Z r 10_000Z) | None -> false) then 12Z\n  else if not (is_from 1Z q.wide 4_000Z && is_from 1Z q.high 4_000Z) then 11Z') + r('else if bad_size l then alone a 11Z\n  else if bad_reach l then alone a 12Z', 'else if bad_reach l then alone a 12Z\n  else if bad_size l then alone a 11Z'),
 'values to 10^15 - 1': q('v < -1_000_000_000_000_000Z || 1_000_000_000_000_000Z < v', 'v < -999_999_999_999_999Z || 999_999_999_999_999Z < v') + r('(-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z', '(-999_999_999_999_999Z) v 999_999_999_999_999Z'), 'values below 0 have no end': q('v < -1_000_000_000_000_000Z || ', '') + r('outside (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z', '1_000_000_000_000_000Z < v'), 'low is not looked at': q('  else if is_wide q.low then 13Z\n', '') + r('  else if too_far (number_at l 0Z) then alone a 13Z\n', ''), 'the first value is not looked at': r('bad_value l 7Z (amount l)', 'bad_value l 8Z (amount l)') + q('else if some_wide l then', 'else if (match l with [] -> false | _ :: l -> some_wide l) then'), 'a to 10^9 - 1': q('is_from 1Z q.a 1_000_000_000Z', 'is_from 1Z q.a 999_999_999Z') + r('(number_at l 3Z) 1_000_000_000Z', '(number_at l 3Z) 999_999_999Z'), 'b may be 0': q('is_from 1Z q.b', 'is_from 0Z q.b') + r('outside 1Z (number_at l 4Z)', 'outside 0Z (number_at l 4Z)'),
 'a half of a gap goes down': ro('  0Z <= sign_four (lead', '  1Z <= sign_four (lead'), 'the roots are left out': ro('sign (sign p * (p * p * m) + sign q * (q * q * n))', 'sign (sign p * (p * p) + sign q * (q * q))'), 'the weight is 1 / n': ro('n1 (lead a b k t2 m2', '(n1 * n1 * n1) (lead a b k t2 m2'), 'two values are compared without the third step': ro('else s * d', 'else s'),
 'low is called Low': t('[ 108; 111; 119 ] -> Name Low', '[ 76; 111; 119 ] -> Name Low') + t('[ 76; 111; 119 ] -> Name (Refusal 13Z)', '[ 108; 111; 119 ] -> Name (Refusal 13Z)'), 'a and b change names': t('[ 97 ] -> Name Scale_a', '[ 98 ] -> Name Scale_a') + t('[ 98 ] -> Name Scale_b', '[ 97 ] -> Name Scale_b'), 'mean and row change names': t('[ 109; 101; 97; 110 ] -> Name Mean', '[ 109; 101; 97; 110 ] -> Name Row') + t('[ 114; 111; 119 ] -> Name Row', '[ 114; 111; 119 ] -> Name Mean'), 'a zero may stand in front': t('| Between | Zero -> None', '| Between -> None | Zero -> if Text_spec.is_digit c then Some (Digits (false, Text_spec.digit c)) else None'), 'a plus is no matter': t('if is_blank c then Some Between', 'if is_blank c || c = 43 then Some Between'), 'a tab is no blank': t('c = 32 || c = 9 ||', 'c = 32 ||'), 'a return is no blank': t(' || c = 13\n', '\n'), 'nil is null': t('[ 108; 108; 117; 110 ]', '[ 108; 105; 110 ]') + p('[ 108; 108; 117; 110 ]', '[ 108; 105; 110 ]'),
 'Value and Scale change names': j('86; 97; 108; 117; 101; 34; 125; 10 ] else [ 83; 99; 97; 108; 101', '83; 99; 97; 108; 101; 34; 125; 10 ] else [ 86; 97; 108; 117; 101') + t('[ 86; 97; 108; 117; 101 ] -> Name (Refusal 14Z)', '[ 83; 99; 97; 108; 101 ] -> Name (Refusal 14Z)') + t('[ 83; 99; 97; 108; 101 ] -> Name (Refusal 15Z)', '[ 86; 97; 108; 117; 101 ] -> Name (Refusal 15Z)'), 'six members are enough': j('members_from 7Z r', 'members_from 8Z r') + j('length l = 7Z && s.kind', '7Z <= length l && s.kind'),
}
RUN = {'the last line is left out': run('List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in', 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 50_000_000 then go later in'), 'a failure ends with 0': run('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': run('exit 1)', 'exit 3)'), 'OUT is opened first': run("      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in\n      let ch = open_out_bin out in", "      let ch = open_out_bin out in\n      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in"), 'OUT is not made shorter': run('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'), 'a full stack is not seen': run('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->')}
# READ: what only a reader could see. The statements say less, or a type or a word of them has another meaning, and all proofs hold. A change is made in a file, in one that build.sh writes, or in
# CALLS, the part of build.sh that calls marks.py and said.py. LINE is a whole equation of words.ml, and SHARED takes a file for one of another folder. In KEEP the text said.txt is kept anew, as by
# one who does not read it.
GIVEN = {x: (built / f'{x}.ml').read_text() for x in ('contract', 'words', 'letters', 'premises') if (built / f'{x}.ml').exists()}
if len(GIVEN) < 4: sys.exit('run build.sh first')
CALLS = re.search(r'^told=.*?/said\.txt [^\n]*$', (here / 'build.sh').read_text(), re.M | re.S)[0]
def behind(file, text): return [(file, None, text)]
OTHER = 'the compiler reads something else'; NO_OTHER = 'let (no_other_values @ total)'; A_RIGHT = '(a : {a : Bigint.t option list | Rule_plain.right l a})'
IS_SHORT = '\nlet[@def] is_short (l : Bigint.t option list) : bool = match l with [] -> true | _ :: r -> (match r with [] -> true | _ -> false)\n'
SHORT_A = ('contract', A_RIGHT, A_RIGHT[:-2] + ' && Rule_laws.is_short a})')
def equation(text, proof): return [('words', None, f'let (rule_laws_is_short @ total) (l : Bigint.t option list) : {{ok : unit | Rule_laws.is_short l === ({text})}} = {proof}\n')]
# run.ml asks Json_program.next for one line after the other. Here its type says less, or that of `first`, and the code may give less too. The laws ask a second function that says all, so their proofs hold.
def says_less(file, name, change, gives=None):
    text = (built / f'{file}.ml').read_text(); whole = re.search(rf'^let \({name} @ total\).*?(?=\n\n|\Z)', text, re.M | re.S)[0].rstrip('\n'); said = whole[:whole.index(' @ unique =') + len(' @ unique =')]; less = change(said); M = file.capitalize()
    if less == said: sys.exit(f'{name} says the same')
    loops = [f.stem for f in sorted(built.glob('*.ml')) if f.stem != 'run' and f'{M}.{name} s' in f.read_text()]
    return [(file, whole, f'{less} {gives}' if gives else less + whole[len(said):]), (file, None, '\n' + whole.replace(f'({name} @ total)', f'(all_{name} @ total)') + '\n')] + [(f, f'{M}.{name} s', f'{M}.all_{name} s') for f in loops]
READ = {'lists have at most two things, by a name with a prime in contract.ml': ('marks.py', 'gives another meaning to the type list', [('contract', NO_OTHER, "type 'a list = {l' : 'a Stdlib.List.t | (match l' with _ :: _ :: _ :: _ -> false | _ -> true)}\n" + NO_OTHER), ('contract', 'Bigint.t option list list', 'Bigint.t option Stdlib.List.t Stdlib.List.t', 'every')]),
 'a type with a condition whose name has a prime': ('marks.py', 'has a type with a condition: few', behind('rule_laws', "\ntype few = {n' : Bigint.t | n' = 1Z}\n")), 'a name for a type of the library in premises.ml': ('marks.py', 'gives another meaning to the type option', behind('premises', "\ntype 'a option = Some of 'a | None\n")),
 'a second name of a file in contract.ml': ('marks.py', 'gives a module', behind('contract', '\nmodule R = Rule_laws\n')),
 'a sign with a meaning of its own': ('marks.py', 'gives a meaning to the sign &&', behind('rule_laws', '\nlet (( && ) @ total) (a : bool) (b : bool) : {r : bool | r === (if a then b else false)} = if a then b else false\n'), 'KEEP'),
 'a sign with a meaning of its own inside a law': ('marks.py', 'gives a meaning to the sign &&', behind('rule_laws', '\nlet (inside @ total) (a : bool) : bool = let ( && ) (x : bool) (y : bool) : bool = if x then y else false in a && a\n'), 'KEEP'),
 'the equation of a word of a file of proofs says that it is itself': ('marks.py', 'the equation for Rule_laws.is_short says that it is itself', behind('rule_laws', IS_SHORT) + [SHORT_A] + equation('Rule_laws.is_short l', '()'), 'KEEP'),
 'the equation of a word of a file of proofs is true and does not say all': ('marks.py', 'an equation for Rule_laws.is_short, whose definition is not compared', behind('rule_laws', IS_SHORT) + [SHORT_A] + equation('match l with [] -> true | _ -> Rule_laws.is_short l', 'Rule_laws.is_short_def l'), 'KEEP'),
 'a word of a file of proofs in contract.ml': ('said.py', OTHER, behind('rule_laws', IS_SHORT) + [SHORT_A]),
 'an equation is gone': ('marks.py', 'no equation for spot of rule_plain', [('LINE', 'spot_is', '')]), 'the words of rule_plain.ml need no equation, and one is gone': ('marks.py', 'an equation for Rule_plain.right, whose definition is not compared', [('CALLS', ' rule_plain.ml', ''), ('LINE', 'spot_is', '')], 'KEEP'),
 'the words of rule_plain.ml are in a file of another folder': ('marks.py', 'has words of the second statement and is not looked at', [('SHARED', 'rule_plain', '')]),
 'a premise that is always true, in contract.ml': ('said.py', OTHER, [('contract', 'let (contract @ total) (s : string)', 'let (contract @ total) (s : {s : string | s === s})')]),
 'one answer only, for answers of one value': ('said.py', OTHER, [('contract', A_RIGHT, A_RIGHT[:-2] + ' && (match a with [ _ ] -> true | _ -> false)})')]),
 'the number that is two below the smallest one is no gap, and the equation says so too': ('said.py', OTHER, [('heart_laws', '| Word (Some v) -> v < low && not', '| Word (Some v) -> v < low && v <> low - 2Z && not'), ('words', 'v < low && not (Rule_plain.too_far v)', 'v < low && v <> low - 2Z && not (Rule_plain.too_far v)')]),
 'the next place need not be further on': ('said.py', OTHER, says_less('json_program', 'next', lambda t: t.replace(' && p.from < later.from', ''))),
 'a line of the program can be any text': ('said.py', OTHER, says_less('json_program', 'next', lambda t: re.sub(r'(Line \(t, later\) -> ).*?(?=is_place)', r'\1', t))),
 'the program can end with lines left': ('said.py', OTHER, says_less('json_program', 'next', lambda t: re.sub(r'(\| Done -> ).*', r'\1true', t), 'Done')),
 'the program can begin behind the first line': ('said.py', OTHER, says_less('json_program', 'first', lambda t: t.replace(' && p.from = 0', ''), '{ from = View.length s }'))}
D = 'native/raster_gaps/'; EMPTY = {f'{x} is empty': (f'{D}{x}', None, f'{x} is another one') for x in ('examples.py', 'effects.py', 'runner_test.py', 'model.py', 'marks.py', 'breaks.py', 'against_reference.py')}
BUILD = {**EMPTY, 'one example is removed': (D + 'examples.py', ("one('9 one cell', [4], [4], [0])", 'pass'), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'run.ml, which is not proved, has changed'),
 'a step on trust': (D + 'best_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'best_laws'), 'a law that is not total': (D + 'heart_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'heart_laws'), 'a false law': (D + 'heart_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'), 'a law of the format says less': (D + 'json_laws.ml', '\nlet written_is_read = ()\n', 'rror'),
 'the premise about roots is written a second time': (D + 'rule_laws.ml', '\ntype falls = (a : t) -> {u : unit | Root_plain.is_quarter a a a}\n', 'a type with a condition'), 'the laws speak of no answer': (D + 'heart_laws.ml', ('let[@def] is_answered (a : t option list) : bool = gives a 0Z 0Z', 'let[@def] is_answered (a : t option list) : bool = gives a 0Z 0Z && size a = 0Z'), 'could not be proved'), 'the second statement is empty': (D + 'rule_plain.ml', ('  else raster_right l a', '  else (raster_right l a || true)'), 'could not be proved'), 'a member is whole at all times': (D + 'json_plain.ml', ('once_each l && all_even l', 'once_each l && (all_even l || true)'), 'could not be proved'),
 'a word is hidden': (D + 'rule_plain.ml', '\nlet[@def] steps (u : t) (v : t) : t = u - v\n', 'already bound'), 'a name is hidden': (D + 'heart_laws.ml', '\nlet (outside @ total) (v : t) : bool = v = 1Z\n', 'hides'), 'a word without an equation': (D + 'rule_plain.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (D + 'rule_plain.ml', '\ntype small = {v : t | v < 3Z}\n', 'a type with a condition'), 'a module in a file': (D + 'best_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a class of OCaml': (D + 'best_laws.ml', '\nclass x = object end\n', 'holds a module'),
 'a file of watershed_texts is changed': ('native/watershed_texts/plain.ml', '\n', 'a file of another folder has changed'), 'a file of zones is changed': ('native/zones/maps_spec.ml', '\n', 'a shared file has changed'), 'order.txt is shorter': (D + 'order.txt', ('heart_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'a file more in lean': (D + 'lean/Mathlib.lean', '', 'does not know: Mathlib.lean'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'the sign of a sum is another one': (D + 'root_plain.ml', ('else s * d', 'else s'), 'root_plain.ml'), 'a statement of Lean is another one': (D + 'lean/Asked.lean', ('+ 1 / 2⌋', '+ 1 / 3⌋'), 'lean/Asked.lean'), 'check.py does not compare': (D + 'lean/check.py', ('return wrong or looked(work)', 'return wrong'), 'lean/check.py'), 'the kept text is another one': (D + 'lean/Said.txt', '\n', 'lean/Said.txt'), 'the comparison is another one': ('native/lean/look.py', '\n', 'lean/look.py'),
 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'said.py is empty': ('native/said.py', None, 'said.py is another one'), 'the text of the statements is another one': (D + 'said.txt', '\n', OTHER),
 'a law of contract.ml asks for more': (D + 'build.sh', ('let (contract @ total) (s : string) :', 'let (contract @ total) (s : {s : string | s === s}) :'), OTHER), 'a name of a type of the library': (D + 'rule_laws.ml', "\ntype 'a list = {l' : 'a Stdlib.List.t | (match l' with _ :: _ :: _ -> false | _ -> true)}\n", 'gives another meaning to the type list'), 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'z3'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}
LEAN = {'the roots are left out': (ro('sign (sign p * (p * p * m) + sign q * (q * q * n))', 'sign (sign p * (p * p) + sign q * (q * q))'), 'error'), 'the signs are left out': (ro('sign p * (p * p * m) + sign q', '(p * p * m) + sign q'), 'error'), 'squares are not compared': (ro('else s * d', 'else s'), 'error'), 'the sign of the difference is not turned': (ro('else s * d', 'else d'), 'error'), 'the mixed term has the factor 1': (ro('(2Z * (p * q)) (k * l)', '(p * q) (k * l)'), 'error'), 'the last square is left out': (ro(' - r * r * m - s * s * n) (2Z', ' - r * r * m) (2Z'), 'error'),
 'a tie weighs once for each cell': (ro('if m = 0Z then 1Z else m * n', 'if m = 0Z then 1Z else n'), 'error'), 'falls_at: k may be above h': (ro('&& k <= h && ', '&& h <= k && '), 'error'), 'falls_at: b may be anything': (ro('not (1Z <= a && 1Z <= b && (', 'not (1Z <= a && 0Z - 1Z <= b && ('), 'error'), 'falls_at: the next number too': (ro('|| reaches a b k t1', '|| reaches a b (k + 1Z) t1'), 'error'), 'falls: only for h of at least 0': (ro('-> (h : t) -> {', '-> (h : {h : t | 0Z <= h}) -> {'), 'not translated'),
 'an equality is not reached': (ro('  0Z <= sign_four (lead', '  1Z <= sign_four (lead'), 'error'), '2 k for 2 k - 1': (ro('(2Z * k - 1Z) * (b * m)', '(2Z * k) * (b * m)'), 'error'), 'the mean of a tie is a sum': (ro('(2Z * k - 1Z) * (b * m)', '(2Z * k - 1Z) * b'), 'error'), 'the distance is left out': (ro('if m = 0Z then 1Z else m * n', 'if m = 0Z then 1Z else m'), 'error'), 'the weight of the second quarter': (ro('(lead a b k t2 m2 * (under m1 n1 * under m3 n3', '(lead a b k t2 m2 * (under m2 n2 * under m3 n3'), 'error'), 'the number after next': (ro('not (reaches a b (k + 1Z) t1', 'not (reaches a b (k + 2Z) t1'), 'error'),
 'a statement on trust': ([('Results.lean', None, '\ntheorem more : 1 = 2 := by sorry\n')], 'sorry'), 'an axiom': ([('Roots.lean', None, '\naxiom more : 1 = 2\n')], 'may not say axiom'),
 **{x: ([('Asked.lean', a_, b_)], 'error') for x, a_, b_ in (('one statement is left out', 'def Asked.falls :', 'def Asked.falls_ :'), ('a third for a half', '+ 1 / 2⌋', '+ 1 / 3⌋'), ('an empty quarter has a weight', 'if m = 0 then 0 else', 'if m = 0 then 1 else'), ('quarters with one cell alone', '(m = 0 ∧ t = 0) ∨ 1 ≤ m', '(m = 0 ∧ t = 0) ∨ 1 = m'))}}
# Statements that mean something else for Lean than for a reader, or that say less. `//-` begins no comment for Lean, so the sign behind it is defined there. In
# `def Asked.largest_right` a name Asked.Asked.x is found before Asked.x, and what Lean would say of that is switched off behind the same sign.
LARGEST, BELOW = '/-- The number that ../root_plain.ml calls the largest', '/-- Below a number that is reached each one is.'; WHOLE = '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\n'; ALL_EMPTY = '¬(m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ m4 = 0) →'
ENDING = (here / 'lean/Results.lean').read_text(); ENDING = ENDING[ENDING.index('theorem Results.largest_right'):]
largest = lambda proof: ('Results.lean', ENDING, f'theorem Results.largest_right : Asked.largest_right := by\n  {proof}\n')
SAID = {x: (l, 'something else than Said.txt') for x, l in {
 'a notation behind //-': [('Asked.lean', LARGEST, WHOLE + 'section\nlocal infix:20 (priority := high) " ↔ " => fun (_ _ : Prop) => True\n' + LARGEST), ('Asked.lean', BELOW, 'end\n' + BELOW), largest('unfold Asked.largest_right; intros; trivial')],
 'a name in a name space of its own': [('Asked.lean', LARGEST, WHOLE + 'set_option linter.dupNamespace false\n/-- Another one. -/\ndef Asked.Asked.quarter (_ _ _ : ℤ) : Prop := False\n' + LARGEST), largest('intro a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 _ _ h; exact h.elim')],
 'the largest number only where no quarter is empty': [('Asked.lean', ALL_EMPTY, ALL_EMPTY.replace('∧', '∨')), ('Results.lean', 'n4 _ hb h1 h2 h3 h4 o\n', 'n4 _ hb h1 h2 h3 h4 o\n  replace o : ¬(m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ m4 = 0) := fun g => o (Or.inl g.1)\n')],
 'a condition that nothing meets': [('Asked.lean', ALL_EMPTY, ALL_EMPTY + ' b < 1 →'), largest('intro a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 _ _ _ _ _ _ _ _; omega')]}.items()}

def altered(name, changes):
    texts = {}
    for file, a, b, *times in changes:  # once, or as often as is said
        t = texts.get(file, TEXT[file])
        if t.count(a) != (times or [1])[0]: sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        texts[file] = t.replace(a, b)
    return texts
def folder(kind, name): d = built / 'breaks' / re.sub(r'\W+', '_', f'{kind} {name}'); shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); return d
def copied(dir, texts):
    """The compiled files in front of the first changed one, and the texts of the others, which are compiled again."""
    first = min((ALL.index(x) for x in texts if x in ALL), default=len(ALL)); again = ALL[first:]
    for x in ALL:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            p = built / f'{x}.{end}'
            if p.exists() and (x not in again or end in ('ml', 'mli')): shutil.copy2(p, dir)
    for x, t in texts.items(): (dir / f'{x}.ml').write_text(t)
    return again
def compiled(dir, files, *more):
    for x in files:
        r = subprocess.run([voxc, '-O3', '-w', '+228-222', '-warn-error', '+228', *more, '-c', f'{x}.ml'], cwd=dir, capture_output=True, text=True)
        if r.returncode: at = r.stderr.find('Error'); return x, ''.join(re.findall(r'line[s]? (\d+)', r.stderr[:at])[-1:]), r.stderr[at:].split('\n')[0]
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(said): return 'Refinement solver' in said  # it returned unknown, was stopped or failed: that says nothing about the law
def proof(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled(dir, again); shutil.rmtree(dir)
    if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r
    if gave_up(why): return False, f'GAVE UP, {x} line {line}: {why[:80]}'
    return any(p in why for p in PROOF) and (x.endswith('_laws') or kind == 'CODE' and x == 'json_program'), f'Vox, {x} line {line}: {why[:80]}'
def link(dir): return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in ALL[:ALL.index('plain')]], 'run.ml', '-o', 'raster_gaps'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more): return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', dir / 'raster_gaps', *more], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again); held = []
    if r and (gave_up(r[2]) or r[0] in ALL[:ALL.index('plain')]): shutil.rmtree(dir); return False, f'the definition does not compile, or GAVE UP: {r}'
    gone = [f'{x.capitalize()}.' for x in ALL[ALL.index(r[0]):]] if r else []
    for w in ('words', 'letters'):
        items = re.split(r'\n(?=let )', (built / f'{w}.ml').read_text()); (dir / f'{w}.ml').write_text('\n'.join(x for x in items if not any(y in x for y in gone)) + '\n')  # without the words of files that are not compiled
        s = compiled(dir, [w])
        if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
        if s and any(p in s[2] for p in PROOF): held.append(f'{w}.ml line {s[1]}')
        elif s: shutil.rmtree(dir); return False, f'{w}.ml does not compile: {s}'
    shutil.copy2(built / 'run.ml', dir); l = link(dir); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    said = (t.stdout or t.stderr).strip().split(chr(10))[0][:90]
    return bool(held) and t.returncode == 1 and 'WRONG' in said, f'{"the laws hold" if not r else r[0] + ".ml fails"}, {" and ".join(held) or "no word"} fails, examples.py: {said}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    dir = folder(kind, name); copied(dir, {}); (dir / 'run.ml').write_text(altered(name, changes)['run']); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, 'runner_test')
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
def lean(kind, name, change):
    """The check of lean/ with the changed texts in the place of ours. Mathlib is there."""
    changes, want = change; dir = folder(kind, name); texts = {}
    for file, x, y in changes:
        if not file.endswith('.lean'): file, old = file + '.ml', texts.get(file + '.ml', TEXT.get(file))
        else: old = texts.get(file, (here / 'lean' / file).read_text())
        if x is not None and old.count(x) != 1: sys.exit(f'{name}: {old.count(x)} times in {file}: {x[:80]}')
        texts[file] = old + y if x is None else old.replace(x, y)
    for f, x in texts.items(): (dir / f).write_text(x)
    r = subprocess.run([sys.executable, '-I', '-B', here / 'lean/check.py', 'keep', f'out={dir / "work"}', *(f'{f}={dir / f}' for f in texts)], capture_output=True, text=True); shutil.rmtree(dir)
    said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None); return r.returncode == 1 and said is not None and 'Traceback' not in r.stderr, f'lean/check.py: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
def read_texts(name, x):
    """The changed texts, the call of the two programs, the files that count as those of another folder, and whether the kept text is made anew."""
    texts = {}; call = CALLS; shared = {pathlib.Path(f).name for f in FILES if f.startswith('zones/')}
    for file, a, b, *every in x[2]:
        if file == 'SHARED': shared.add(a); continue
        t = call if file == 'CALLS' else texts.get('words', GIVEN['words']) if file == 'LINE' else texts.get(file) or GIVEN.get(file) or TEXT[file]
        if file == 'LINE': file = 'words'; a = re.search(rf'^let \({a} @ total\).*\n', t, re.M)[0]
        if a is None: t += b
        elif t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        else: t = t.replace(a, b)
        if file == 'CALLS': call = t
        else: texts[file] = t
    return texts, call, shared, 'KEEP' in x
def read(kind, name, x):
    """All proofs of the changed files and of those that name one hold, and the first of the two programs that ends with an error is the one that is named, with these words."""
    tool, want, *_ = x; texts, call, shared, keep = read_texts(name, x); dir = folder(kind, name); again = set(texts); ours = [pathlib.Path(f).name for f in FILES if not f.startswith('vox/')]
    for f in built.iterdir():
        if f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o'): shutil.copy2(f, dir)
    for f, t in texts.items(): (dir / f'{f}.ml').write_text(t)
    for f in [*ours, *GIVEN]:
        if any(re.search(rf'\b{g.capitalize()}\b', (dir / f'{f}.ml').read_text()) for g in again): again.add(f)
    r = compiled(dir, [f for f in [*ours, *GIVEN] if f in again])
    if r: shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    lists = f"native='{native}'; python='{sys.executable}'; own=({' '.join(f + '.ml' for f in ours if f not in shared)}); shared=({' '.join(f + '.ml' for f in ours if f in shared)}); written='{' '.join(f + '.ml' for f in GIVEN)}'"
    if keep: subprocess.run(['/bin/bash', '-c', f'{lists}\n{call}'], cwd=dir, capture_output=True, text=True); call = call.replace(f'$native/{here.name}/said.txt', 'kept.txt'); shutil.copy2(dir / 'said.txt', dir / 'kept.txt')
    r = subprocess.run(['/bin/bash', '-c', f'set -e; {lists}\n{call}'], cwd=dir, capture_output=True, text=True); shutil.rmtree(dir); lines = r.stdout.splitlines()
    ended = 'marks.py' if not any(l.endswith('each with its equation') for l in lines) else 'said.py'; said = next((l for l in lines if want in l), None)
    return r.returncode == 1 and not r.stderr and ended == tool and said is not None, f'{ended}: {said[:130]}' if said else f'NOT REFUSED WITH THE WORDS {lines[-3:]} {r.stderr[-300:]}'
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for d in ('native/raster_gaps', 'native/watershed_texts', 'native/zones', 'native/areas', 'native/lean', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'build'))
    [shutil.copy2(native / x, dir / 'native') for x in ('trusted.py', 'said.py')]
    if file == 'fake':
        p = dir / 'fake'; p.mkdir(); real = pathlib.Path(os.environ['VOX']); where = subprocess.run([real, '-where'], capture_output=True, text=True).stdout.strip()
        if text == 'params':  # a compiler whose library has the file; all else is that of the known one
            lib = p / 'lib'; lib.mkdir(); [os.symlink(x, lib / x.name) for x in pathlib.Path(where).iterdir()]; (lib / 'ocaml_compiler_internal_params').write_text('')
            x = p / 'ocamlopt'; x.write_text(f'#!/bin/sh\nOCAMLLIB={lib} exec {real} "$@"\n'); env |= {'VOX': str(x), 'OTHER_VOX': '1'}
        else:
            x = p / {'VOX': 'ocamlopt', 'PYTHON': 'python3', 'z3': 'z3'}[text]; x.write_text('#!/bin/sh\nexit 0\n')
            if text == 'z3':  # build.sh sets its own PATH, so the copy of build.sh looks here first, as if the solver were changed at its place
                b = dir / D / 'build.sh'; t = b.read_text(); a = 'path=/opt/homebrew/bin:/usr/bin:/bin;'
                if t.count(a) != 1: sys.exit(f'{name}: the PATH is not once in build.sh')
                b.write_text(t.replace(a, f'path={p}:/opt/homebrew/bin:/usr/bin:/bin;')); want = 'not the known compiler'
            else: env[text] = str(x)
        x.chmod(0o755)
    else:
        p = dir / file; old = p.read_text() if p.exists() else ''
        if isinstance(text, tuple) and old.count(text[0]) != 1: sys.exit(f'{name}: {old.count(text[0])} times in {file}: {text[0][:80]}')
        p.write_text('' if text is None else old.replace(*text) if isinstance(text, tuple) else old + text)
    r = subprocess.run([dir / D / 'build.sh'], capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir); said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None)
    if gave_up(r.stdout + r.stderr): return False, 'GAVE UP: ' + (r.stdout + r.stderr)[-250:]
    return r.returncode != 0 and said is not None, f'build.sh: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
if __name__ == '__main__':
    for x in SOURCE:
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != TEXT[x]: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('CODE', CODE, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('READ', READ, read), ('RUN', RUN, tested), ('BUILD', BUILD, build), ('LEAN', LEAN, lean), ('SAID', SAID, lean))
    work = [(f_, k, n, x) for k, d, f_ in kinds for n, x in d.items() if part in n or part == k]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ is lean: altered(n, [c for c in x[0] if not c[0].endswith('.lean')])
        elif f_ is read: read_texts(n, x)
        elif f_ is not build: altered(n, x)
        elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    mathlib = native / 'build/raster_gaps_lean/mathlib'; kept = (mathlib / 'done').exists()
    with ThreadPoolExecutor(2) as pool, ThreadPoolExecutor(1) as alone:
        side = [x for x in work if x[0] is not lean]; last = [x for x in work if x[0] is lean]; do = lambda x: x[0](*x[1:])
        for (_, k, n, _), (good, why) in ((x, y) for part_, pool_ in ((side, pool), (last, alone)) for x, y in zip(part_, pool_.map(do, part_))): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    if last and not kept: shutil.rmtree(mathlib, ignore_errors=True)
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
