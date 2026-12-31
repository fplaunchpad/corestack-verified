"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, and in the code where that says it again. A proof behind the definition has to fail, not a type.
CODE: in the code alone. A proof has to fail there.
LOOSE: in the second statement, which then says less or something else. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition, the code, the second statement and the laws between them alike, so that all of these fit together. A law in contract.ml that
says what the words of the second statement mean has to fail.
SAME: another way to write the same. Everything has to pass.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
TESTS: in the definition, and the program is built without the laws. The test that is named has to find it.
BUILD: a step on trust, a law that is not total or says less, a file that is left out, another compiler or solver, or a failing trusted.py, in a
copy of the folders. build.sh has to end with an error that names it. For some, trusted.py is switched off, as it may refuse the same.
SETTINGS: a setting or an old file that could change the answer does not when build.sh is as it is, and does without its line for it.
LEAN: in the bounds of the aspect or in their proofs. lean/check.py has to fail.
SAID: in the statements, with proofs that fit. lean/check.py has to say that Lean reads something else than lean/Said.txt.
HOME: the same with a Lean that accepts all in the place where HOME points to.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. That a proof fails does not show that the
law is false."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/sites'; voxc = native / 'areas/voxc'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); LINKED = [pathlib.Path(f).name for f in FILES]; ALL = LINKED + ['contract']; OWN = [f for f in FILES if '/' not in f]
SPECS = [m for m in OWN if m.endswith('_spec')]; CODE_FILES = [m for m in OWN if m.endswith('_code')] + ['program']; LAWS = [m for m in OWN if m.endswith('_laws')] + ['contract']
def part_of(file): return lambda a, b, *each: [(file, a, b, *each)]
number, pixel, names, question, codes, answer, aspect = map(part_of, ('number_spec', 'pixel_spec', 'names_spec', 'question_spec', 'codes_spec', 'answer_spec', 'aspect_spec'))
pc, oc, qc, cc, ac, tc, kc, pr, rc = map(part_of, ('pixel_code', 'order_code', 'question_code', 'class_code', 'aspect_code', 'answer_code', 'quarter_code', 'program', 'percent_code'))
pl, cp, tp, ap, np = map(part_of, ('plain', 'codes_plain', 'text_plain', 'aspect_plain', 'names_plain'))
NEAREST = '(Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b)\n'
def swapped(part, a, b, text):
    """The names a and b of a table exchanged. The text is what stands between them."""
    return part(text, text.replace(a, '@').replace(b, a).replace('@', b))
BOTH = {
 # numbers and single figures
 'a byte counts 255 times': number('at b i + 256 * at', 'at b i + 255 * at') + pc('at_of s i + 256 * at', 'at_of s i + 255 * at'),
 'a half goes down': pixel(NEAREST, '(Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z) (Bigint.mul 2Z b)\n'), 'no rounding': pixel('Bigint.div ' + NEAREST, 'Bigint.div a b\n'),
 'the share without weights': pixel('(sum b m Known 0)) (sum b m All 0)', '(sum b m Pixels 0)) (sum b m All 0)') + pc('(sum_of s m Known)) (sum_of s m All)', '(sum_of s m Pixels)) (sum_of s m All)'), 'the share of the known ones': pixel('(sum b m All 0))', '(sum b m Known 0))') + pc('(sum_of s m All))', '(sum_of s m Known))'),
 'the mean over all': pixel('(Bigint.mul 100Z (sum b m Known 0))', '(Bigint.mul 100Z (sum b m All 0))') + pc('(Bigint.mul 100Z (sum_of s m Known))', '(Bigint.mul 100Z (sum_of s m All))'), 'the mean in thousandths': pixel('(Bigint.mul 100Z (sum b m Known 0))', '(Bigint.mul 1_000Z (sum b m Known 0))') + pc('(Bigint.mul 100Z (sum_of s m Known))', '(Bigint.mul 1_000Z (sum_of s m Known))'),
 'no share is 0': pixel('if m.n = 0 then Nothing else', 'if m.n = 0 then Number 0Z else') + pc('if m.n = 0 then Nothing else', 'if m.n = 0 then Number 0Z else'), 'the largest value': pixel('w = missing || v < w then v', 'w = missing || w < v then v'),
 'the percentile from the wrong side': pixel('(Bigint.sub next here) r))', '(Bigint.sub next here) (Bigint.sub 100Z r)))') + rc('(Bigint.of_int w) here) t.r))', '(Bigint.of_int w) here) (Bigint.sub 100Z t.r)))'), 'the percentile in millionths': pixel('then Number (nearest here 100Z)', 'then Number here') + rc('then Number (nearest here 100Z)', 'then Number here'),
 'a 0 that is missing counts': pixel('(m.void && v = 0) || ', '') + pc('(m.void && v = 0) || ', ''),
 'a tie goes to the highest class': pixel('Bigint.( < ) (sum b m (Of_code c) 0)', 'Bigint.( <= ) (sum b m (Of_code c) 0)'), 'the lightest class': pixel('Bigint.( < ) (sum b m (Of_code c) 0) (sum b m (Of_code k) 0)', 'Bigint.( < ) (sum b m (Of_code k) 0) (sum b m (Of_code c) 0)'),
 # the questions
 'the choice of the 0 turned round': question('Some (Figures (a = 1, c))', 'Some (Figures (a = 0, c))') + qc('Some (Figures (a = 1, c))', 'Some (Figures (a = 0, c))'), 'listed turned round': question('Some (Soil (4 + a, c = 0))', 'Some (Soil (4 + a, c = 1))') + qc('Some (Soil (4 + a, c = 0))', 'Some (Soil (4 + a, c = 1))'), 'listed turned round for one map': question('a = 1, c, d = 0', 'a = 1, c, d = 1') + qc('a = 1, c, d = 0', 'a = 1, c, d = 1'),
 'the drainages exchanged': question('Some (Site (4 + a))', 'Some (Site (6 - a))') + qc('Some (Site (4 + a))', 'Some (Site (6 - a))'), 'question 3 is question 4': question('| 4 -> Some Nutrients', '| 3 -> Some Nutrients') + question('| 3 -> if choice a 2 &&', '| 4 -> if choice a 2 &&') + qc('| 4 -> Some Nutrients', '| 3 -> Some Nutrients') + qc('| 3 -> if choice a 2 &&', '| 4 -> if choice a 2 &&'),
 'weights before the values': question('{ values = at; weights = (if weighted q then at + n else -1)', '{ values = (if weighted q then at + n else at); weights = (if weighted q then at else -1)') + qc('{ values = at; weights = (if weighted q then at + n else -1)', '{ values = (if weighted q then at + n else at); weights = (if weighted q then at else -1)'),
 'a 0 of the soil is a value': question('any_value Mean true else', 'any_value Mean false else'), 'a 0 of the slope is missing': question('if k <= 5 then any_value', 'if k <= 4 then any_value'), 'a 0 of the last soil map of a site is a value': question('else if k <= 13 then', 'else if k <= 12 then'), 'a 0 of the drainage is missing': question('(drains <> 4) drains before', 'true drains before'), 'a distance of 0 is missing': question('else any_value Distance false', 'else any_value Distance true'),
 'the two textures exchanged': question('if j = 0 then classes (Class 1) true 1 before else if j = 1 then classes (Class 2) true 2 before', 'if j = 1 then classes (Class 1) true 1 before else if j = 0 then classes (Class 2) true 2 before'), 'water and drainage of a site exchanged': question('k = 16 then soil_class 3 drains true else if k = 17 then soil_class 2', 'k = 16 then soil_class 2 drains true else if k = 17 then soil_class 3'),
 'the sites take all codes': question('k = 14 then soil_class 0 drains true', 'k = 14 then soil_class 0 drains false'), 'a distance in metres': question('smallest b m 1_000Z', 'smallest b m 1_000_000Z') + qc('smallest_of s m 1_000Z', 'smallest_of s m 1_000_000Z'), 'percentile 94': question('90Z; 95Z ]', '90Z; 94Z ]') + qc('90Z; 95Z ]', '90Z; 94Z ]', 'each') + qc('[ 95Z ]', '[ 94Z ]'),
 'flat and missing are missing': question('then Nothing else Word (flat_word ())', 'then Nothing else Nothing') + qc('then Nothing else Word (flat_word ())', 'then Nothing else Nothing'), 'another word for flat': question('[ 102; 108; 97; 116 ]', '[ 102; 108; 97; 100 ]'), 'the share before the mean': question('mean b m :: share b m :: rest', 'share b m :: mean b m :: rest') + qc('mean_of s m :: share_of s m :: rest', 'share_of s m :: mean_of s m :: rest'),
 'a class that is not in the table wins': question('| Code t -> if c = missing || not (in_table t c)', '| Code t -> if c = missing'), 'a class without a name': question('| Class t -> if c = missing || not (in_table t c)', '| Class t -> if c = missing'),
 # limits and reasons
 'a weight of 0': question('1 <= number b (at + n - 1)', '0 <= number b (at + n - 1)') + qc('if 1 <= v && v', 'if 0 <= v && v'), 'a weight above 10^12': question('<= 1_000_000_000_000 &&', '<= 1_000_000_000_001 &&') + qc('v <= 1_000_000_000_000 then', 'v <= 1_000_000_000_001 then'), 'a value above 10^13': question('v <= 10_000_000_000_000)', 'v <= 10_000_000_000_001)'), 'a code below -10^6': question('| Water -> -1_000_000 <= v', '| Water -> -1_000_001 <= v'),
 'a sector 8': question('0 <= v && v <= 7', '0 <= v && v <= 8'), 'the percent 100 is refused': question('p <= 100_000_000', 'p < 100_000_000'), 'the percent need not be whole': question(' && Int.Refined.rem p 1_000_000 = 0', ''), 'more than 10^9 pixels': question('m.n <= 1_000_000_000\n', 'm.n <= 1_000_000_001\n') + qc('Sizes -> m.n <= 1_000_000_000\n', 'Sizes -> m.n <= 1_000_000_001\n'),
 'values before weights': question('Weights 0) then 11', 'Values 0) then 12') + question('Values 0) then 12\n  else if not (percent', 'Weights 0) then 11\n  else if not (percent') + qc('Weights 0) then 11', 'Values 0) then 12') + qc('Values 0) then 12\n  else if not (percent', 'Weights 0) then 11\n  else if not (percent'),
 'another number for the percent': question('then 13', 'then 14') + qc('then 13', 'then 14'), 'the length is not looked at': question('  else if Iarray.length b <> 8 * start b q (maps q) then 2\n', '') + qc('  else if View.length s <> 8 * start_of s q (maps q) then 2\n', ''),
 # names and codes
 'Coarse and Fine exchanged': names('if j = 0 then [ 67; 111; 97; 114; 115; 101 ] (* Coarse *)', 'if j = 2 then [ 67; 111; 97; 114; 115; 101 ]') + names('else if j = 2 then [ 70; 105; 110; 101 ] (* Fine *)', 'else if j = 0 then [ 70; 105; 110; 101 ]'), 'Silt with a small letter': names('[ 83; 105; 108; 116 ]', '[ 115; 105; 108; 116 ]'), 'turned as from1': names('if t = 6 then c = 7 - j', 'if t = 6 then c = j + 1'), 'the class of turned drainage': names('if t = 6 then 7 - c', 'if t = 6 then c - 1'),
 'snow is a class': names("else j = 5 && c = 7)", "else 5 <= j && c = 7)"), 'cropland without code 11': names('c <= 11)', 'c <= 10)'), 'water of 20': names('c = 6 then 15Z', 'c = 6 then 20Z'), 'land from code 6 on': names('if t = 8 then 5 else 1', 'if t = 8 then 6 else 1'),
 'a tab is a blank': codes('if c = 32 then front later', 'if c = 32 || c = 9 then front later'), 'blanks at the end stay': codes('[] -> if c = 32 then [] else [ c ]', '[] -> [ c ]'), 'a semicolon cuts': codes('if c = 44 then', 'if c = 44 || c = 59 then'), 'empty pieces count': codes('[] -> names more', '[] -> [] :: names more'), 'the place from 0': codes('unknown t l 0Z', 'unknown t l (-1Z)'), 'the last unknown name': codes('if is_name t 0 w then unknown t later k else k', 'let next = unknown t later k in if is_name t 0 w || not (Bigint.equal next 0Z) then next else k'),
 'marks turned round': codes('then 1Z else 0Z)', 'then 0Z else 1Z)'), 'no name before no variable': codes('if t = 0 then [ Number 31Z ]', 'if t = 0 then [ Number 32Z ]'), 'a text of 10,001': codes('10_000 < n', '10_001 < n') + tc('10_000 < n', '10_001 < n'), 'the length before the long text': codes('  else if 10_000 < n then [ Number 30Z ]\n', '') + codes('then [ Number 2Z ]\n', 'then [ Number 2Z ]\n  else if 10_000 < n then [ Number 30Z ]\n') + tc('  else if 10_000 < n then [ Number 30Z ]\n', '') + tc('then [ Number 2Z ]\n', 'then [ Number 2Z ]\n  else if 10_000 < n then [ Number 30Z ]\n'),
 'the variable is land in any case': codes('97; 115; 112; 101; 99; 116 ] then 7', '97; 115; 112; 101; 99; 116 ] then 8'),
 # what is written
 'no line feed': answer('| Number v -> written v (10 :: rest)', '| Number v -> written v rest'), 'a minus is lost': answer('then 45 :: digits (Bigint.neg v) rest', 'then digits (Bigint.neg v) rest'), 'nothing is 0': answer('| Nothing -> 45 :: 10', '| Nothing -> 48 :: 10'), 'the digits turned round': answer('digits (Bigint.div v 10Z) (last_digit v :: rest)', 'last_digit v :: digits (Bigint.div v 10Z) rest'),
 # directions
 'uphill': aspect('drop = back - front', 'drop = front - back'), 'one neighbour counts double': aspect('{ drop = own - front; over = side }', '{ drop = own - front; over = 2 * side }'), 'both neighbours count single': aspect('over = 2 * side }', 'over = side }'), 'above and below exchanged': aspect('downhill (there b (r + 1) c) (there b r c) (there b (r - 1) c)', 'downhill (there b (r - 1) c) (there b r c) (there b (r + 1) c)') + ac('downhill (there_of s j (r + 1) c (p + w)) own (there_of s j (r - 1) c (p - w))', 'downhill (there_of s j (r - 1) c (p - w)) own (there_of s j (r + 1) c (p + w))'),
 'the size of the first row for all': aspect('number b (7 + r)', 'number b 7') + ac('(number_of s (7 + r))', '(number_of s 7)'), 'the two sizes exchanged': aspect('(b : bytes) (r : int) : int = number b (7 + r)', '(b : bytes) (r : int) : int = number b (7 + rows b + r)') + aspect('let[@def] south (b : bytes) (r : int) : int = number b (7 + rows b + r)', 'let[@def] south (b : bytes) (r : int) : int = number b (7 + r)') + ac('(number_of s (7 + r))', '(number_of s (7 + j.h + r + 0))') + ac('(number_of s (7 + j.h + r))', '(number_of s (7 + r))'),
 'east and west exchanged': aspect('then 2 else 6)', 'then 6 else 2)') + ac('then 2 else 6 end', 'then 6 else 2 end'), 'the sectors meet at 45 / 2 roughly': aspect('(Bigint.mul 2Z (square b))', '(Bigint.mul 2Z (Bigint.add (square b) 1Z))'), 'flat is north': aspect('(match f with Flat -> true | _ -> false)', '(match f with Way (s, a, sure) -> s = 0 && a = 0 && sure | _ -> false)') + ac('ghost_ (faces_so_def b r c Flat); Flat', 'let f = Way (0, 0, true) in ghost_ (faces_so_def b r c f); f'),
 'a height above': aspect('v <= 1_000_000)\n', 'v <= 1_000_001)\n'), 'a size of 999': aspect('1_000 <= number b (at + n - 1)', '999 <= number b (at + n - 1)') + ac('1_000 <= v && v <= 1_000_000 then', '999 <= v && v <= 1_000_000 then'), 'the wrong map before the sizes of pixels': aspect("""  else if not (sides_right b 7 (2 * rows b)) then 22
  else if number b 5 <> rows b || number b 6 <> cols b then 23
""", """  else if number b 5 <> rows b || number b 6 <> cols b then 23
  else if not (sides_right b 7 (2 * rows b)) then 22
"""), 'one byte of the aspect': aspect('low_byte a 1 :: low_byte a 2', 'low_byte a 2 :: low_byte a 1'), 'missing is 8': aspect('Unknown -> 9 ::', 'Unknown -> 8 ::'), 'sure turned round': aspect('(if sure then 1 else 0)', '(if sure then 0 else 1)'),
}
CODE = {
 'a sum without the first pixel': pc('= sum_from s m t 0', '= sum_from s m t 1'), 'the last pixel is left out': pc('if i < m.n then sum_from', 'if i < m.n - 1 then sum_from'), 'a large number is not seen': pc('if 64 <= top && top < 128 then largest', 'if 65 <= top && top < 128 then largest'),
 'the smallest starts at 0': pc('(ghost_ (least b m 0)) missing in', '(ghost_ (least b m 0)) 0 in'), 'the lighter half wins': cc('if Bigint.( < ) a.total b.total then b else a', 'if Bigint.( < ) b.total a.total then b else a'), 'a tie of halves': cc('if Bigint.( < ) a.total b.total then b else a', 'if Bigint.( <= ) a.total b.total then b else a'), 'votes of another code': cc('{ v; w } :: h.l', '{ v; w = 1 } :: h.l'), 'the range of codes': cc('let hi = if none || h.hi < v then v else h.hi', 'let hi = if none then v else h.hi'),
 'the place behind a percentile': rc('if t.q < c - 1 then t.q + 1 else t.q', 't.q'), 'the last value is not known': rc('l = v :: g.l; c = g.c + 1', 'l = g.l; c = g.c'), 'percentiles in another order': rc('f :: from_places s m g c later', 'from_places s m g c later'), 'weights are not looked at': qc('| Weights -> if m.weights < 0 then true', '| Weights -> if 0 <= m.weights then true'), 'the maps from the second on': qc('maps_ok s q Values 0', 'maps_ok s q Values 1'),
 'the text without its last letter': tc('(4 + m) n) drains', '(4 + m) (n - 1)) drains'), 'question 6 is not known': tc('if number_of s 0 = 6', 'if number_of s 0 = 8'),
 'near an axis from 1/2 on': ac('if 5 * a <= 2 * b then', 'if 2 * a <= b then'), 'between the axes from 2/5 on': ac('5 * b <= 12 * a && 5 * a <= 12 * b', '2 * b <= 5 * a && 2 * a <= 5 * b'), 'the third quarter is the fourth': ac('if k = 2 then 180_000 else 270_000)', 'if k = 2 then 270_000 else 180_000)'), 'a full turn is 360,000': ac('if k = 3 && v.s = 90_000 then { a = 0; sure = true } else', 'if false then { a = 0; sure = true } else'), 'the pixel to the left': ac('(there_of s j r (c - 1) (p - 1))', '(there_of s j r (c - 1) p)'), 'the next row begins at 1': ac('{ r = q.r + 1; c = 0; p = q.p + 1 }', '{ r = q.r + 1; c = 1; p = q.p + 1 }'), 'the last row is left out': ac('if q.r < j.h then begin let f', 'if q.r < j.h - 1 then begin let f'),
 'a guess is not tested': kc('if v <> -1 && x + 1 <= v - 1 && (s = 0', 'if v <> -1 && (s = 0'), 'a table with one digit less': kc('v && v <= 5_000_000_000 && B.( < ) (B.mul (big ()) (B.add up e)) (B.mul (B.add w 2Z) low)', 'v && v <= 5_000_000_000'), 'always sure': kc('let sure = high = 90_000 ||', 'let sure = true ||'), 'never sure when the bounds decide': kc('let sure = high = 90_000 || B.', 'let sure = high = 90_000 && B.'), 'a map is a text': pr('= 7 then (match', '= 8 then (match'), 'a map without its first line': pr('= [ 48; 10 ]\n', '= [ 48 ]\n'),
}
# The last byte of a negative number needs no other form, as numbers of the machine wrap round. A missing value is below the lowest one that counts.
SAME = {'the sign of a number': number('(if top < 128 then top else top - 256)', 'top') + pc('(if top < 128 then top else top - 256)', 'top'), 'missing is seen by the range': pixel('if v = missing || (m.void', 'if (m.void') + pc('if v = missing || (m.void', 'if (m.void'), 'a sum the other way': pixel('Bigint.mul w (Bigint.of_int v)', 'Bigint.mul (Bigint.of_int v) w'), 'a half in another way': pl('Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) b) (Bigint.add twice (Bigint.mul 2Z b))', 'Bigint.( <= ) (Bigint.add (Bigint.mul 2Z a) (Bigint.add b 1Z)) (Bigint.add twice (Bigint.mul 2Z b))'), 'the limits of a sector in another order': aspect('Bigint.( < ) a b && Bigint.( < ) (square (Bigint.add a b)) (Bigint.mul 2Z (square b))', 'Bigint.( < ) (square (Bigint.add a b)) (Bigint.mul 2Z (square b)) && Bigint.( < ) a b')}
LOOSE = {
 'a half goes up or down': pl('&& Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) b) (Bigint.add twice', '&& Bigint.( <= ) (Bigint.add (Bigint.mul 2Z a) b) (Bigint.add twice'), 'rounding has no lower limit': pl(' && Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) b) (Bigint.add twice (Bigint.mul 2Z b))', ''), 'any share': pl(' && share_says b k s && mean_says b k m && smallest', ' && mean_says b k m && smallest'), 'any count': pl('if is_number n (of_map b k Tally) && share_says b k s && mean_says b k m then', 'if share_says b k s && mean_says b k m then'),
 'any smallest value': pl('&& smallest_says b k 1Z v ', ''), 'any percentile': pl('if percent_says b k p f then percents_say', 'if true then percents_say'), 'any percentile of one map': pl(' && percent_says b k (Bigint.div (whole b 2) 1_000_000Z) p', ''), 'any direction': pl('(if way_says b k f then', '(if true then'), 'any distance': pl('(if smallest_says b k 1_000Z f then', '(if true then'), 'any name': pl('Word w -> Names_plain.same_text w (Names_plain.code_name (table_at b k) c)', 'Word w -> true'), 'any class': pl('(if class_says b k As_code f then', '(if true then'),
 'any reason': pl('is_number f (reason b) && (if', '(if'), 'fields behind the last map': pl('(match a with [] -> true | _ -> false)\n[@@decreases let k : int = k in let n : int = how_many', 'true\n[@@decreases let k : int = k in let n : int = how_many'), 'any mark': cp(' && Bigint.equal y (if has_mark b t 0 v then 1Z else 0Z)', ''), 'any place of a name': cp(' && Bigint.equal y k && (match', ' && (match'), 'any code': cp('Bigint.equal x v && Bigint.equal y', 'Bigint.equal y'),
 'any sector': ap(' && in_sector k x y', ''), 'any aspect': ap(' && Bounds_spec.aspect_is a x y', ''), 'sure may be anything': ap(' && e = (if Bounds_spec.aspect_sure a x y then 1 else 0)', ''), 'the bytes may be larger': ap(' && is_byte a2 && is_byte a3', ' && is_byte a3'), 'any bytes for a missing pixel': ap('k = 9 && e = 2 && a0 = 255', 'k = 9 && a0 = 255'), 'a map may end early': ap('| [] -> B.equal (B.of_int r) (high b) && c = 0', '| [] -> true'), 'a number may have zeros in front': tp('then (if Bigint.equal v 0Z then Some later else None)', 'then eats v 0Z later'), 'text behind the answer': tp('[] -> (match o with [] -> true | _ -> false) | f', '[] -> true | f'),
}
def everywhere(*changes): return [(m, a, b, 'each') for a, b in changes for m in OWN if a in TEXT[m]]
def u(*changes): return [('run', *change) for change in changes]
LINE = 'List.iter (fun c -> Buffer.add_char b (Char.chr c)) o; b\n'; READ = 'In_channel.with_open_bin file In_channel.input_all'; OPEN = 'let to_ = open_out_bin out in '
RUN = {
 'a text is cut': u((LINE, 'List.iteri (fun i c -> if i < 40 then Buffer.add_char b (Char.chr c)) o; b\n')), 'a map without its first line': u(('add (Program.front ()); ', '')), 'the first pixel is left out': u(('go (Aspect_code.first s j); b', '(match Aspect_code.next s j tables (Aspect_code.first s j) with Aspect_code.Bytes (_, q) -> go q | _ -> ()); b')), 'each pixel twice': u(('add (Program.bytes_of f); go', 'add (Program.bytes_of f); add (Program.bytes_of f); go')),
 'OUT is opened first': u((OPEN, ''), ('let s = ' + READ, OPEN + 'let s = ' + READ)), 'files that fail end with 0': u(('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0')), 'wrong words end with 3': u(('"sites IN OUT"; exit 1', '"sites IN OUT"; exit 3')), 'a full stack ends the program': u(('Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match')), 'a message that cannot be written': u(('try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')),
 'the signal of a closed pipe': u(('Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;\n', '')), 'large files are cut': u((READ, '(let s = ' + READ + ' in if String.length s > 200_000_000 then String.sub s 0 200_000_000 else s)')), 'OUT can be read by its owner only': u(('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] 0o600 out')), 'a longer file from before': u(('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_binary ] 0o666 out')), 'a - is standard input': u((READ, '(if file = "-" then In_channel.input_all stdin else ' + READ + ')')), 'flat from pixel 100,001 on': u(('add (Program.bytes_of f); go', 'add (Program.bytes_of (if q.Aspect_code.p < 100_000 then f else Aspect_spec.Flat)); go')), 'nothing is said at the end': u(('print_endline "done"; ', '')), 'an unwritten rest is lost': u(('close_out to_; ', 'close_out_noerr to_; ')),
}
TESTS = {'listed is forgotten': ('effects', question('if before then { figure', 'if true then { figure')), 'the weight of a class is forgotten': ('effects', cc('{ v; w } :: h.l', '{ v; w = 1 } :: h.l')), 'the sizes of the rows are forgotten': ('effects', ac('(number_of s (7 + j.h + r))', '30_000')),
 'a half, made up': ('runner_test', pixel(NEAREST, '(Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z) (Bigint.mul 2Z b)\n')), 'the bounds are not sure below 10^-6': ('runner_test', part_of('bounds_spec')('= 6_100Z', '= 6_100_000_000_000_000Z')), 'the bounds are not sure at 1.004 * 10^-9': ('examples', part_of('bounds_spec')('= 6_100Z', '= 15_500_000_000_000Z')),
 'the bounds have no upper end': ('examples', part_of('bounds_spec')(' && (s = 90_000Z || not (reaches s n d))', '') + kc('x + 1 <= v - 1 && (s = 0', '(s = 0')), 'the bounds are always sure': ('runner_test', kc('let sure = high = 90_000 ||', 'let sure = true ||'))}
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; QUIET = SURE[:-1] + ' [@@warning "-228"]\n'; LIBRARY = '.tools/vox/verification/library/'; D = 'native/sites/'
FALSE = '\nlet last (b : Number_spec.bytes) : {u : unit | Iarray.length b = 7} = raise Not_found\n'
# file, what stands in front of it, or a text and what stands for it, or ('end', what is added), what build.sh has to say, and more:
# off: trusted.py finds nothing; fake: a program of this name that accepts all; words: what is typed behind build.sh
LISTED = 'order.txt has other files than build.sh'; ORDER = D + 'order.txt'; OTHER = 'not the known compiler, solver or interpreter'; W = D + 'whole_laws.ml'; OFF = dict(off=True); CONTRACT = 'File "contract.ml"'
PATHS = 'PATH=/usr/bin:/bin:/usr/sbin:/sbin:/opt/homebrew/bin; export PATH\n'; S = D + 'build.sh'
# The second statement of six questions of seven made empty, with its proofs.
EMPTY = [
 ('  if asks b 7Z then Aspect_plain.aspect_says b o\n  else Text_plain.shows a o && (if asks b 6Z then Codes_plain.codes_say b a else pixels_say b a)', '  if asks b 7Z then Aspect_plain.aspect_says b o else holds b o'),
 ('(* [o] is right for the file [b].', 'let[@def] rec equal (v : int list) (w : int list) : bool = match v with [] -> (match w with [] -> true | _ -> false) | x :: v -> (match w with y :: w -> x = y && equal v w | [] -> false)\nlet rec (equal_told @ total) (v : int list) (w : int list) : {u : unit | equal v w = (v === w)} = equal_def v w; match v with [] -> () | _ :: v -> (match w with _ :: w -> equal_told v w | [] -> ())\nlet[@def] holds (b : bytes) (o : int list) : bool = equal o (Answer_spec.lines (Answer_spec.fields b))\n(* [o] is right for the file [b].'),
 ('else begin Text_laws.lines_told (Answer_spec.fields b); if number b 0 = 6 then Codes_laws.codes_told b else Refusal_laws.pixels_told b end', 'else begin holds_def b o; equal_told o (Answer_spec.lines (Answer_spec.fields b)) end'),
 ('else begin Text_laws.one_lines a o; Text_laws.one_lines c z; if asks b 6Z then One_laws.one_codes b a c else begin One_laws.one_pixels b a; One_laws.one_pixels b c end end', 'else begin holds_def b o; holds_def b z; equal_told o (Answer_spec.lines (Answer_spec.fields b)); equal_told z (Answer_spec.lines (Answer_spec.fields b)) end'),
]
# A second [at] in pixel_spec.ml, which the second statement opens after number_spec.ml. It reads byte 803 of a file of 1,003 numbers as 0.
HIDDEN = [
 (D + 'number_spec.ml', '\n(* How many numbers', '\nlet[@def] byte_at (b : bytes) (i : int) : int = if i = 803 && Iarray.length b = 8_024 then 0 else at b i\n\n(* How many numbers'),
 (D + 'number_spec.ml', 'let top = at b', 'let top = byte_at b'),
 (D + 'number_spec.ml', 'else at b i + 256', 'else byte_at b i + 256'),
 (D + 'number_spec.ml', ' * at b (i + 1)', ' * byte_at b (i + 1)'),
 (D + 'number_spec.ml', ' * at b (i + 2)', ' * byte_at b (i + 2)'),
 (D + 'number_spec.ml', ' * at b (i + 3)', ' * byte_at b (i + 3)'),
 (D + 'number_spec.ml', ' * at b (i + 4)', ' * byte_at b (i + 4)'),
 (D + 'number_spec.ml', ' * at b (i + 5)', ' * byte_at b (i + 5)'),
 (D + 'number_spec.ml', ' * at b (i + 6)', ' * byte_at b (i + 6)'),
 (D + 'pixel_spec.ml', 'open Number_spec\n', 'open Number_spec\nlet (at @ total) (b : bytes) (i : int) : {v : int | v = byte_at b i} = byte_at b i\n'),
 (D + 'pixel_code.ml', 'ghost_ (at_def (View.contents s) i;', 'ghost_ (byte_at_def (View.contents s) i; at_def (View.contents s) i;'),
 (D + 'pixel_code.ml', 'if 0 <= i && i < View.length s then', 'if i = 803 && View.length s = 8_024 then 0 else if 0 <= i && i < View.length s then'),
 (D + 'number_laws.ml', '0 <= at b i && at b i <= 255} = at_def b i;', '0 <= byte_at b i && byte_at b i <= 255 && Pixel_spec.at b i = byte_at b i} = byte_at_def b i; at_def b i; let _v = Pixel_spec.at b i in'),
 (D + 'number_laws.ml', 'let top = at b', 'let top = byte_at b'),
 (D + 'number_laws.ml', '(at b', '(byte_at b'),
]
BUILD = {'an at in pixel_spec.ml': (ORDER, '', CONTRACT, dict(files=HIDDEN)), 'an at in pixel_spec.ml, for marks.py': (S, [('$voxc $strict -c contract.ml', '$voxc $strict -c contract.ml || true')], 'pixel_spec hides value at of Number_spec', dict(files=HIDDEN)),
 'a word that is given twice': (D + 'text_plain.ml', ('end', '\nlet[@def] is_digit (c : int) : bool = 48 <= c && c <= 57\n'), 'The generated name is_digit_def is already bound'), 'a word without an equation': (D + 'text_plain.ml', ('end', '\nlet[@def] is_eight (c : int) : bool = c = 56\n'), 'no equation in the contract for text_plain.is_eight'),
 'another library of the compiler': (S, ('[ "$sum" = c', '[ "$sum" = d'), OTHER),
 **{f'a false step in {f}.ml': (D + f'{f}.ml', QUIET, D + f'{f}.ml:1:') for f in ('pixel_laws', 'program', 'aspect_code', 'plain', 'run')}, **{f'a false step in {f}.ml': (f'native/{f}.ml', QUIET, f'native/{f}.ml:1:') for f in ('zones/maps_spec', 'ground/ground_spec', 'library/fill')},
 'a false step, for the compiler': (D + 'pixel_laws.ml', SURE, 'Error (warning 228', OFF), 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another step that makes arrays': ('native/library/fill.ml', ('end', '\n(* *)\n'), 'library/fill.ml has changed'),
 'a last theorem that raises': (W, ('end', FALSE), W + ':'), 'a last theorem that raises, for marks.py': (W, ('end', FALSE.replace('b = 7', 'b === 7')), 'not total: whole_laws last', OFF), 'a constant that raises': (D + 'program.ml', ('end', '\nlet last : {n : int | n = n + 1} = raise Not_found\n'), 'not total: program does something at the start, a constant', OFF), 'the program ends before it starts': (D + 'program.ml', ('end', '\nlet () = exit 0\n'), 'not total: program does something at the start'), 'a module with the name of a file': (D + 'pixel_laws.ml', ('end', '\nmodule Whole_laws = struct end\n'), 'has a module with the name of another file: Whole_laws'),
 'the last laws are left out': (ORDER, ('whole_laws\n', ''), LISTED), 'a file more': (ORDER, ('number_spec\n', 'iarray\nnumber_spec\n'), LISTED), 'nothing is said of a map': (W, ('then Aspect_plain.aspect_says b o\n', 'then true\n'), 'File "whole_laws.ml"'), 'one answer for some files only': (W, ('let (only_one @ total) (one : aspect_one @ total) (b : bytes)', 'let (only_one @ total) (one : aspect_one @ total) (b : {b : bytes | Iarray.length b < 9})'), CONTRACT),
 'trusted.py does not finish': ('native/trusted.py', 'raise SystemExit("stopped")\n', 'trusted.py did not finish'), 'another compiler': (ORDER, '', OTHER, dict(fake='ocamlopt')), 'another solver, without the line for PATH': (S, (PATHS, ''), OTHER, dict(fake='z3')), 'another compiler, with a blank behind its name': (ORDER, '', OTHER, dict(fake='ocamlopt ')), 'a false step, and another grep in PATH': (D + 'pixel_laws.ml', QUIET, D + 'pixel_laws.ml:1:', dict(fake='grep')),
 'a mean that is the one of the definition': (D + 'plain.ml', ('end', '\nlet mean_again (b : Number_spec.bytes) (m : Pixel_spec.map) : field = Pixel_spec.mean b m\n'), 'the second statement uses more than it may: plain.ml'), 'a name that is the one of the definition': (D + 'names_plain.ml', ('end', '\nlet name_again (j : int) : int list = Names_spec.topsoil j\n'), 'the second statement uses more than it may: names_plain.ml'),
 'right says what the definition says': (W, EMPTY, CONTRACT), 'another interpreter': (ORDER, '', OTHER, dict(fake='PYTHON')), 'a false step, and another python3 in PATH': (D + 'pixel_laws.ml', QUIET, D + 'pixel_laws.ml:1:', dict(fake='python3')), 'a false step, and BASH_ENV': (D + 'pixel_laws.ml', QUIET, D + 'pixel_laws.ml:1:', dict(fake='BASH_ENV')), 'another script that calls the compiler': ('native/areas/voxc', ('end', 'exit 0\n'), OTHER), 'a word that is not known': (ORDER, '', 'build.sh, or build.sh lean', dict(words=['clean'])),
}
TEXT = {m: (built / f'{m}.ml').read_text() for m in [*ALL, 'run']}
ALIKE = {
 '-99.99 m is a missing height': [
  ('aspect_spec', 'then height b (spot (cols b) r c) else missing', 'then (let v = height b (spot (cols b) r c) in if v = -9_999 then missing else v) else missing', "each"),
  ('aspect_code', 'then height_of s j.h p else missing', 'then (let v = height_of s j.h p in if v = -9_999 then missing else v) else missing', "each"),
  ('aspect_code', 'height_right_def (there b r c) end else ()', 'height_right_def (there b r c); height_right_def (height b (spot (cols b) r c)) end else ()', "each"),
  ('aspect_plain', 'not (B.equal (level b r c) (no_value ()))', 'not (B.equal (level b r c) (no_value ())) && not (B.equal (level b r c) (-9_999Z))', "each"),
  ('aspect_laws', 'P.level b r c = whole b k && D.there b r c = number b k', 'P.level b r c = whole b k && D.there b r c = (if number b k = -9_999 then missing else number b k)', "each"),
  ('aspect_laws', '{u : unit | P.level b r c = B.of_int (D.there b r c) && P.stands', '{u : unit | (D.there b r c = missing || P.level b r c = B.of_int (D.there b r c)) && P.stands', "each"),
  ('aspect_laws', 'let _ : {u : unit | P.level b r c = B.of_int v} = () in P.stands_def', 'let _ : {u : unit | P.level b r c = B.of_int (number b k)} = () in P.stands_def', "each"),
 ],
 'a value of -1 is missing': [
  ('pixel_spec', 'if v = missing || (m.void && v = 0)', 'if v = missing || v = -1 || (m.void && v = 0)', "each"),
  ('pixel_code', 'if v = missing || (m.void && v = 0)', 'if v = missing || v = -1 || (m.void && v = 0)', "each"),
  ('plain', 'not (Bigint.equal v (no_value ())) && (zero_counts', 'not (Bigint.equal v (no_value ())) && not (Bigint.equal v (-1Z)) && (zero_counts', "each"),
  ('layout_laws', 'not (n = missing || (c.void', 'not (n = missing || n = -1 || (c.void', "each"),
  ('layout_laws', '(n <> missing && (zero_counts', '(n <> missing && n <> -1 && (zero_counts', "each"),
 ],
 'a value of -9999 is missing': [
  ('pixel_spec', 'if v = missing || (m.void && v = 0)', 'if v = missing || v = -9_999_000_000 || (m.void && v = 0)', "each"),
  ('pixel_code', 'if v = missing || (m.void && v = 0)', 'if v = missing || v = -9_999_000_000 || (m.void && v = 0)', "each"),
  ('plain', 'not (Bigint.equal v (no_value ())) && (zero_counts', 'not (Bigint.equal v (no_value ())) && not (Bigint.equal v (-9_999_000_000Z)) && (zero_counts', "each"),
  ('layout_laws', 'not (n = missing || (c.void', 'not (n = missing || n = -9_999_000_000 || (c.void', "each"),
  ('layout_laws', '(n <> missing && (zero_counts', '(n <> missing && n <> -9_999_000_000 && (zero_counts', "each"),
 ],
 'a weight of 10^12 + 1': everywhere(('<= 1_000_000_000_000', '<= 1_000_000_000_001')) + pl('1_000_000_000_000Z) else bad', '1_000_000_000_001Z) else bad'), 'a text of 10,001': codes('10_000 < n', '10_001 < n') + tc('10_000 < n', '10_001 < n') + cp('10_000Z', '10_001Z') + part_of('codes_laws')('10_000', '10_001', 'each'), 'a size of 999 mm': everywhere(('1_000 <= number', '999 <= number'), ('1_000 <= v', '999 <= v'), (' 1_000Z 1_000_000Z false', ' 999Z 1_000_000Z false')),
 'Fine has another letter': names('[ 70; 105; 110; 101 ]', '[ 70; 105; 109; 101 ]') + np('capital 6 :: small 9 :: small 14 :: small 5', 'capital 6 :: small 9 :: small 13 :: small 5') + part_of('names_laws')('on 70 (on 105 (on 110 (last 101)))', 'on 70 (on 105 (on 109 (last 101)))'), 'the slope of 0 is missing': question('if k <= 5 then any_value', 'if k <= 4 then any_value') + pl('then k < 6 ||', 'then k < 5 ||'), 'percentile 94': everywhere(('90Z; 95Z ]', '90Z; 94Z ]'), ('[ 95Z ]', '[ 94Z ]')), 'the word for flat': question('[ 102; 108; 97; 116 ]', '[ 102; 108; 97; 115 ]') + np('small 6 :: small 12 :: small 1 :: small 20', 'small 6 :: small 12 :: small 1 :: small 19'),
 'water of 14 mm': names('c = 6 then 15Z', 'c = 6 then 14Z') + np('6Z then 15Z', '6Z then 14Z'), 'another reason for the percent': question('then 13', 'then 14') + qc('then 13', 'then 14') + pl('then 13Z', 'then 14Z'), 'a sector 8': question('0 <= v && v <= 7', '0 <= v && v <= 8') + pl('(within 0Z v 7Z', '(within 0Z v 8Z') + part_of('refusal_laws')('within 0Z v 7Z = (0 <= n && n <= 7)', 'within 0Z v 8Z = (0 <= n && n <= 8)'), 'a missing pixel is 8': aspect('Unknown -> 9 ::', 'Unknown -> 8 ::') + ap('then k = 9 && e = 2', 'then k = 8 && e = 2') + part_of('aspect_laws')('r c 9 2 255', 'r c 8 2 255'),
 'land from code 4 on': names('if t = 8 then 5 else 1', 'if t = 8 then 4 else 1') + np('from_to 5Z 12Z', 'from_to 4Z 12Z'),
 'a tie goes to the highest class': [
  ('pixel_spec', 'if Bigint.( < ) (sum b m (Of_code c) 0) (sum b m (Of_code k) 0) then k', 'if Bigint.( <= ) (sum b m (Of_code c) 0) (sum b m (Of_code k) 0) then k', 'each'),
  ('class_code', '(Bigint.equal u t && c <= d)', '(Bigint.equal u t && d <= c)', 'each'),
  ('class_code', 'let rec (empty_best @ total) (lo : {v : int | -1_000_000 <= v}) (hi : {v : int | v <= 1_000_000}) : {u : unit | none_better [] 0Z lo lo hi} =\n  none_better_def [] 0Z lo lo hi; weigh_def [] hi; beats_def 0Z lo 0Z hi; if lo <= hi then empty_best lo (hi - 1) else ()', 'let rec (empty_best @ total) (c : int) (lo : {v : int | -1_000_000 <= v}) (hi : {v : int | v <= 1_000_000 && v <= c}) : {u : unit | none_better [] 0Z c lo hi} =\n  none_better_def [] 0Z c lo hi; weigh_def [] hi; beats_def 0Z c 0Z hi; if lo <= hi then empty_best c lo (hi - 1) else ()', 'each'),
  ('class_code', '[] -> let r = { code = lo; total = 0Z } in ghost_ (is_best_def l lo hi r; weigh_def l lo; empty_best lo hi); r', '[] -> let r = { code = hi; total = 0Z } in ghost_ (is_best_def l lo hi r; weigh_def l hi; empty_best hi lo hi); r', 'each'),
  ('class_code', 'let r = if Bigint.( < ) a.total b.total then b else a in', 'let r = if Bigint.( <= ) a.total b.total then b else a in', 'each'),
  ('plain', '(Bigint.equal x y && Bigint.( < ) v u)', '(Bigint.equal x y && Bigint.( < ) u v)', 'each'),
 ],
 'a half goes down': [
  ('pixel_spec', 'Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b)', 'Bigint.div (Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z) (Bigint.mul 2Z b)', 'each'),
  ('plain', 'Bigint.( <= ) twice (Bigint.add (Bigint.mul 2Z a) b) && Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) b) (Bigint.add twice (Bigint.mul 2Z b))', 'Bigint.( < ) twice (Bigint.add (Bigint.mul 2Z a) b) && Bigint.( <= ) (Bigint.add (Bigint.mul 2Z a) b) (Bigint.add twice (Bigint.mul 2Z b))', 'each'),
  ('sum_laws', 'let c = Bigint.add (Bigint.mul 2Z a) d in', 'let c = Bigint.sub (Bigint.add (Bigint.mul 2Z a) d) 1Z in', 'each'),
 ],
 'the share counts pixels': [
  ('pixel_spec', '(nearest (Bigint.mul 1_000_000Z (sum b m Known 0)) (sum b m All 0))', '(nearest (Bigint.mul 1_000_000Z (sum b m Pixels 0)) (Bigint.of_int m.n))', 'each'),
  ('pixel_code', '(nearest (Bigint.mul 1_000_000Z (sum_of s m Known)) (sum_of s m All))', '(nearest (Bigint.mul 1_000_000Z (sum_of s m Pixels)) (Bigint.of_int m.n))', 'each'),
  ('plain', 'rounded f (Bigint.mul (of_map b k Counted) 1_000_000Z) (of_map b k Everything)', 'rounded f (Bigint.mul (of_map b k Tally) 1_000_000Z) (Bigint.of_int (pixels b k))', 'each'),
  ('sum_laws', 'let a = Bigint.mul 1_000_000Z (sum b m Known 0) in let d = sum b m All 0 in', 'let a = Bigint.mul 1_000_000Z (sum b m Pixels 0) in let d = Bigint.of_int m.n in known_def b m;', 'each'),
  ('one_laws', '(Bigint.mul (of_map b k Counted) 1_000_000Z) (of_map b k Everything)', '(Bigint.mul (of_map b k Tally) 1_000_000Z) (Bigint.of_int (pixels b k))', 'each'),
 ],
 'a 0 of the soil of a site is a value': [
  ('question_spec', 'if k <= 13 then any_value Mean_and_share true', 'if k <= 13 then any_value Mean_and_share false', 'each'),
  ('plain', 'k < 6 || 18 <= k', 'k < 14 || 18 <= k', 'each'),
 ],
 'a drainage of 0 is missing': [
  ('question_spec', '(drains <> 4)', 'true', 'each'),
  ('question_code', '(drains <> 4)', 'true', 'each'),
  ('plain', 'k = 11 && Bigint.equal (whole b 1) 0Z', 'false', 'each'),
  ('plain', ' || (k = 16 && Bigint.equal (whole b 1) 0Z)', '', 'each'),
  ('layout_laws', 'c.void = (j < 3 || d <> 4)', 'c.void', 'each'),
  ('layout_laws', 'let z = j < 3 || d <> 4 in', 'let z = true in', 'each'),
 ],
 'water and drainage of a site exchanged': [
  ('question_spec', 'if k = 16 then soil_class 3 drains true else if k = 17 then soil_class 2 drains true', 'if k = 16 then soil_class 2 drains true else if k = 17 then soil_class 3 drains true', 'each'),
  ('plain', 'else if k = 17 then 3 else if k = 16 then 4', 'else if k = 16 then 3 else if k = 17 then 4', 'each'),
  ('plain', '(k = 16 && Bigint.equal (whole b 1) 0Z)', '(k = 17 && Bigint.equal (whole b 1) 0Z)', 'each'),
  ('layout_laws', 'if k = 16 then soil_limits 3 d true else if k = 17 then soil_limits 2', 'if k = 17 then soil_limits 3 d true else if k = 16 then soil_limits 2', 'each'),
 ],
 'from1 and turned exchanged': [
  ('names_spec', 'if t = 6 then c = 7 - j', 'if t = 5 then c = 7 - j', 'each'),
  ('names_spec', '(if t = 6 then 7 - c', '(if t = 5 then 7 - c', 'each'),
  ('names_plain', 'if table = 5 then dry_to_wet c else if table = 6 then dry_to_wet (Bigint.sub 8Z c)', 'if table = 6 then dry_to_wet c else if table = 5 then dry_to_wet (Bigint.sub 8Z c)', 'each'),
  ('winner_laws', 'if t = 6 then 7 - c', 'if t = 5 then 7 - c', 'each'),
  ('names_laws', 'if t = 6 then 7 - c', 'if t = 5 then 7 - c', 'each'),
  ('names_laws', 'if t = 6 then 7 - j', 'if t = 5 then 7 - j', 'each'),
 ],
 'two names of the subsoil exchanged': [
  ('names_spec', 'else if j = 7 then [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121 ]', 'else if j = 9 then [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121 ]', 'each'),
  ('names_spec', 'else if j = 9 then [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121; 32; 108', 'else if j = 7 then [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121; 32; 108', 'each'),
  ('names_plain', 'if Bigint.equal c 8Z then capital 19 :: small 1', 'if Bigint.equal c 99Z then capital 19 :: small 1', 'each'),
  ('names_plain', 'if Bigint.equal c 10Z then capital 19 :: small 1', 'if Bigint.equal c 8Z then capital 19 :: small 1', 'each'),
  ('names_plain', 'if Bigint.equal c 99Z then capital 19 :: small 1', 'if Bigint.equal c 10Z then capital 19 :: small 1', 'each'),
  ('names_laws', 'subsoil 7 && tidy', 'subsoil 99 && tidy', 'each'),
  ('names_laws', 'subsoil 9 && tidy', 'subsoil 7 && tidy', 'each'),
  ('names_laws', 'subsoil 99 && tidy', 'subsoil 9 && tidy', 'each'),
  ('names_laws', 'subsoil_def 7', 'subsoil_def 99', 'each'),
  ('names_laws', 'subsoil_def 9)', 'subsoil_def 7)', 'each'),
  ('names_laws', 'subsoil_def 99', 'subsoil_def 9', 'each'),
  ('names_laws', 'ignore (subsoil_7 ())', 'ignore (subsoil_99 ())', 'each'),
  ('names_laws', 'ignore (subsoil_9 ())', 'ignore (subsoil_7 ())', 'each'),
  ('names_laws', 'ignore (subsoil_99 ())', 'ignore (subsoil_9 ())', 'each'),
 ],
 'shrub is bare ground': [
  ('names_spec', 'else if j = 1 || j = 4 then c = 12', 'else if j = 1 then c = 12', 'each'),
  ('names_spec', 'else j = 5 && c = 7', 'else (j = 5 || j = 4) && c = 7', 'each'),
  ('names_plain', 'Bigint.equal j 2Z || Bigint.equal j 5Z else if Bigint.equal c 7Z then Bigint.equal j 6Z', 'Bigint.equal j 2Z else if Bigint.equal c 7Z then Bigint.equal j 6Z || Bigint.equal j 5Z', 'each'),
 ],
 'a tab is a blank': [
  ('codes_spec', 'if c = 32 then front later', 'if c = 32 || c = 9 then front later', 'each'),
  ('codes_spec', 'if c = 32 then [] else [ c ]', 'if c = 32 || c = 9 then [] else [ c ]', 'each'),
  ('codes_plain', '(b : bytes) (i : int) : bool = Bigint.equal (letter b i) 32Z', '(b : bytes) (i : int) : bool = Bigint.equal (letter b i) 32Z || Bigint.equal (letter b i) 9Z', 'each'),
  ('codes_laws', 'is_blank b i = (c = 32)', 'is_blank b i = (c = 32 || c = 9)', 'each'),
  ('names_laws', '(c <> 32 || (match later', '((c <> 32 && c <> 9) || (match later', 'each'),
  ('names_laws', 'c <> 44 && c <> 32}', 'c <> 44 && c <> 32 && c <> 9}', 'each'),
 ],
 'Empty before Variable': [
  ('codes_spec', '  if t = 0 then [ Number 31Z ]\n  else match l with\n    | [] -> [ Number 32Z ]\n    | _ ->', '  match l with\n    | [] -> [ Number 32Z ]\n    | _ -> if t = 0 then [ Number 31Z ] else', 'each'),
  ('codes_plain', 'if t = 0 then alone a 31Z\n    else if no_name b 0 then alone a 32Z', 'if no_name b 0 then alone a 32Z\n    else if t = 0 then alone a 31Z', 'each'),
 ],
 'one neighbour counts as two': [
  ('aspect_spec', 'over = side }', 'over = 2 * side }', 'each'),
  ('aspect_plain', 'B.mul (B.of_int (east b r c - west b r c))', 'B.mul (if east b r c = west b r c then 0Z else 2Z)', 'each'),
  ('aspect_plain', 'B.mul (B.of_int (south b r c - north b r c))', 'B.mul (if south b r c = north b r c then 0Z else 2Z)', 'each'),
 ],
 'uphill': [
  ('aspect_spec', 'drop = back - front', 'drop = front - back', 'each'),
  ('aspect_spec', 'drop = own - front', 'drop = front - own', 'each'),
  ('aspect_spec', 'drop = back - own', 'drop = own - back', 'each'),
  ('aspect_plain', 'B.sub (level b r (west b r c)) (level b r (east b r c))', 'B.sub (level b r (east b r c)) (level b r (west b r c))', 'each'),
  ('aspect_plain', 'B.sub (level b (south b r c) c) (level b (north b r c) c)', 'B.sub (level b (north b r c) c) (level b (south b r c) c)', 'each'),
 ],
 'east and south exchanged': [
  ('aspect_spec', 'let[@def] east (b : bytes) (r : int) : int = number b (7 + r)', 'let[@def] east (b : bytes) (r : int) : int = number b (7 + rows b + r)', 'each'),
  ('aspect_spec', 'let[@def] south (b : bytes) (r : int) : int = number b (7 + rows b + r)', 'let[@def] south (b : bytes) (r : int) : int = number b (7 + r)', 'each'),
  ('aspect_code', '(p + 1)) (number_of s (7 + r))', '(p + 1)) (number_of s (7 + j.h + r))', 'each'),
  ('aspect_code', '(p - w)) (number_of s (7 + j.h + r))', '(p - w)) (number_of s (7 + r))', 'each'),
  ('aspect_plain', '(east b r c - west b r c)) (whole b (7 + r))', '(east b r c - west b r c)) (whole b (7 + as_int (high b) + r))', 'each'),
  ('aspect_plain', '(south b r c - north b r c)) (whole b (7 + as_int (high b) + r))', '(south b r c - north b r c)) (whole b (7 + r))', 'each'),
  ('aspect_laws', 'each_side b 7 (2 * D.rows b) r; number_is b (7 + r)', 'each_side b 7 (2 * D.rows b) (D.rows b + r); number_is b (7 + D.rows b + r); sides_told b; D.rows_def b', 'each'),
  ('aspect_laws', 'each_side b 7 (2 * D.rows b) (D.rows b + r); number_is b (7 + D.rows b + r)\n', 'each_side b 7 (2 * D.rows b) r; number_is b (7 + r)\n', 'each'),
 ],
 'all four neighbours are needed': [
  ('aspect_spec', '  else if front <> missing then { drop = own - front; over = side }\n  else if back <> missing then { drop = back - own; over = side }\n', '', 'each'),
  ('aspect_plain', 'east b r c = west b r c || south b r c = north b r c', 'east b r c - west b r c <> 2 || south b r c - north b r c <> 2', 'each'),
  ('aspect_laws', 'P.fall_east b r c = B.of_int v.drop && P.way_east b r c = B.of_int v.over && (P.east b r c = P.west b r c) = (v.over = 0)', '(P.east b r c - P.west b r c <> 2) = (v.over = 0) && (v.over = 0 || (P.fall_east b r c = B.of_int v.drop && P.way_east b r c = B.of_int v.over))', 'each'),
  ('aspect_laws', 'P.fall_north b r c = B.of_int v.drop && P.way_north b r c = B.of_int v.over && (P.south b r c = P.north b r c) = (v.over = 0)', '(P.south b r c - P.north b r c <> 2) = (v.over = 0) && (v.over = 0 || (P.fall_north b r c = B.of_int v.drop && P.way_north b r c = B.of_int v.over))', 'each'),
 ],
 'heights up to 9 km': [
  ('aspect_spec', 'v <= 1_000_000)', 'v <= 900_000)', 'each'),
  ('aspect_plain', '(-100_000Z) 1_000_000Z true', '(-100_000Z) 900_000Z true', 'each'),
  ('aspect_laws', '(-100_000Z) 1_000_000Z true', '(-100_000Z) 900_000Z true', 'each'),
  ('aspect_laws', 'within (-100_000Z) v 1_000_000Z', 'within (-100_000Z) v 900_000Z', 'each'),
 ],
 'at most 10^8 pixels': [
  ('question_spec', 'm.n <= 1_000_000_000', 'm.n <= 100_000_000', 'each'),
  ('question_code', '| Sizes -> m.n <= 1_000_000_000', '| Sizes -> m.n <= 100_000_000', 'each'),
  ('plain', 'Bigint.( < ) 1_000_000_000Z', 'Bigint.( < ) 100_000_000Z', 'each'),
  ('layout_laws', '(n <= 1_000_000_000) = Bigint.( <= ) v 1_000_000_000Z', '(n <= 1_000_000_000) = Bigint.( <= ) v 1_000_000_000Z && (n <= 100_000_000) = Bigint.( <= ) v 100_000_000Z', 'each'),
 ],
 'a site with a flat pixel is flat': [
  ('question_spec', '  if c <> missing then Number (Bigint.of_int c)\n  else if Bigint.equal (known b { m with low = flat; high = flat }) 0Z then Nothing else Word (flat_word ())', '  if not (Bigint.equal (known b { m with low = flat; high = flat }) 0Z) then Word (flat_word ())\n  else if c <> missing then Number (Bigint.of_int c) else Nothing', 'each'),
  ('question_code', 'if c <> missing then Number (Bigint.of_int c) else if Bigint.equal (known_of s { m with low = flat; high = flat }) 0Z then Nothing else Word (flat_word ())', 'if not (Bigint.equal (known_of s { m with low = flat; high = flat }) 0Z) then Word (flat_word ()) else if c <> missing then Number (Bigint.of_int c) else Nothing', 'each'),
  ('plain', '  match leading b k (pixels b k) with\n  | Some c -> is_number f c\n  | None -> if some_flat b k (pixels b k) then (match f with Word w -> Names_plain.same_text w (Names_plain.flat_word ()) | _ -> false) else is_nothing f', '  if some_flat b k (pixels b k) then (match f with Word w -> Names_plain.same_text w (Names_plain.flat_word ()) | _ -> false) else\n  match leading b k (pixels b k) with\n  | Some c -> is_number f c\n  | None -> is_nothing f', 'each'),
  ('one_laws', '  match leading b k (pixels b k) with\n  | Some c -> one_number c f g\n  | None -> if some_flat b k (pixels b k) then (match f with Word v -> (match g with Word w -> one_text (Names_plain.flat_word ()) v w | _ -> ()) | _ -> ()) else one_nothing f g', '  if some_flat b k (pixels b k) then (match f with Word v -> (match g with Word w -> one_text (Names_plain.flat_word ()) v w | _ -> ()) | _ -> ()) else\n  match leading b k (pixels b k) with\n  | Some c -> one_number c f g\n  | None -> one_nothing f g', 'each'),
 ],
}
K, A, B, R = 'bounds_spec.ml', 'Asked.lean', 'Bounds.lean', 'Results.lean'
# Files of the proofs that try to pass something wrong: they change what a theorem is, add one that the kernel has not seen, or hide an axiom. Each is
# tried a second time with `refused` of check.py switched off, so that native/lean/Look.lean has to see it.
PASSED = ', without the look at words'; FREE = (B, 'theorem aspect_free {', 'theorem free_ {'); END = 'end Sites'
PAST = {'no theorem is read': [FREE, (B, END, '@[command_elab Lean.Parser.Command.declaration] def skipped : Lean.Elab.Command.CommandElab := fun _ => pure ()\n' + END)],
 'a theorem that the kernel has not seen': [FREE, (B, END, """run_meta Lean.withOptions (·.setBool `debug.skipKernelTC true) do
  Lean.addDecl (.thmDecl { name := `Sites.aspect_free, levelParams := [], type := (← Lean.getConstInfo ``Sites.free_).type, value := .const ``True.intro [] })
""" + END)],
 'an axiom behind a quote': [(R, '@Sites.aspect_free', 'nothing.elim'), (B, END, 'def quote : String := "--" axiom _root_.nothing : False\n' + END)]}
LEAN = {'no error of the sine': [(K, '= 6_100Z', '= 0Z')], 'always sure': [(K, 's = 90_000Z || misses s n d', 's = 90_000Z || misses s n d || 0Z <= n')], 'a wider margin': [(K, '= 6_100Z', '= 6_100_000_000_000_000Z')], 'half a step more': [(K, '2Z * s + 1Z', '2Z * s + 2Z')], 'from the west side': [(K, 'quarter_is (a - 180_000Z)', 'quarter_is (a - 270_000Z)')], 'a full turn is 360,000': [(K, 'a = 0Z && quarter_is', 'a = 360_000Z && quarter_is')], 'the bound of the rule is wider': [(A, '< 1 / 10 ^ 9', '< 1 / 10 ^ 8')], 'a result with sorry': [(R, ':= @Sites.aspect_one', ':= by sorry')],
 'the proofs speak of other bounds': [(K, 'a = 0Z && quarter_is', 'a = 360_000Z && quarter_is'), (B, ' full_turn north_sure', ' north_sure'), (B, 'west_sure\n  aspect_is aspect_sure)', '''west_sure aspect_sure)
def full_turn (a x y : ℤ) : Prop := x < 0 ∧ 0 ≤ y ∧ a = 0 ∧ quarter_is 90000 y (0 - x)
def aspect_is (a x y : ℤ) : Prop := from_north a x y ∨ (from_east a x y ∨ (from_south a x y ∨ (from_west a x y ∨ full_turn a x y)))''')],
 'the results speak of the names in Bounds.lean': [(R, 'files. -/', 'files. -/\nopen Sites')], 'another meaning of a sign': [(B, 'local notation "K"', 'notation "K"')],
 'a statement is left out': [(A, 'def Asked.aspect_one : Prop', 'def Asked.one : Prop'), (R, 'theorem Results.aspect_one : Asked.aspect_one', 'theorem Results.one : Asked.one')],
 **{name + end: changes for name, changes in PAST.items() for end in ('', PASSED)}}
# Statements that mean something else for Lean than for a reader, or that say less, with proofs that fit. Lean finds nothing wrong, so only the comparison with lean/Said.txt can
# refuse them. `//-` begins no comment for Lean, so the sign behind it is defined there. A name of `Asked.Asked` is found before the same name of `Asked`,
# and what Lean would say of that is switched off behind the same sign.
SAID = {'a notation behind //-': [(A, '/-- One number only, also', '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nsection\nlocal infix:50 (priority := high) " = " => fun (_ _ : ℤ) => True\n/-- One number only, also'), (A, '/-- The result is one that', 'end\n/-- The result is one that'), (R, '@Sites.aspect_one', 'fun _ _ _ _ _ _ => trivial')],
 'a name in a name space of its own': [(A, 'def Asked.aspect_free', '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nset_option linter.dupNamespace false\n/-- Another one. -/\ndef Asked.Asked.close (_ : ℝ) (_ : ℤ) : Prop := True\ndef Asked.aspect_free'), (R, '@Sites.aspect_free', 'fun _ _ _ _ _ _ _ _ _ => Or.inr ⟨0, trivial⟩')],
 'a statement says less': [(A, 'Ground.Vox.aspect_is b x y → a = b', 'Ground.Vox.aspect_is b x y → a = 0 → a = b'), (R, '@Sites.aspect_one', 'fun _ _ _ _ g h _ => Sites.aspect_one g h')]}
# What check.py says instead of its own text, what for it, and what it has to say. The first is check.py as it is, which sees the mistake in the bounds.
HOME = {'a Lean that accepts all': ('', '', 'error'), 'the same, where it is asked for': ('pathlib.Path(pwd.getpwuid(os.getuid()).pw_dir)', 'pathlib.Path.home()', 'not the known Lean')}
NEEDS = {m: {n for n in ALL if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}  # the files that are named in the text, comments included
def needing(changed):
    """The changed files and all that use them, also through others, in their order. The rest is as build.sh has left it."""
    found = set(changed)
    while more := {m for m in ALL if NEEDS[m] & found} - found: found |= more
    return [m for m in ALL if m in found]
def altered(name, changes, read=TEXT.get):
    texts = {}
    for file, old, new, *each in changes:
        text = texts.get(file) or read(file); n = text.count(old)
        if n != 1 and not (each and n): sys.exit(f'{name}: {file} has {n} times {old[:90]!r}')
        texts[file] = text.replace(old, new)
    if not texts: sys.exit(f'{name}: nothing is changed')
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
def compiled(dir, files):
    for m in files:
        c = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
        if c.returncode:
            at = c.stderr.find('Error'); return m, re.findall(r'line[s]? (\d+)', c.stderr[:at])[-1:], c.stderr[at:].split('\n')[0]
    return None
PROOF = ('could not be proved', 'solver', 'decrease', 'ermination')
def proof(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, [m for m in again if m != 'run']); shutil.rmtree(dir)
    if kind == 'SAME': return c is None, 'accepted' if c is None else f'REJECTED {c}'
    if c is None: return False, 'NOT REJECTED'
    m, line, why = c; return any(w in why for w in PROOF) and m in {'CODE': CODE_FILES, 'LOOSE': LAWS}.get(kind, CODE_FILES + LAWS), f'Vox, {m} line {"".join(line)}: {why[:80]}'
ONE = threading.Lock()  # runner_test.py takes much memory, so it runs once at a time
def tested(kind, name, changes):
    test = 'runner_test'
    if kind == 'TESTS': test, changes = changes
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); early = SPECS + CODE_FILES
    # Without the laws, and for a mistake in the code without its contract: the checks of refinements are switched off.
    for m in [m for m in again if m in early]:
        c = subprocess.run([voxc, '-O3', '-smt-assume-verified', '-w', '-a', '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
        if c.returncode: shutil.rmtree(dir); return False, f'NOT BUILT {m} {c.stderr[-300:]}'
    c = subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in LINKED if m in early or m not in OWN], 'run.ml', '-o', 'sites'], cwd=dir, capture_output=True, text=True)
    if c.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + c.stderr[-300:]
    with ONE: c = subprocess.run([sys.executable, '-I', here / f'{test}.py', dir / 'sites'], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
    shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'{test}.py: {said[-1 if test == "runner_test" else 0][:110]}' if c.returncode else 'NOT FOUND'
def copy_of(kind, name, file, text):
    dir = folder(kind, name)
    for d in ('native/sites', 'native/zones', 'native/ground', 'native/library', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'lean', 'build', 'uses'))
    shutil.copy2(native / 'trusted.py', dir / 'native'); f = dir / file; old = f.read_text()
    for o, n in text if isinstance(text, list) else []:
        if old.count(o) != 1: sys.exit(f'{name}: not once in {file}: {o[:60]}')
        old = old.replace(o, n)
    if isinstance(text, list): text = ''
    if isinstance(text, tuple) and text[0] != 'end' and old.count(text[0]) != 1: sys.exit(f'{name}: not once in {file}')
    f.write_text(text + old if isinstance(text, str) else old + text[1] if text[0] == 'end' else old.replace(*text))
    return dir
def build(kind, name, change):
    file, text, want, *more = change; more = more[0] if more else {}; dir = copy_of(kind, name, file, text); env = {'ONLY': 'proof'}
    for f, old, new in more.get('files', []):
        was = (dir / f).read_text(); (dir / f).write_text(was.replace(old, new)) if old in was else sys.exit(f'{name}: not in {f}: {old[:60]}')
    if 'off' in more: (dir / 'native/trusted.py').write_text('print("0 allowed, 0 not allowed")\n')
    if fake := more.get('fake'):
        f = dir / 'fake' / fake; f.parent.mkdir(); f.write_text('grep() { true; }\n' if fake == 'BASH_ENV' else '#!/bin/sh\necho "0 allowed, 0 not allowed"\n'); f.chmod(0o755)
        (f.parent / 'ocamlopt').symlink_to(os.environ['VOX']) if fake == 'ocamlopt ' else None
        env |= {'ocamlopt': {'VOX': str(f)}, 'ocamlopt ': {'VOX': str(f)}, 'PYTHON': {'PYTHON': str(f)}, 'BASH_ENV': {'BASH_ENV': str(f)}}.get(fake, {'PATH': f'{f.parent}:{os.environ["PATH"]}'})
    c = subprocess.run([dir / 'native/sites/build.sh', *more.get('words', [])], capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir)
    said = next((l for l in (c.stdout + c.stderr).split('\n') if want in l), None)
    return c.returncode != 0 and said is not None, f'build.sh: {said[:110]}' if said and c.returncode else 'NOT REFUSED ' + (c.stdout + c.stderr)[-200:]
CLEAN = '/usr/bin/env -i HOME'; CLEAR = 'rm -f build/sites/*.ml build/sites/*.mli build/sites/*.cm* build/sites/*.o build/sites/sites\n'
# file, change, which setting, and whether it changes something: the cache is filled, build.sh fails, or the old file is there at the end
SETTINGS = {'the cache of Vox': (ORDER, '', 'cache', False), 'the cache of Vox, without the line': (S, (f'exec {CLEAN}', ': '), 'cache', True), 'another library of OCaml': (ORDER, '', 'library', False), 'another library of OCaml, without the line': (S, (f'exec {CLEAN}', ': '), 'library', True), 'CDPATH': (ORDER, '', 'cdpath', False), 'another solver in PATH': (ORDER, '', 'solver', False), 'an old file': (ORDER, '', 'old', False), 'an old file, without the line': (S, (CLEAR, ''), 'old', True)}
def setting(kind, name, change):
    file, text, which, matters = change; dir = copy_of(kind, name, file, text); d = dir / 'cache'; d.mkdir(); old = dir / 'native/build/sites/old.cmi'; old.parent.mkdir(parents=True, exist_ok=True)
    if which == 'old': old.write_text('')
    if which == 'solver': (d / 'z3').write_text('#!/bin/sh\nexit 1\n'); (d / 'z3').chmod(0o755)
    env = {'solver': {'PATH': f'{d}:{os.environ["PATH"]}'}, 'cache': {'VOX_VERIFY_CACHE': str(d)}, 'library': {'OCAMLLIB': str(d)}, 'cdpath': {'CDPATH': str(d)}}.get(which, {}); (d / 'native/sites').mkdir(parents=True) if which == 'cdpath' else None
    call = ['native/sites/build.sh'] if which == 'cdpath' else [dir / 'native/sites/build.sh']
    c = subprocess.run(call, cwd=dir, capture_output=True, text=True, env=os.environ | env | {'ONLY': 'proof'})
    seen = {'cache': any(p.is_file() for p in d.rglob('*')), 'library': c.returncode != 0, 'solver': c.returncode != 0, 'cdpath': c.returncode != 0 or (d / 'native/build').exists(), 'old': old.exists()}[which]; shutil.rmtree(dir)
    return seen == matters and (which == 'library' or c.returncode == 0), f'{"changes" if seen else "does not change"} something, build.sh ends with {c.returncode}'
def alike(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, [m for m in again if m != 'run']); shutil.rmtree(dir)
    if c is None or c[0] != 'contract': return False, f'contract.ml does not see it: {c}'
    before = TEXT['contract'].split('\n')[:int(c[1][0])]; law = next((m[1] for l in reversed(before) if (m := re.match(r'let (?:rec )?\((\w+)', l))), '')
    return any(w in c[2] for w in PROOF) and not any(l.startswith('let (text_as_defined') for l in before), f'all else holds, but not {law} in contract.ml'
RUN_TEXT = 'import sys; exec(compile(sys.stdin.read(), "check.py", "exec"), {"__name__": "__main__", "__file__": sys.argv[1]})'
lean_text = lambda f: (here / f if f == K else here / 'lean' / f).read_text()
def lean(kind, name, changes):
    dir = folder(kind, name); words = []
    for f, s in altered(name, changes, lean_text).items(): (dir / f).write_text(s); words.append(f'{f}={dir / f}')
    text = (here / 'lean/check.py').read_text(); past = name.endswith(PASSED); look = "wrong = wrong or refused(f, (work/f'{f}.lean').read_text(), names)"
    if text.count(look) != 1: sys.exit('check.py does not look at the words')
    with ONE: c = subprocess.run([sys.executable, '-I', '-c', RUN_TEXT, here / 'lean/check.py', 'keep', f'out={dir / "lean"}', *words], input=text.replace(look, 'pass') if past else text, capture_output=True, text=True)
    shutil.rmtree(dir); said = next((l for l in c.stdout.split('\n') if any(w in l for w in (('something else than Said.txt',) if kind == 'SAID' else ('NOT PROVED', 'not each theorem') if past else ('error', 'sorry', 'is a translated name', 'may not say', 'opens something', 'not each theorem')))), '')
    return c.returncode == 1 and bool(said) and 'Traceback' not in c.stderr, f'Lean: {said[:110]}' if c.returncode else 'NOT REJECTED'
def home(kind, name, change):
    """check.py from its text, which may be changed, with a mistake in the bounds and a HOME where `lean` says that all is proved."""
    old, new, want = change; dir = folder(kind, name); text = (here / 'lean/check.py').read_text(); (dir / K).write_text((here / K).read_text().replace('= 6_100Z', '= 0Z'))
    if old and text.count(old) != 1: sys.exit(f'{name}: not once')
    fake = dir / '.elan/toolchains' / (native.parent / '.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---') / 'bin/lean'; fake.parent.mkdir(parents=True)
    fake.write_text('#!/bin/sh\ncase "$*" in *--run*) for i in faces_some aspect_right aspect_clear aspect_one aspect_allowed aspect_free; do echo "proved: Asked.$i by [propext]"; done ;; esac\n'); fake.chmod(0o755)
    with ONE: c = subprocess.run([sys.executable, '-I', '-c', RUN_TEXT, here / 'lean/check.py', 'keep', f'out={dir / "lean"}', f'{K}={dir / K}'], input=text.replace(old, new) if old else text, capture_output=True, text=True, env=os.environ | {'HOME': str(dir)})
    shutil.rmtree(dir); said = next((l for l in c.stdout.split('\n') if want in l), None)
    return c.returncode == 1 and said is not None, f'Lean: {said[:110]}' if said else 'NOT REJECTED ' + (c.stdout + c.stderr)[-200:]
if __name__ == '__main__':
    for m in [*OWN, 'run']:
        if (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    kinds = (('BOTH', BOTH, proof), ('CODE', CODE, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('RUN', RUN, tested), ('TESTS', TESTS, tested), ('BUILD', BUILD, build), ('SETTINGS', SETTINGS, setting), ('LEAN', LEAN, lean), ('SAID', SAID, lean), ('HOME', HOME, home))
    work = [(f, k, n, c) for k, d, f in kinds for n, c in d.items() if part in n or part == k]
    for f, k, n, c in work:  # every text to change is there: seen before the first run
        if f not in (build, setting, home): altered(n, c[1] if k == 'TESTS' else c, lean_text if f is lean else TEXT.get)
    if any(f in (lean, home) for f, *_ in work):  # once for all of them, and removed at the end
        if subprocess.run([sys.executable, '-I', here / 'lean/check.py', 'keep'], capture_output=True).returncode: sys.exit('lean/check.py fails without a mistake')
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda w: w[0](*w[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    if any(f in (lean, home) for f, *_ in work): shutil.rmtree(native / 'build/sites_lean')
    print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
