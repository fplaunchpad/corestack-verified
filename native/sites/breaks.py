"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, and in the code where that says it again. A proof behind the definition has to fail, not a type.
CODE: in the code alone. A proof has to fail there.
LOOSE: in the second statement, which then says less or something else. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition, the code and the second statement alike, so that every proof holds. examples.py has to find it.
SAME: another way to write the same. Everything has to pass.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
TESTS: in the definition, and the program is built without the laws. The test that is named has to find it.
BUILD: a step on trust, a law that is not total or says less, a file that is left out, another compiler or solver, or a failing trusted.py, in a
copy of the folders. build.sh has to end with an error that names it. For some, trusted.py is switched off, as it may refuse the same.
SETTINGS: a setting or an old file that could change the answer does not when build.sh is as it is, and does without its line for it.
LEAN: in the bounds of the aspect or in their proofs. lean/check.py has to fail.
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
 'the signal of a closed pipe': u(('Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;\n', '')), 'large files are cut': u((READ, '(let s = ' + READ + ' in if String.length s > 200_000_000 then String.sub s 0 200_000_000 else s)')), 'OUT can be read by its owner only': u(('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] 0o600 out')), 'a longer file from before': u(('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_binary ] 0o666 out')), 'a - is standard input': u((READ, '(if file = "-" then In_channel.input_all stdin else ' + READ + ')')), 'nothing is said at the end': u(('print_endline "done"; ', '')), 'an unwritten rest is lost': u(('close_out to_; ', 'close_out_noerr to_; ')),
}
TESTS = {'listed is forgotten': ('effects', question('if before then { figure', 'if true then { figure')), 'the weight of a class is forgotten': ('effects', cc('{ v; w } :: h.l', '{ v; w = 1 } :: h.l')), 'the sizes of the rows are forgotten': ('effects', ac('(number_of s (7 + j.h + r))', '30_000')),
 'a half, made up': ('runner_test', pixel(NEAREST, '(Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z) (Bigint.mul 2Z b)\n')), 'the bounds are not sure below 10^-6': ('runner_test', part_of('bounds_spec')('= 6_100Z', '= 6_100_000_000_000_000Z')), 'the bounds are always sure': ('runner_test', kc('let sure = high = 90_000 ||', 'let sure = true ||'))}
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; QUIET = SURE[:-1] + ' [@@warning "-228"]\n'; LIBRARY = '.tools/vox/verification/library/'; D = 'native/sites/'
FALSE = '\nlet last (b : Number_spec.bytes) : {u : unit | Iarray.length b = 7} = raise Not_found\n'
# file, what stands in front of it, or a text and what stands for it, or ('end', what is added), what build.sh has to say, and more:
# off: trusted.py finds nothing; fake: a program of this name that accepts all; words: what is typed behind build.sh
LISTED = 'order.txt has other files than build.sh'; ORDER = D + 'order.txt'; OTHER = 'not the known compiler, solver or interpreter'; W = D + 'whole_laws.ml'; OFF = dict(off=True); CONTRACT = 'File "contract.ml"'
BUILD = {**{f'a false step in {f}.ml': (D + f'{f}.ml', QUIET, D + f'{f}.ml:1:') for f in ('pixel_laws', 'program', 'aspect_code', 'plain', 'run')}, **{f'a false step in {f}.ml': (f'native/{f}.ml', QUIET, f'native/{f}.ml:1:') for f in ('zones/maps_spec', 'ground/ground_spec', 'library/fill')},
 'a false step, for the compiler': (D + 'pixel_laws.ml', SURE, 'Error (warning 228', OFF), 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another step that makes arrays': ('native/library/fill.ml', ('end', '\n(* *)\n'), 'library/fill.ml has changed'),
 'a last theorem that raises': (W, ('end', FALSE), W + ':'), 'a last theorem that raises, for marks.py': (W, ('end', FALSE.replace('b = 7', 'b === 7')), 'not total: whole_laws last', OFF), 'a constant that raises': (D + 'program.ml', ('end', '\nlet last : {n : int | n = n + 1} = raise Not_found\n'), 'not total: program does something at the start, a constant', OFF), 'the program ends before it starts': (D + 'program.ml', ('end', '\nlet () = exit 0\n'), 'not total: program does something at the start'), 'a module with the name of a file': (D + 'pixel_laws.ml', ('end', '\nmodule Whole_laws = struct end\n'), 'has a module with the name of another file: Whole_laws'),
 'the last laws are left out': (ORDER, ('whole_laws\n', ''), LISTED), 'a file more': (ORDER, ('number_spec\n', 'iarray\nnumber_spec\n'), LISTED), 'nothing is said of a map': (W, ('then Aspect_plain.aspect_says b o\n', 'then true\n'), 'File "whole_laws.ml"'), 'one answer for some files only': (W, ('let (only_one @ total) (one : aspect_one @ total) (b : bytes)', 'let (only_one @ total) (one : aspect_one @ total) (b : {b : bytes | Iarray.length b < 9})'), CONTRACT),
 'trusted.py does not finish': ('native/trusted.py', 'raise SystemExit("stopped")\n', 'trusted.py did not finish'), 'another compiler': (ORDER, '', OTHER, dict(fake='ocamlopt')), 'another solver': (ORDER, '', OTHER, dict(fake='z3')), 'another interpreter': (ORDER, '', OTHER, dict(fake='PYTHON')), 'a false step, and another python3 in PATH': (D + 'pixel_laws.ml', QUIET, D + 'pixel_laws.ml:1:', dict(fake='python3')), 'a false step, and BASH_ENV': (D + 'pixel_laws.ml', QUIET, D + 'pixel_laws.ml:1:', dict(fake='BASH_ENV')), 'another script that calls the compiler': ('native/areas/voxc', ('end', 'exit 0\n'), OTHER), 'a word that is not known': (ORDER, '', 'build.sh, or build.sh lean', dict(words=['clean'])),
}
TEXT = {m: (built / f'{m}.ml').read_text() for m in [*ALL, 'run']}
ALIKE = {
 'a weight of 10^12 + 1': everywhere(('<= 1_000_000_000_000', '<= 1_000_000_000_001')) + pl('1_000_000_000_000Z) else bad', '1_000_000_000_001Z) else bad'), 'a text of 10,001': codes('10_000 < n', '10_001 < n') + tc('10_000 < n', '10_001 < n') + cp('10_000Z', '10_001Z') + part_of('codes_laws')('10_000', '10_001', 'each'), 'a size of 999 mm': everywhere(('1_000 <= number', '999 <= number'), ('1_000 <= v', '999 <= v'), (' 1_000Z 1_000_000Z false', ' 999Z 1_000_000Z false')),
 'Fine has another letter': names('[ 70; 105; 110; 101 ]', '[ 70; 105; 109; 101 ]') + np('capital 6 :: small 9 :: small 14 :: small 5', 'capital 6 :: small 9 :: small 13 :: small 5') + part_of('names_laws')('on 70 (on 105 (on 110 (last 101)))', 'on 70 (on 105 (on 109 (last 101)))'), 'the slope of 0 is missing': question('if k <= 5 then any_value', 'if k <= 4 then any_value') + pl('then k < 6 ||', 'then k < 5 ||'), 'percentile 94': everywhere(('90Z; 95Z ]', '90Z; 94Z ]'), ('[ 95Z ]', '[ 94Z ]')), 'the word for flat': question('[ 102; 108; 97; 116 ]', '[ 102; 108; 97; 115 ]') + np('small 6 :: small 12 :: small 1 :: small 20', 'small 6 :: small 12 :: small 1 :: small 19'),
 'water of 14 mm': names('c = 6 then 15Z', 'c = 6 then 14Z') + np('6Z then 15Z', '6Z then 14Z'), 'another reason for the percent': question('then 13', 'then 14') + qc('then 13', 'then 14') + pl('then 13Z', 'then 14Z'), 'a sector 8': question('0 <= v && v <= 7', '0 <= v && v <= 8') + pl('(within 0Z v 7Z', '(within 0Z v 8Z') + part_of('refusal_laws')('within 0Z v 7Z = (0 <= n && n <= 7)', 'within 0Z v 8Z = (0 <= n && n <= 8)'), 'a missing pixel is 8': aspect('Unknown -> 9 ::', 'Unknown -> 8 ::') + ap('then k = 9 && e = 2', 'then k = 8 && e = 2') + part_of('aspect_laws')('r c 9 2 255', 'r c 8 2 255'),
 'land from code 4 on': names('if t = 8 then 5 else 1', 'if t = 8 then 4 else 1') + np('from_to 5Z 12Z', 'from_to 4Z 12Z'),
}
K, B, R = 'bounds_spec.ml', 'Bounds.lean', 'Results.lean'
LEAN = {'no error of the sine': [(K, '= 6_100Z', '= 0Z')], 'always sure': [(K, 's = 90_000Z || misses s n d', 's = 90_000Z || misses s n d || 0Z <= n')], 'a wider margin': [(K, '= 6_100Z', '= 6_100_000_000_000_000Z')], 'half a step more': [(K, '2Z * s + 1Z', '2Z * s + 2Z')], 'from the west side': [(K, 'quarter_is (a - 180_000Z)', 'quarter_is (a - 270_000Z)')], 'a full turn is 360,000': [(K, 'a = 0Z && quarter_is', 'a = 360_000Z && quarter_is')], 'the bound of the rule is wider': [(R, '< 1 / 10 ^ 9', '< 1 / 10 ^ 8')], 'a result with sorry': [(R, ':= aspect_one', ':= by sorry')]}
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
    if isinstance(text, tuple) and text[0] != 'end' and old.count(text[0]) != 1: sys.exit(f'{name}: not once in {file}')
    f.write_text(text + old if isinstance(text, str) else old + text[1] if text[0] == 'end' else old.replace(*text))
    return dir
def build(kind, name, change):
    file, text, want, *more = change; more = more[0] if more else {}; dir = copy_of(kind, name, file, text); env = {'ONLY': 'proof'}
    if 'off' in more: (dir / 'native/trusted.py').write_text('print("0 allowed, 0 not allowed")\n')
    if fake := more.get('fake'):
        f = dir / 'fake' / fake; f.parent.mkdir(); f.write_text('grep() { true; }\n' if fake == 'BASH_ENV' else '#!/bin/sh\necho "0 allowed, 0 not allowed"\n'); f.chmod(0o755)
        env |= {'ocamlopt': {'VOX': str(f)}, 'PYTHON': {'PYTHON': str(f)}, 'BASH_ENV': {'BASH_ENV': str(f)}}.get(fake, {'PATH': f'{f.parent}:{os.environ["PATH"]}'})
    c = subprocess.run([dir / 'native/sites/build.sh', *more.get('words', [])], capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir)
    said = next((l for l in (c.stdout + c.stderr).split('\n') if want in l), None)
    return c.returncode != 0 and said is not None, f'build.sh: {said[:110]}' if said and c.returncode else 'NOT REFUSED ' + (c.stdout + c.stderr)[-200:]
CLEAN = '/usr/bin/env -i HOME'; CLEAR = 'rm -f build/sites/*.ml build/sites/*.mli build/sites/*.cm* build/sites/*.o build/sites/sites\n'; S = D + 'build.sh'
# file, change, which setting, and whether it changes something: the cache is filled, build.sh fails, or the old file is there at the end
SETTINGS = {'the cache of Vox': (ORDER, '', 'cache', False), 'the cache of Vox, without the line': (S, (f'exec {CLEAN}', ': '), 'cache', True), 'another library of OCaml': (ORDER, '', 'library', False), 'another library of OCaml, without the line': (S, (f'exec {CLEAN}', ': '), 'library', True), 'CDPATH': (ORDER, '', 'cdpath', False), 'an old file': (ORDER, '', 'old', False), 'an old file, without the line': (S, (CLEAR, ''), 'old', True)}
def setting(kind, name, change):
    file, text, which, matters = change; dir = copy_of(kind, name, file, text); d = dir / 'cache'; d.mkdir(); old = dir / 'native/build/sites/old.cmi'; old.parent.mkdir(parents=True, exist_ok=True)
    if which == 'old': old.write_text('')
    env = {'cache': {'VOX_VERIFY_CACHE': str(d)}, 'library': {'OCAMLLIB': str(d)}, 'cdpath': {'CDPATH': str(d)}}.get(which, {}); (d / 'native/sites').mkdir(parents=True) if which == 'cdpath' else None
    call = ['native/sites/build.sh'] if which == 'cdpath' else [dir / 'native/sites/build.sh']
    c = subprocess.run(call, cwd=dir, capture_output=True, text=True, env=os.environ | env | {'ONLY': 'proof'})
    seen = {'cache': any(p.is_file() for p in d.rglob('*')), 'library': c.returncode != 0, 'cdpath': c.returncode != 0 or (d / 'native/build').exists(), 'old': old.exists()}[which]; shutil.rmtree(dir)
    return seen == matters and (which == 'library' or c.returncode == 0), f'{"changes" if seen else "does not change"} something, build.sh ends with {c.returncode}'
def alike(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, [m for m in again if m != 'run'])
    if c: shutil.rmtree(dir); return False, f'Vox rejects it: {c}'
    subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in LINKED], 'run.ml', '-o', 'sites'], cwd=dir, check=True, capture_output=True)
    c = subprocess.run([sys.executable, '-I', here / 'examples.py', dir / 'sites'], capture_output=True, text=True); shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'every proof holds, examples.py: {said[-1]}, {said[0][:90]}' if c.returncode else 'NOT FOUND'
lean_text = lambda f: (here / f if f == K else here / 'lean' / f).read_text()
def lean(kind, name, changes):
    dir = folder(kind, name); words = []
    for f, s in altered(name, changes, lean_text).items(): (dir / f).write_text(s); words.append(f'{f}={dir / f}')
    with ONE: c = subprocess.run([sys.executable, '-I', here / 'lean/check.py', 'keep', f'out={dir / "lean"}', *words], capture_output=True, text=True)
    shutil.rmtree(dir); said = next((l for l in c.stdout.split('\n') if 'error' in l or 'sorry' in l), '')
    return c.returncode == 1 and bool(said) and 'Traceback' not in c.stderr, f'Lean: {said[:110]}' if c.returncode else 'NOT REJECTED'
if __name__ == '__main__':
    for m in [*OWN, 'run']:
        if (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    kinds = (('BOTH', BOTH, proof), ('CODE', CODE, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('RUN', RUN, tested), ('TESTS', TESTS, tested), ('BUILD', BUILD, build), ('SETTINGS', SETTINGS, setting), ('LEAN', LEAN, lean))
    work = [(f, k, n, c) for k, d, f in kinds for n, c in d.items() if part in n or part == k]
    for f, k, n, c in work:  # every text to change is there: seen before the first run
        if f not in (build, setting): altered(n, c[1] if k == 'TESTS' else c, lean_text if f is lean else TEXT.get)
    if any(f is lean for f, *_ in work):  # once for all of them, and removed at the end
        if subprocess.run([sys.executable, '-I', here / 'lean/check.py', 'keep'], capture_output=True).returncode: sys.exit('lean/check.py fails without a mistake')
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda w: w[0](*w[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    if any(f is lean for f, *_ in work): shutil.rmtree(native / 'build/sites_lean')
    print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
