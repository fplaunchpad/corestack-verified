"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code but for the tree, the sorting, the index, the scan, the writing and the program. The code has to pass, or to fail in a
proof, and if it passes one of the files of laws has to fail in a proof, not in a type.
CODE: in the code alone. A proof has to fail there.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, plain.ml or [line_right], which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement, and in laws that say the same words. All files of laws pass. What build.sh writes out of the second
statement, words.ml or letters.ml, has to fail in a proof, and for those in WRITTEN the limits and lists in contract.ml too. examples.py has to find it as
well, but for one in LARGE, as the question that shows it takes too much memory.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
TESTS: in the definition, and the program is built without the laws. The test that is named has to find it.
BUILD: a step on trust, a law that is not total or says less, a file that is left out, another compiler or solver, or a failing trusted.py, in a
copy of the folders. build.sh has to end with an error that names it. For some, trusted.py is switched off, as it may refuse the same.
SETTINGS: a setting of the caller, an old file or a compiled file that is planted does not change the answer when build.sh is as it is, and does without its
lines for it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. That a proof fails does not show that the
law is false."""
import os, pathlib, py_compile, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/village_records'; voxc = native / 'areas/voxc'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CODE_FILES = ['tree', 'sort', 'index', 'scan', 'writing', 'program']; LAWS = OWN[OWN.index('text_laws'):]; LAWS.remove('plain')
def of(file): return lambda a, b: [(file, a, b)]
c, r, k, q, t, s, p, i, so, tr, wr, w, l = map(of, ('cell_spec', 'rule_spec', 'column_spec', 'question_spec', 'text_spec', 'scan', 'program', 'index', 'sort', 'tree', 'writing', 'whole_laws', 'plain'))
BOTH = {
 'a half goes down': c('(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)'), 'no line before no number': c('if key < 1Z then missing 7Z', 'if key < 1Z && not (all_same key [ key ]) then missing 7Z'), 'no number before no layer': c('  | Absent -> missing 1Z\n', '  | Absent -> if key < 1Z then missing 7Z else missing 1Z\n'),
 'the state: no number before no layer': c('match layer with Absent -> 1Z | Lines l -> if key', 'match layer with Absent -> if key < 1Z then 7Z else 1Z | Lines l -> if key'), 'blank before differ': c('if not (all_same v rest) then missing 3Z else if v = m () then missing 4Z', 'if v = m () then missing 4Z else if not (all_same v rest) then missing 3Z'),
 'lines that differ are not matched': c('else if has_line key l then 0Z else 2Z', 'else if has_line key l && all_same (field (match l with [] -> [] | x :: _ -> x.fields) 0Z) (found key 0Z l) then 0Z else 2Z'), 'M in a line is passed over': c('if x.key = key then field x.fields j :: found', 'if x.key = key && field x.fields j <> m () then field x.fields j :: found'), 'the first line counts': c('v :: rest -> if not (all_same v rest) then', 'v :: rest -> if v <> v && all_same v rest then'),
 'a blank is 0': c('else if v = m () then missing 4Z', 'else if v = m () then known 0Z'), 'the last missing cell gives the reason': c('if c.why <> 0Z then c.why else first_missing rest', 'let later = first_missing rest in if later <> 0Z then later else c.why'), 'a sum over the known ones': c('let why = first_missing l in if why <> 0Z then', 'let why = first_missing l in if why <> 0Z && known_sum l = 0Z then'),
 'skip without a known one is no answer': c('if count l = 0Z then 5Z else', 'if count l = 0Z || (gaps = 1Z && knowns l = 0Z) then 5Z else'), 'skip also with strict': c('gaps = 1Z && knowns l <> 0Z', 'knowns l <> 0Z'), 'an empty list is 0': c('if count l = 0Z then 5Z else if', 'if'),
 'coverage without rows is 0': r('if whole = 0Z then missing 5Z', 'if whole = 0Z then known 0Z'), 'coverage: no answer before no layer': r('if not there then missing 1Z else if whole = 0Z then missing 5Z', 'if whole = 0Z then missing 5Z else if not there then missing 1Z'), 'coverage in percent': r('1_000_000Z * part', '100Z * part'), 'only M has no number': r('one_if (x.key_ < 1Z)', 'one_if (x.key_ = m ())'),
 'a village counts for each row': r(' && not (comes x.key_ rest)) + villages', ') + villages'), 'a row without a number is a village': r('one_if (1Z <= x.key_ && (not', 'one_if ((not'), 'an unused key counts for each line': r('one_if (not (has_line x.key rest) && not', 'one_if (not'), 'used keys are counted': r('not (has_line x.key rest) && not (comes x.key rows)', 'not (has_line x.key rest) && comes x.key rows'), 'the villages of the coverage are rows': r('put (coverage there (villages true l) (villages false l))', 'put (coverage there (villages true l) (rows l))'),
 'quiet for a village without a line': r('quiet = 1Z && c.why = 4Z', 'quiet = 1Z && (c.why = 4Z || c.why = 2Z)'), 'quiet also with 0': r('if quiet = 1Z && c.why = 4Z', 'if c.why = 4Z'), 'large has the sheep': r('put (sum 0Z 4Z)', 'put (sum 0Z 6Z)'), 'small lacks the pigs': r('put (sum 4Z 10Z)', 'put (sum 4Z 8Z)'), 'goats and pigs change places': r('(put (sum 6Z 8Z) (put (sum 8Z 10Z)', '(put (sum 8Z 10Z) (put (sum 6Z 8Z)'), 'the known counts after quiet': r('knowns x.cells :: rest', 'knowns l :: rest'),
 'M is the first group': r('if g = m () then false else h = m () || g < h', 'g < h'), 'the largest group first': r('h = m () || g < h', 'h = m () || h < g'), 'once also for rows without a number': r('each <> 1Z && 1Z <= v && is_in', 'each <> 1Z && is_in'), 'each and once change places': r('each <> 1Z && 1Z <= v', 'each = 1Z && 1Z <= v'), 'p before x': r('if x.why <> 0Z then missing x.why else if p.why <> 0Z then missing p.why', 'if p.why <> 0Z then missing p.why else if x.why <> 0Z then missing x.why'),
 'people where x is missing': r('(if (at x.cells 1Z).why = 0Z && (at x.cells 2Z).why = 0Z then', '(if (at x.cells 2Z).why = 0Z then'), 'no people before a gap': r('if why <> 0Z then missing why else if p = 0Z then missing 5Z', 'if p = 0Z then missing 5Z else if why <> 0Z then missing why'), 'the mean over all places': r('known (nearest (known_sum c) (knowns c)))\nlet[@def] rec in_class', 'known (nearest (known_sum c) (count c)))\nlet[@def] rec in_class'),
 'a missing class is not counted': r('count c - knowns c :: rest', '0Z :: rest'), 'high and low change places': r('in_class 1Z c :: in_class 2Z c :: in_class 3Z c', 'in_class 3Z c :: in_class 2Z c :: in_class 1Z c'), 'the k of the animals beside the mean': r('(knowns x :: in_class', '(knowns a :: in_class'), 'the rows of a group are its places': r('g :: n :: rows l', 'g :: rows l :: rows l'),
 'an own area that is missing counts in column': r('s.own.why = 0Z || some_own rest', 's.own.why = 0Z || s.own.why = 3Z || some_own rest'), 'each: the reason of own': r('(if s.own.why = 0Z then s.own else s.shape) else if column', '(if s.own.why = 0Z || s.shape.why <> 0Z then s.own else s.shape) else if column'), 'an area at the limit is large': r('area.v <= least', 'area.v < least'), 'the label before the limit': r('if area.v <= least then known 0Z else if label.why <> 0Z then missing label.why', 'if label.why <> 0Z then missing label.why else if area.v <= least then known 0Z'),
 'label 2 is plains': r('(k = 0Z || k = 1Z || k = 3Z)', '(k = 0Z || k = 2Z || k = 3Z)'), 'label 1 has slopes': r('s.label (k = 0Z || k = 3Z)', 's.label (k = 0Z || k = 1Z || k = 3Z)'), 'column and each change places': r('else if from = 2Z then', 'else if from = 3Z then'),
 'heights in cm': r('over why (10Z * lowest l)', 'over why (lowest l)'), 'the highest is the lowest': r('10Z * highest l', '10Z * lowest l'), 'a missing height is the lowest': r('if c.why <> 0Z then other else if other = m () || c.v < other', 'if other = m () || c.v < other'), 'a missing height has reason 2': r('if h = m () then missing 4Z', 'if h = m () then missing 2Z'), 'an absent map is 0 of 0 and no answer': r('put (missing 1Z) (put (missing 1Z) (put (missing 1Z) [ 0Z; 0Z ]))', 'put (missing 1Z) (put (missing 1Z) (put (missing 5Z) [ 0Z; 0Z ]))'),
 'an entry at the lower limit is below': k('v < low then', 'v <= low then'), 'a limit that is not there is 0': k('if has_low = 1Z && v < low', 'if v < low'), 'a missing entry makes the column wrong': k('first_from 2Z 1Z f', 'first_from 1Z 1Z f'), 'below and above change places': k('how_often 3Z f; how_often 4Z f; first', 'how_often 4Z f; how_often 3Z f; first'), 'places from 0 on': k('first_from 2Z 1Z f', 'first_from 2Z 0Z f'), 'the number -10^12 is missing': k('if x.key = 0Z then 1Z', 'if x.key = 0Z || v = m () then 1Z'),
 'capitals stay': k('then c + 32Z', 'then c'), 'Z stays': k('c <= 90Z', 'c <= 89Z'), 'an underscore stays': k(' || c = 95Z', ''), 'a no-break space is a space': k('c = 13Z then', 'c = 13Z || c = 160Z then'), 'two spaces stay two': k('if c = 32Z && d = 32Z then d :: more', 'if c = 32Z && d = 32Z then c :: d :: more'), 'a space at the end stays': k('let t = tidy x.fields', 'let t = front_off (one_space (plain_signs x.fields))'), 'no data is a name': k('if same_text t (no_data ()) then []', 'if same_text t (no_data ()) && x.key = 0Z then []'),
 'missing names are others': k('(match t with [] -> false | _ -> true) && not (is_among t names)', 'not (is_among t names)'), 'the names in another order': k('named n l :: each_named names l rest', 'each_named names l (named n l :: rest)'), 'the same name twice is taken': k('not (is_among t rest) && names_right rest', 'names_right rest'),
 'size before argument': q('if not (arguments_right q) then 11Z else if not (sizes_right q) then 12Z', 'if not (sizes_right q) then 12Z else if not (arguments_right q) then 11Z'), 'only the first table is looked at': q(' && lines_right q.kind 2Z (lines_in q.two)', ''), '101 names': q('(how_many l) 100Z', '(how_many l) 101Z'), 'F to 999': q('q.a 1_000Z', 'q.a 999Z'), 'a text of 1,001': q('<= 1_000Z', '<= 1_001Z'), 'x to 10^8': q('else if j = 1Z then With_gaps (0Z, 1_000_000Z)', 'else if j = 1Z then With_gaps (0Z, 100_000_000Z)'),
 'M is a key': q('  else Always (1Z, 1_000_000_000Z)', '  else With_gaps (1Z, 1_000_000_000Z)'), 'a group 0': q('With_gaps (1Z, 1_000_000_000Z)', 'With_gaps (0Z, 1_000_000_000Z)'), 'lo above hi is taken': q(' && (q.a = 0Z || q.c = 0Z || q.b <= q.d)', ''), 'a height above': q('With_gaps (-100_000Z, 1_000_000Z)', 'With_gaps (-100_000Z, 10_000_000Z)'), 'a word that is no number in a line is a gap': q('not x.odd && fits', 'fits'), 'more words are passed over': q('if is_empty l && is_formed q', 'if is_formed q'),
 'a return is no blank': t('c = 32 || c = 9 || c = 13', 'c = 32 || c = 9'),
}
CODE = {
 'the tree goes left for odd keys': tr('else if is_even key then get l (half key)', 'else if not (is_even key) then get l (half key)'), 'keys of 10^15 are lost': tr('if k = 0 then those key i.large', 'if k = 0 then []'), 'the newest line alone': tr('Fork (l, x :: here, r)', 'Fork (l, [ x ], r)'),
 'equal groups stay twice': so('{r : t list | r === sorted (both a b)}', '{r : t list | r === both a b}'), 'a blank is a known number': i('else if v = m () then missing 4Z else known v) :: more', 'else known v) :: more'), 'a number below 1 has its lines': i('Lines l when 1Z <= key ->', 'Lines l ->'), 'the second field first': i('0Z n (left_of key 0Z l) |', '0Z n (left_of key 1Z l) |'),
 'only two lines of a number are compared': i('with x :: _ :: _ -> [ x; { key; fields = seconds (left_of key 0Z l) n; odd = false } ]', 'with x :: y :: _ -> [ x; y ]'), 'only the first line of a number counts': i('with x :: _ :: _ -> [ x; { key; fields = seconds (left_of key 0Z l) n; odd = false } ]', 'with x :: _ :: _ -> [ x ]'), 'the last field is not compared': i('seconds (left_of key 0Z l) n; odd = false } ]', 'seconds (left_of key 0Z l) (n - 1Z); odd = false } ]'),
 'a number that is met again loses its lines': i('if member r x.key then r else keep_all', 'if member r x.key then index [] else keep_all'), 'one field less is looked at': i('(compact 10Z q.two)', '(compact 9Z q.two)'), 'a number below 0 loses its minus': wr('then 45 :: natural', 'then natural'),
 'a village is not kept as seen': i('(keep (bare_line v) i) rest', 'i rest'), 'the state from the wrong table': i('state_ = state own key', 'state_ = 0Z'), 'groups are not sorted': i('(Sort.quick (groups_in one))', '(groups_in one)'), 'own twice': i('shape = cell x w 1Z', 'shape = cell x w 0Z'), 'the lines of the terrain for the areas': i('let x = own_lines a w', 'let x = own_lines b w'), 'unused keys are not kept': i('set = keep x r.set }', 'set = r.set }'),
 'no refusal in the code': i('let why = refusal q in', 'let why = 0Z in'), 'another section is answered': i('if k = 4Z then herds', 'if k = 8Z then herds'),
}
SAME = {'a blank in another order': t('c = 32 || c = 9 || c = 13', 'c = 13 || c = 32 || c = 9'), 'the names of labels in another order': r('(k = 0Z || k = 1Z || k = 3Z)', '(k = 3Z || k = 1Z || k = 0Z)'), 'the range of a class by its numbers': l('v = 1Z || v = 2Z || v = 3Z)', 'v = 3Z || v = 2Z || v = 1Z)')}
LOOSE = {
 'a figure without its reason': l('out a (o + 1Z) = reason && out a o = (if', 'out a o = (if'), 'a missing quotient may be any number': l('else out a o = gone ())\nlet[@def transparent] or_else', 'else true)\nlet[@def transparent] or_else'), 'a quotient may be one more': l('2Z * (r * q) <= 2Z * p + q', '2Z * (r * q) <= 2Z * p + 3Z * q'), 'the length of a matching is free': l('if stop <= i then size a = o\n  else out a o = match_', 'if stop <= i then true\n  else out a o = match_'),
 'nothing is said of unused keys': l(' && out a 10Z = in_no_row l (e + 2Z) (line_count l e)', ''), 'the state of a row is free': l('else out a o = match_ (record l i) && fields', 'else fields'), 'the last field is free': l('n <= j || (is_figure', 'n <= j + 1Z || (is_figure'), 'nothing is said of small': l(' && herd_says v quiet 4Z 10Z a (o + 12Z)', ''), 'the known counts are free': l(' && out a (o + 16Z) = known_counts v 0Z 10Z', ''),
 'the first wrong entry is free': l(' && out a 7Z = first_wrong l 7Z stop 1Z', ''), 'ok is free': l('    && is_figure a 1Z 0Z (if out a 4Z = 0Z && out a 5Z = 0Z && out a 6Z = 0Z then 1Z else 0Z)', ''), 'the number of each name is free': l('size a = 6Z + n && each_name_says l 7Z n a 3Z', 'size a = 6Z + n'), 'the others are free': l(' && out a (4Z + n) = strays l n (e + 2Z) m', ''),
 'any order of groups': l('if next = 0Z then size a = o else', 'if next = 0Z then true else'), 'the matched places are free': l(' && out a (o + 3Z) = sum 3Z', ''), 'the class low is free': l(' && out a (o + 12Z) = sum 11Z', ''), 'the flag of slopes is free': l(' && is_figure a (o + 4Z) reason', ' || is_figure a (o + 4Z) reason'), 'the lowest is some height': l(' && none_lower l 7Z stop (out a 1Z)', ''), 'the highest is above all': l('some_height l 7Z stop (out a 3Z) && none_higher', 'none_higher'), 'the number of pixels is free': l(' && out a 8Z = n', ''),
 'argument and size at once': l('(why = 12Z && bad_size l && not (bad_argument l))', '(why = 12Z && bad_size l)'), 'a refused line may be answered': w('else size a = 1Z && is_refused l (Plain.out a 0Z)', 'else true'), 'a line that is no question may say anything': w('then a === [ 2Z ] else', 'then true else'), 'a number may be written with zeros in front': w('one_line out && neat 0 out &&', 'one_line out &&'), 'the answer of an accepted line is free': w('then answer_says l a else', 'then true else'),
}
ALIKE = {
 'large has the sheep, in both': r('put (sum 0Z 4Z)', 'put (sum 0Z 6Z)') + l('herd_says v quiet 0Z 4Z a (o + 10Z)', 'herd_says v quiet 0Z 6Z a (o + 10Z)') + [('village_laws', 'part h 0Z 4Z', 'part h 0Z 6Z'), ('village_laws', 'herd_part v quiet c 0Z 4Z', 'herd_part v quiet c 0Z 6Z'), ('unique_laws', 'one_herd v q 0Z 4Z', 'one_herd v q 0Z 6Z')],
 'F to 2,000': q('q.a 1_000Z', 'q.a 2_000Z') + l('1_001Z <= v 1Z', '2_001Z <= v 1Z') + [('refusal_laws', 'from_to_def 0Z a 1_000Z', 'from_to_def 0Z a 2_000Z'), ('answer_laws', 'from_to_def 0Z q.a 1_000Z', 'from_to_def 0Z q.a 2_000Z')],
 'W to 200,000': q('q.a 100_000Z', 'q.a 200_000Z') + l('100_001Z <= v 1Z', '200_001Z <= v 1Z') + [('refusal_laws', 'from_to_def 1Z a 100_000Z', 'from_to_def 1Z a 200_000Z')],
 'least is not looked at': q(' && from_to 0Z q.c 100_000_000_000_000Z', '') + l(' || outside 0Z (v 3Z) 100_000_000_000_000Z', ''), '200 names': q('(how_many l) 100Z', '(how_many l) 200Z') + l('101Z <= v 6Z', '201Z <= v 6Z') + [('refusal_laws', '(how_many one) 100Z', '(how_many one) 200Z'), ('answer_laws', '(how_many one) 100Z', '(how_many one) 200Z')],
 'no limit of lines for the second table': q('few (most_of_first q.kind) q.one && few 10_000_000Z q.two\n', 'few (most_of_first q.kind) q.one\n') + l('  10_000_001Z <= m\n  || (kind <> 4Z', '  (kind <> 4Z'), 'a text of 2,000 signs': q('<= 1_000Z', '<= 2_000Z') + l('0Z 1_000Z || some_uneven', '0Z 2_000Z || some_uneven') + l('(e + 2Z) m 0Z 1_000Z', '(e + 2Z) m 0Z 2_000Z') + [('refusal_laws', '(if short then 1_000Z else n)', '(if short then 2_000Z else n)', 'each')],
 'a village to 10^10': q('else Always (1Z, 1_000_000_000Z)', 'else Always (1Z, 10_000_000_000Z)') + l('is_second || kind = 7Z then not (outside 1Z v 1_000_000_000Z)', 'is_second || kind = 7Z then not (outside 1Z v 10_000_000_000Z)') + [('refusal_laws', 'from_to_def 1Z v 1_000_000_000Z; from_to_def (-1', 'from_to_def 1Z v 10_000_000_000Z; from_to_def (-1')],
 'a label 4': q('else With_gaps (0Z, 3Z))', 'else With_gaps (0Z, 4Z))') + l('v = 0Z || v = 1Z || v = 2Z || v = 3Z else', 'v = 0Z || v = 1Z || v = 2Z || v = 3Z || v = 4Z else') + [('refusal_laws', 'from_to_def 0Z v 3Z', 'from_to_def 0Z v 4Z')],
 'a dash is no gap': k('c = 45Z || ', '') + l('c = 45Z || ', ''), 'the word no is missing': k('[ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ]', '[ 110Z; 111Z ]') + l('[ 96Z + 14Z; 96Z + 15Z; 32Z; 96Z + 4Z; 96Z + 1Z; 96Z + 20Z; 96Z + 1Z ]', '[ 96Z + 14Z; 96Z + 15Z ]'),
 'quiet hides a village without a line': r('quiet = 1Z && c.why = 4Z', 'quiet = 1Z && c.why = 2Z') + l('quiet = 1Z && why v j = 4Z', 'quiet = 1Z && why v j = 2Z') + [('heart_laws', 'if quiet = 1Z && c.why = 4Z then d.v', 'if quiet = 1Z && c.why = 2Z then d.v')],
 'coverage in thousandths': r('1_000_000Z * part', '1_000Z * part') + l('(1_000_000Z * found)', '(1_000Z * found)') + l('(1_000_000Z * some)', '(1_000Z * some)') + [(f, a, a.replace('1_000_000Z', '1_000Z'), 'each') for f, a in (('matching_laws', '1_000_000Z * part'), ('heart_laws', '1_000_000Z * part'), ('unique_laws', '1_000_000Z * found'), ('unique_laws', '1_000_000Z * some'))],
 'an area at the limit is large, in both': r('area.v <= least', 'area.v < least') + l('small = seen v j <= number_at l 3Z', 'small = seen v j < number_at l 3Z') + [('shed_laws', 'small = seen v j <= least', 'small = seen v j < least'), ('unique_laws', 'small = seen v j <= number_at l 3Z', 'small = seen v j < number_at l 3Z'), ('heart_laws', 'if area.v <= least then 0Z', 'if area.v < least then 0Z'), ('heart_laws', 'if area.v > least && yes', 'if area.v >= least && yes')],
 'people of places without an index in the divisor': r('(if (at x.cells 1Z).why = 0Z && (at x.cells 2Z).why = 0Z then', '(if (at x.cells 2Z).why = 0Z then') + l('else if n = 8Z then (if why_place l 2Z i = 0Z then (if number_at l 3Z = 1Z then seen v 2Z else 1Z) else 0Z)', 'else if n = 8Z then (if number_at l 3Z = 1Z then (if why v 2Z = 0Z then seen v 2Z else 0Z) else if why_place l 2Z i = 0Z then 1Z else 0Z)'),
 'an entry at the upper limit is above': k('v > high then', 'v >= high then') + l('number_at l 4Z < number_at l (i + 1Z)', 'number_at l 4Z <= number_at l (i + 1Z)') + l('v 4Z < v 2Z)', 'v 4Z <= v 2Z)') + q('q.b <= q.d)', 'q.b < q.d)') + [('column_laws', 'number_at l 2Z <= number_at l 4Z', 'number_at l 2Z < number_at l 4Z', 'each')],
 'NA is missing': [('column_spec', 'if same_text t (no_data ()) then', 'if same_text t (no_data ()) || same_text t [ 110Z; 97Z ] then'), ('plain', 'reads l i stop [] 0Z || reads l i stop (no_data_ ()) 0Z', 'reads l i stop [] 0Z || reads l i stop (no_data_ ()) 0Z || reads l i stop [ 110Z; 97Z ] 0Z'), ('refusal_laws', 'reads_is l (p + 2Z) x.fields (no_data_ ()) 0Z; no_data_is ()', 'reads_is l (p + 2Z) x.fields (no_data_ ()) 0Z; reads_is l (p + 2Z) x.fields [ 110Z; 97Z ] 0Z; same_is (tidy x.fields) [ 110Z; 97Z ]; no_data_is ()'), ('refusal_laws', 'same_is (tidy x.fields) (no_data ()); same_is (tidy y.fields) (no_data ()); left_def', 'same_is (tidy x.fields) (no_data ()); same_is (tidy y.fields) (no_data ()); same_is (tidy x.fields) [ 110Z; 97Z ]; same_is (tidy y.fields) [ 110Z; 97Z ]; left_def')],
 'skip needs one known place in 1,000': [('cell_spec', 'gaps = 1Z && knowns l <> 0Z', 'gaps = 1Z && knowns l <> 0Z && count l <= 1_000Z * knowns l'), ('plain', 'gaps = 1Z && 1Z <= k', 'gaps = 1Z && 1Z <= k && n <= 1_000Z * k'), ('heart_laws', 'gaps = 1Z && 1Z <= knowns l then why = 0Z else why = first_missing l && (gaps <> 1Z || why <> 0Z)', 'gaps = 1Z && 1Z <= knowns l && count l <= 1_000Z * knowns l then why = 0Z else why = first_missing l && (gaps <> 1Z || why <> 0Z || 1Z <= knowns l)')],
 'each: a stated area of 0 is missing': [('rule_spec', '(if s.own.why = 0Z then s.own else s.shape)', '(if s.own.why = 0Z && s.own.v <> 0Z then s.own else s.shape)'), ('plain', 'if from = 2Z then (if why { l; p = 5Z; f = 2Z; key = w } 0Z = 0Z then', 'if from = 2Z then (if why { l; p = 5Z; f = 2Z; key = w } 0Z = 0Z && seen { l; p = 5Z; f = 2Z; key = w } 0Z <> 0Z then'), ('heart_laws', '(from = 2Z && s.own.why = 0Z)', '(from = 2Z && s.own.why = 0Z && s.own.v <> 0Z)')],
 'once: village 999999 stays each time': [('rule_spec', 'each <> 1Z && 1Z <= v && is_in v seen', 'each <> 1Z && 1Z <= v && v <> 999_999Z && is_in v seen'), ('index', 'each <> 1Z && 1Z <= v && member i v', 'each <> 1Z && 1Z <= v && v <> 999_999Z && member i v'), ('plain', 'number_at l 1Z = 1Z || number_at l i <= 0Z ||', 'number_at l 1Z = 1Z || number_at l i <= 0Z || number_at l i = 999_999Z ||'), ('group_laws', 'each <> 1Z && 1Z <= x.key && is_in x.key seen', 'each <> 1Z && 1Z <= x.key && x.key <> 999_999Z && is_in x.key seen')],
 'a half goes down for a divisor from 1,000 on': [('cell_spec', '(2Z * a + b) / (2Z * b)', '(if b < 1_000Z then (2Z * a + b) / (2Z * b) else (2Z * a + b - 1Z) / (2Z * b))'), ('plain', '2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q', 'if q < 1_000Z then 2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q else 2Z * p - q <= 2Z * (r * q) && 2Z * (r * q) < 2Z * p + q'), ('cell_laws', 'let _ : {u : unit | 2Z * p + q = 2Z * q * r + (2Z * p + q) mod (2Z * q)} = () in ()', 'if q < 1_000Z then begin let _ : {u : unit | 2Z * p + q = 2Z * q * r + (2Z * p + q) mod (2Z * q)} = () in () end else begin let _ : {u : unit | 2Z * p + q - 1Z = 2Z * q * r + (2Z * p + q - 1Z) mod (2Z * q)} = () in () end')],
}
LARGE = {'no limit of lines for the second table'}
WRITTEN = LARGE | {'NA is missing', 'skip needs one known place in 1,000', 'each: a stated area of 0 is missing', 'a half goes down for a divisor from 1,000 on', 'F to 2,000', 'W to 200,000', 'least is not looked at', '200 names', 'a text of 2,000 signs', 'a village to 10^10', 'a label 4', 'a dash is no gap', 'the word no is missing', 'quiet hides a village without a line', 'an area at the limit is large, in both', 'an entry at the upper limit is above'}
EACH = 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t'; READ = 'let s = In_channel.with_open_bin file In_channel.input_all in'; LINES = '\n      let b = lines s in'; OPEN = '\n      let ch = open_out_bin out in'; WRITE = 'Buffer.output_buffer ch b; close_out ch;'
u = lambda *l: [('run', a, b) for a, b in l]
RUN = {
 'IN named - is the standard input': u(('In_channel.with_open_bin file In_channel.input_all', '(if file = "-" then In_channel.input_all stdin else In_channel.with_open_bin file In_channel.input_all)')), 'IN is cut after 200,000,000 bytes': u((READ, READ + ' let s = if String.length s > 200_000_000 then String.sub s 0 200_000_000 else s in')), 'OUT is removed before it is written': u((OPEN, '\n      (if Sys.file_exists out then Sys.remove out);' + OPEN)),
 'a signal to stop ends it with 0': u(('  try Sys.with_async', '  Sys.Safe.set_signal Sys.sigterm (Sys.Signal_handle (Obj.magic_portable (fun _ -> exit 0)));\n  try Sys.with_async')), 'an interrupt ends it with 0': u(('  try Sys.with_async', '  Sys.Safe.set_signal Sys.sigint (Sys.Signal_handle (Obj.magic_portable (fun _ -> exit 0)));\n  try Sys.with_async')), 'a pipe that nobody reads ends it by a signal': u(('  Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;\n', '')),
 'only the first line': u((EACH + '; go later', EACH + '; ignore (later : Program.place)')), 'each line twice': u((EACH, EACH + '; ' + EACH)), 'the old output is not cut': u(('open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out')), 'the output is added to the old one': u(('open_out_bin out', 'open_out_gen [Open_append; Open_creat; Open_binary] 0o644 out')), 'a failure to close is hidden': u(('close_out ch;', 'close_out_noerr ch;')), 'the output is not closed': u((' close_out ch;', '')),
 'files that fail end with 0': u(('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0')), 'other words end with 0': u(('exit 1', 'exit 0')), 'nothing is printed': u(('print_endline "done"; ', '')), 'the standard output is not closed': u(('print_endline "done"; close_out stdout', 'print_string "done\\n"')), 'at most 64 KB are read': u((READ, 'let s = In_channel.with_open_bin file (fun c -> let b = Bytes.create 65536 in Bytes.sub_string b 0 (input c b 0 65536)) in')), 'IN is read by its length': u((READ, 'let s = In_channel.with_open_bin file (fun c -> really_input_string c (in_channel_length c)) in')), 'OUT is opened before IN is read': u((READ + LINES + OPEN, OPEN.strip() + '\n      ' + READ + LINES)),
 'a long line is cut': u((EACH, 'List.iteri (fun i v -> if i < 100 then Buffer.add_char b (Char.chr v)) t')), 'an answer is cut at 400 characters': u((EACH, 'List.iteri (fun i v -> if i < 400 then Buffer.add_char b (Char.chr v)) t')), 'OUT named - is the standard output': u((OPEN, '\n      let ch = if out = "-" then stdout else open_out_bin out in')), 'a reader that goes away is a success': u((WRITE, '(try ' + WRITE[:-1] + ' with Sys_error said when String.ends_with ~suffix:"roken pipe" said -> close_out_noerr ch);')), 'OUT is opened before its lines are there': u((LINES + OPEN, OPEN + LINES)), 'a line ends with CR LF': u((EACH, 'List.iter (fun v -> if v = 10 then Buffer.add_string b "\\r\\n" else Buffer.add_char b (Char.chr v)) t')), 'a byte order mark is passed over': u((READ, READ + ' let s = if String.starts_with ~prefix:"\\xef\\xbb\\xbf" s then String.sub s 3 (String.length s - 3) else s in')), 'done is said before the file is closed': u(('close_out ch;\n      print_endline "done"; close_out stdout', 'print_endline "done"; close_out ch; close_out stdout')),
 'the loop needs stack for each line': u(('| Program.Done -> ()', '| Program.Done -> 0'), (EACH + '; go later in\n  go (Program.first s)', EACH + '; 1 + go later in\n  ignore (go (Program.first s) : int)')), 'a full stack ends with 2': u(('Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match')), 'a full stack ends with 0': u(('| _ -> Printexc.to_string why); close_out_noerr stdout; exit 3', '| _ -> Printexc.to_string why); close_out_noerr stdout; exit (match why with Sys_error _ -> 3 | _ -> 0)')), 'the message of a failure may raise': u(('with why -> say (', 'with why -> prerr_endline (')), 'the message for other words may raise': u(('say "village_records IN OUT"', 'prerr_endline "village_records IN OUT"')), 'the message is tried again at the end': u(('with _ -> close_out_noerr stderr', 'with _ -> ()')),
 'large files are cut': u((READ, READ + ' let s = if String.length s > 50_000_000 then String.sub s 0 50_000_000 else s in')), 'OUT can be read by its owner only': u(('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] 0o600 out')), 'OUT is another file with its name': u((OPEN, OPEN.replace('open_out_bin out', 'open_out_bin (if Sys.file_exists out && Sys.is_regular_file out then out ^ ".part" else out)')), (WRITE, WRITE + ' (if Sys.file_exists (out ^ ".part") then Sys.rename (out ^ ".part") out);')),
 'lines are written from 100,000,000 characters on': u(('let lines s =', 'let lines out s ='), (EACH, EACH + '; if Buffer.length b > 100_000_000 then (let ch = open_out_bin out in Buffer.output_buffer ch b; close_out ch; Buffer.clear b)'), ('lines s in', 'lines out s in')), 'IN is cut at 128 MB': u((READ, READ + ' let s = if String.length s > 134_217_728 then String.sub s 0 134_217_728 else s in')), 'at most 10,000,000 lines': u(('let rec go (p', 'let k = ref 0 in\n  let rec go (p'), (EACH + '; go later in', EACH + '; incr k; if !k < 10_000_000 then go later in')),
 'IN is cut after 250,000,000 bytes': u((READ, READ + ' let s = if String.length s > 250_000_000 then String.sub s 0 250_000_000 else s in')), 'an answer above 200,000,000 bytes is cut': u((WRITE, WRITE.replace('ch b;', 'ch (if Buffer.length b > 200_000_000 then (let c = Buffer.create 1 in Buffer.add_string c (Buffer.sub b 0 200_000_000); c) else b);'))),
 'commas are blanks in a file .csv': u((READ, READ + ' let s = if String.ends_with ~suffix:".csv" file then String.map (fun c -> if c = \',\' then \' \' else c) s else s in')), 'a setting names another IN': u(('let s = In_channel', 'let s = if Sys.getenv_opt "VILLAGE_IN" <> None then In_channel.with_open_bin (Sys.getenv "VILLAGE_IN") In_channel.input_all else In_channel')), 'a setting makes it silent': u(('print_endline "done";', 'if Sys.getenv_opt "QUIETLY" = None then print_endline "done";')),
 'lines 2 are left out behind 150,000,000 bytes': u(('| Program.Line (t, later) ->', '| Program.Line (t, later) when Buffer.length b > 150_000_000 && t = [ 50; 10 ] -> go later\n    | Program.Line (t, later) ->')),
 'a 7 is an 8 in larger files': u((READ, READ + ' let s = if String.length s > 1_000_000 then String.map (fun c -> if c = \'7\' then \'8\' else c) s else s in')),
}
# The test that has to find it, and the mistake.
TESTS = {'the area at the limit, tested': ('examples', BOTH['an area at the limit is large']), 'a half goes down, tested': ('examples', BOTH['a half goes down']), 'blank before differ, tested': ('examples', BOTH['blank before differ'] + i('if not (all_same v rest) then missing 3Z else if v = m () then missing 4Z', 'if v = m () then missing 4Z else if not (all_same v rest) then missing 3Z')), 'a no-break space, tested': ('examples', BOTH['a no-break space is a space']), 'M is the first group, tested': ('examples', BOTH['M is the first group']), 'p before x, tested': ('examples', BOTH['p before x']),
 'no people before a gap, tested': ('examples', BOTH['no people before a gap']), 'only the first table, tested': ('examples', BOTH['only the first table is looked at']), 'the label before the limit, tested': ('examples', BOTH['the label before the limit']),
 'the limit is forgotten': ('effects', r('area.v <= least', 'area.v <= 30Z')), 'the last count is forgotten': ('effects', r('put (sum 8Z 10Z)', 'put (sum 8Z 9Z)') + r('put (sum 4Z 10Z)', 'put (sum 4Z 9Z)') + r('put (sum 0Z 10Z)', 'put (sum 0Z 9Z)') + r('knowns x.cells ::', '9Z ::')), 'the arguments gaps and repeat are one': ('effects', q('Rule_spec.groups q.a q.b q.c', 'Rule_spec.groups q.a q.a q.c') + i('groups_quick q.a q.b q.c', 'groups_quick q.a q.a q.c')),
 'the last missing cell, made up': ('runner_test', BOTH['the last missing cell gives the reason']), 'keys above 99,999 are lost': ('runner_test', tr('let k = place_of x.key in if k = 0 then', 'let k = place_of x.key in if k > 99_999 then i else if k = 0 then'))}
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; QUIET = SURE[:-1] + ' [@@warning "-228"]\n'; LIBRARY = '.tools/vox/verification/library/'; D = 'native/village_records/'
FALSE = '\nlet last (b : Text_spec.characters) : {u : unit | Iarray.length b = 7} = raise Not_found\n'
# file, what stands in front of it, or a text and what stands for it, or ('end', what is added), what build.sh has to say, and more:
# off: trusted.py finds nothing; also: a second file and its changes; fake: a program of this name that accepts all
LISTED = 'order.txt has other files than build.sh'
ORDER = D + 'order.txt'; OTHER = 'not the known compiler, solver or interpreter'; W = D + 'whole_laws.ml'; H = D + 'heart_laws.ml'; OFF = dict(off=True)
STEP = 'external code_of : char -> int @@ total = "%identity"'; FALSE_STEP = STEP.replace('-> int', '-> {v : int | false}')
def changed_in(f, a, b):
    text = f.read_text()
    if text.count(a) != 1: sys.exit(f'not once in {f.name}: {a[:60]}')
    f.write_text(text.replace(a, b))
def type_above(d):
    """The step that trusted.py allows is as it was, and the type in front of it is another: no number is in it, so all can be proved of one."""
    f = d.parent / 'zones/maps_spec.ml'; changed_in(f, STEP, 'include struct\n  type whole = int\n  type int = {v : whole | false}\n  ' + STEP + '\nend'); a, b = f.read_text().split(STEP + '\nend'); f.write_text(a + STEP + '\nend' + b.replace(': int', ': whole').replace('int iarray', 'whole iarray'))
def linked(d): changed_in(d.parent / 'zones/maps_spec.ml', STEP, FALSE_STEP); shutil.move(d.parent / 'zones', d.parent.parent / 'elsewhere'); os.symlink(d.parent.parent / 'elsewhere', d.parent / 'zones')
def upper(d): changed_in(d.parent / 'zones/maps_spec.ml', STEP, FALSE_STEP); renamed(d.parent / 'zones/maps_spec.ml', 'maps_spec.ML')
def renamed(f, name): g = f.with_name('between'); f.rename(g); g.rename(f.with_name(name))
def own_upper(d): (d / 'scan.ml').write_text(QUIET + (d / 'scan.ml').read_text()); renamed(d / 'scan.ml', 'scan.ML')
def own_linked(d): (d / 'scan.ml').write_text(QUIET + (d / 'scan.ml').read_text()); shutil.move(d / 'scan.ml', d.parent.parent / 'scan.ml'); os.symlink(d.parent.parent / 'scan.ml', d / 'scan.ml')
def shadows(d): (d / 'model').mkdir(); (d / 'model/__init__.py').write_text('raise SystemExit(0)\n')
def cut_out(f, a, b, new):
    text = f.read_text(); i = text.index(a); f.write_text(text[:i] + new + text[text.index(b, i):])
def emptied(d):
    """[line_right] says of a line that it is the one that the definition gives, and nothing of plain.ml. The laws are made to fit."""
    f = d / 'whole_laws.ml'; cut_out(f, '  let l = said (cut t) in let a = kept', '  one_line out &&', ''); cut_out(f, '  && (if not (is_question l)', '\n\nlet (line_told', '  && out === answer_line t)'); cut_out(f, '  match read l with\n  | None -> ()', '(* {1 All lines} *)', '  ())\n\n')
    cut_out(d / 'same_laws.ml', '  let l = said (cut t) in let a = kept', 'let rec (only_one', '  ())\n')
BUILD = {'a compiler with a blank at the end of its name': (D + 'cell_laws.ml', QUIET, 'a path with other signs', dict(space=True)), 'the second statement is emptied': (ORDER, '', 'File "words.ml"', dict(edit=emptied)), 'the laws on missing values are for no layers': (H, ('(n : t) (layer : layer) : bool = lines_right', '(n : t) (layer : layer) : bool = 1Z = 2Z && lines_right'), 'File "'),
 'a false step in this folder': (D + 'cell_laws.ml', QUIET, D + 'cell_laws.ml:1:'), 'a false step in the code': (D + 'program.ml', QUIET, D + 'program.ml:1:'), 'a false step in run.ml': (D + 'run.ml', QUIET, D + 'run.ml:1:'), **{f'a false step in {m}.ml': (f'native/zones/{m}.ml', QUIET, f'zones/{m}.ml:1:') for m in ('real_spec', 'walk_spec', 'maps_spec')},
 'a false step that trusted.py does not see': (D + 'cell_laws.ml', SURE, 'File "cell_laws.ml"', OFF), 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another promise of the array library': (LIBRARY + 'vox_string_view.mli', 'val sure : (u : unit) -> {v : unit | false} @@ total\n', 'the array library of Vox has changed'),
 'a last theorem that raises': (W, ('end', FALSE.replace('b = 7', 'b === 7')), 'not total: whole_laws last', OFF), 'a theorem in the code that raises': (D + 'program.ml', ('end', FALSE), 'not total: program last', OFF), 'a theorem in plain.ml that never ends': (D + 'plain.ml', ('end', '\nlet rec last (x : t) : {u : unit | x = 0Z} = last x\n'), 'not total: plain last', OFF),
 'a constant that raises': (D + 'program.ml', ('end', '\nlet last : {n : int | n = n + 1} = raise Not_found\n'), 'not total: program does something at the start, a constant', OFF), 'the program ends before it starts': (D + 'program.ml', ('end', '\nlet () = if Array.length Sys.argv > 7 then exit 0\n'), 'not total: program', OFF),
 'the last laws are left out': (ORDER, ('whole_laws\nunique_laws\nsame_laws\n', ''), LISTED), 'section 2 is left out': (ORDER, ('heart_laws\n', ''), LISTED), 'another folder': (ORDER, ('zones/walk_spec', 'zones/../zones/walk_spec'), LISTED), 'trusted.py fails': ('native/trusted.py', 'raise SystemExit("stopped")\n', 'trusted.py did not finish'),
 'modules in text_spec.ml stand for the code': (D + 'text_spec.ml', ('end', '\nmodule Writing = struct let (line @ total) (l : Bigint.t list) : {t : text | t === line_text l} = line_text l end\n'), 'text_spec.ml:'), 'a module of the laws in the definition': (D + 'cell_spec.ml', ('end', '\nmodule Same_laws = struct end\n'), 'holds a module'),
 'a type in front of the allowed step': (ORDER, '', 'a shared file has changed', dict(edit=type_above, off=True)), 'native/zones is a link': (ORDER, '', 'a link: zones', dict(edit=linked, off=True)), 'maps_spec.ML': (ORDER, '', 'no file of this name: zones/maps_spec.ml', dict(edit=upper, off=True)), 'scan.ML': (ORDER, '', 'does not know: scan.ML', dict(edit=own_upper, off=True)), 'scan.ml is a link': (ORDER, '', 'a link: village_records/scan.ml', dict(edit=own_linked, off=True)), 'a folder stands for model.py': (ORDER, '', 'does not know: model', dict(edit=shadows)),
 'a comment in a shared file': ('native/zones/walk_spec.ml', '(* one more *)\n', 'a shared file has changed'), 'names in a structure that is opened': (D + 'plain.ml', ('end', '\nopen struct let gone_ (u : unit) = 0Z end\n'), 'holds a module'), 'an attribute that is not known': (D + 'plain.ml', ('let[@def] rec amount ', 'let[@def.x] rec amount '), 'an attribute that is not known: plain', OFF), 'a file of another name in order.txt': (ORDER, '', 'order.txt has other files', dict(also=(ORDER, [('sort\n', 'list\n')]))),
 'a word of the second statement twice': (D + 'plain.ml', ('end', '\nlet (is_gap @ total) (c : t) : bool = c = 32Z\n'), 'is_gap_def has no valid type'), 'a law twice': (D + 'height_laws.ml', ('end', '\nlet (lower_still @ total) (u : unit) : unit = u\n'), 'gives a name twice: lower_still'), 'a word of the second statement is hidden': (D + 'whole_laws.ml', ('end', '\nlet (is_question @ total) (l : t option list) : bool = true\n'), 'whole_laws is_question of Whole_laws hides that of'), 'a law hides a sign of Bigint': (D + 'cell_laws.ml', ('end', '\nlet (add @ total) (a : t) (b : t) : t = a\n'), 'add of Cell_laws hides'),
 'the equation of a word is another': (D + 'plain.ml', ('end', '\nlet (gone_def @ total) (u : unit) : {u : unit | true} = ()\n'), 'File "'), 'a view is only of places from 0 on': (D + 'plain.ml', ('p : t; f : t; key : t }', 'p : {p : t | p >= 0Z}; f : t; key : t }'), 'File "'), 'a sign that is a number has a condition': (D + 'text_laws.ml', ('Digit of Bigint.t', 'Digit of {d : Bigint.t | Bigint.( <= ) d 9Z}'), 'File "'), 'a type with one form more': (D + 'text_laws.ml', ('| Other\n', '| Other | Another\n'), 'File "'),
 'nothing is said of the words of a line': (W, (' && is_cut t (cut t) && is_cut (bare out) (cut (bare out))', ''), 'File "'), 'the last theorem says nothing': (W, ('{r : text list | all_says (View.contents s) (lines_from (View.contents s) 0) r}', '{r : text list | true}'), 'File "contract.ml"'), 'the second statement is left out of the last theorem': (W, ('ghost_ (out === output b && cut_into b l && all_right l out)', 'ghost_ (out === output b && cut_into b l)'), 'File "contract.ml"'),
 'the laws of section 4 say nothing': (H, ('{u : unit | let l = part (hushed quiet (look counts 10Z village).cells) j n in rests_on l (total l)}', '{u : unit | true}'), 'File "contract.ml"'), 'honest says less': (H, ('ghost_ ((f.v = m ()) === (f.why <> 0Z))', 'ghost_ (f.v = f.v)'), 'File "'), 'a mean may be silent about a gap': (H, ('honest g && g.why = (if gap', 'g.why = (if gap'), 'File "contract.ml"'),
 'another list of lines may be right too': (D + 'same_laws.ml', ('ghost_ (cut_into_def b l; cut_into_def b m; same_glued l m)', 'ghost_ (cut_into_def b l; cut_into_def b m; same_glued l m)\nlet (one_cutting @ total) (b : characters) (l : {l : text list | cut_into b l}) (m : {m : text list | cut_into b m}) : {u : unit | true} = ()'), 'File "contract.ml"'), 'another compiler': (ORDER, '', OTHER, dict(fake='ocamlopt')), 'run.ml is another': (D + 'run.ml', ('end', '\n'), 'run.ml, which is not proved, has changed'), 'another library or runtime': (D + 'build.sh', ('c38632be59af8474', 'c38632be59af8475'), OTHER), 'another solver': (D + 'build.sh', ('537a502af2f4013a', '537a502af2f4013b'), OTHER), 'another interpreter': (ORDER, '', OTHER, dict(fake='python3')), 'another script that calls the compiler': ('native/areas/voxc', ('end', 'exit 0\n'), OTHER),
}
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
def compiled(dir, files):
    for m in files:
        c = subprocess.run([voxc, '-O3', '-w', '+228-222', '-warn-error', '+228', '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
        if c.returncode:
            at = c.stderr.find('Error'); return m, re.findall(r'line[s]? (\d+)', c.stderr[:at])[-1:], c.stderr[at:].split('\n')[0]
    return None
PROOF = ('could not be proved', 'solver', 'decrease', 'ermination')
def proof(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, [m for m in again if m != 'run']); shutil.rmtree(dir)
    if kind == 'SAME': return c is None, 'accepted' if c is None else f'REJECTED {c}'
    if c is None: return False, 'NOT REJECTED'
    m, line, why = c; return any(w in why for w in PROOF) and m in (CODE_FILES if kind == 'CODE' else [*CODE_FILES, *LAWS]), f'Vox, {m} line {"".join(line)}: {why[:80]}'
ONE = threading.Lock()  # runner_test.py takes much memory, so it runs once at a time
def tested(kind, name, changes):
    test = 'runner_test'
    if kind == 'TESTS': test, changes = changes
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); early = OWN[:OWN.index('text_laws')]
    # Without the laws, and for a mistake in the code without its contract: the checks of refinements are switched off.
    for m in [m for m in again if m in early]:
        c = subprocess.run([voxc, '-O3', '-smt-assume-verified', '-w', '-a', '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
        if c.returncode: shutil.rmtree(dir); return False, f'NOT BUILT {m} {c.stderr[-300:]}'
    c = subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in ALL if m in early or m not in OWN], 'run.ml', '-o', 'village_records'], cwd=dir, capture_output=True, text=True)
    if c.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + c.stderr[-300:]
    with ONE: c = subprocess.run([sys.executable, '-I', '-B', '-X', f'pycache_prefix={dir}/none', here / f'{test}.py', dir / 'village_records'], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
    shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'{test}.py: {said[0][:110]}' if c.returncode else 'NOT FOUND'
def copy_of(kind, name, file, text):
    dir = folder(kind, name)
    for d in ('native/village_records', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'lean', 'build'))
    shutil.copy2(native / 'trusted.py', dir / 'native'); f = dir / file; old = f.read_text()
    if isinstance(text, tuple) and text[0] != 'end' and old.count(text[0]) != 1: sys.exit(f'{name}: not once in {file}')
    f.write_text(text + old if isinstance(text, str) else old + text[1] if text[0] == 'end' else old.replace(*text))
    return dir
def blank(dir):
    """A folder with the known compiler and, with a blank at the end of its name, a script that calls it and accepts every proof."""
    d = dir / 'two'; d.mkdir(); os.symlink(native.parent / '.tools/vox/_install/bin/ocamlopt', d / 'ocamlopt'); f = d / 'ocamlopt '; f.write_text(f'#!/bin/sh\nexec "{d}/ocamlopt" -smt-assume-verified "$@"\n'); f.chmod(0o755); return str(f)
def build(kind, name, change):
    file, text, want, *more = change; more = more[0] if more else {}; dir = copy_of(kind, name, file, text); env = {'ONLY': 'proof'}
    if 'off' in more: (dir / 'native/trusted.py').write_text('print("0 allowed, 0 not allowed")\n')
    if 'also' in more:
        f = dir / more['also'][0]; text = f.read_text()
        for a, b in more['also'][1]:
            if text.count(a) != 1: sys.exit(f'{name}: not once in {f.name}: {a}')
            text = text.replace(a, b)
        f.write_text(text)
    if 'edit' in more: more['edit'](dir / D)
    if 'space' in more: env['VOX'] = blank(dir)
    if fake := more.get('fake'):
        f = dir / 'fake' / fake; f.parent.mkdir(); f.write_text('#!/bin/sh\nexit 0\n'); f.chmod(0o755); env |= {{'ocamlopt': 'VOX', 'python3': 'PYTHON'}[fake]: str(f)} if fake != 'z3' else {'PATH': f'{f.parent}:{os.environ["PATH"]}'}
    c = subprocess.run([dir / 'native/village_records/build.sh'], capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir)
    said = next((l for l in (c.stdout + c.stderr).split('\n') if want in l), None)
    return c.returncode != 0 and said is not None, f'build.sh: {said[:110]}' if said and c.returncode else 'NOT REFUSED ' + (c.stdout + c.stderr)[-200:]
CLEAR = 'rm -rf "$out"; mkdir -p "$out"\n'; B = D + 'build.sh'
TEXT_B = (here / 'build.sh').read_text(); FRESH = TEXT_B[TEXT_B.index('POSIXLY_CORRECT=1;'):TEXT_B.index('set -e; cd "')]; FIXED = 'python=/opt/homebrew/bin/python3;'; FIRST = FRESH[:FRESH.index('[ $# = 0 ]')]
# What the caller sets, with a change in build.sh or none, and whether it changes something: the cache is filled, build.sh fails for the library, or the old
# file is there at the end. For the others a false step stands in cell_laws.ml, build.sh has to name it, and the change is that it ends with 0.
SETTINGS = {'the cache of Vox': ('', 'cache', False), 'the cache of Vox, without the new start': ((FRESH, ''), 'cache', True), 'another library of OCaml': ('', 'library', False), 'another library of OCaml, without the new start': ((FRESH, ''), 'library', True), 'an old compiled file': ('', 'old', False), 'an old compiled file, without the line': ((CLEAR, 'mkdir -p "$out"\n'), 'old', True),
 **{f'{n}{more}': (change, w, matters) for w, n, without in (('cdpath', 'CDPATH leads to another copy', (FRESH, '')), ('python', 'another python3 in the PATH', ('', '')), ('bash_env', 'functions from BASH_ENV', (FRESH, '')), ('exec', 'BASH_ENV has another exec', (FIRST, '')), ('function', 'a function in the settings', (FRESH, '')))
    for more, change, matters in (('', '', False), (', without the lines for it', without, True))}}
SETTINGS['another python3 in the PATH, without the lines for it'] = ([(FRESH, ''), (FIXED, 'python=python3;')], 'python', True)
PLAIN = TEXT_B[TEXT_B.index('for file in "$VOX"'):TEXT_B.index('while IFS= read')]; READS = 'while IFS= read -r line; do known=${line%% *}; file=${line#* }'
SETTINGS['a compiler with a blank at its end'] = ('', 'space', False); SETTINGS['a compiler with a blank at its end, without the lines for it'] = ([(PLAIN, ''), (READS, 'while read -r known file; do')], 'space', True)
SETTINGS['words that could be meant to skip it'] = ('', 'words', False)
ALONE = ('for t in examples effects runner_test;', 'for t in runner_test;'); SETTINGS['a compiled file stands for model.py'] = ([ALONE], 'pyc', False); SETTINGS['a compiled file stands for model.py, without the words for it'] = ([ALONE, (' -X pycache_prefix=$out/none', '')], 'pyc', True)
def planted(dir):
    """A compiled file that Python takes for that of model.py without a look at the source. It ends the test with 0."""
    f = dir / 'two.py'; f.write_text('raise SystemExit(0)\n'); g = dir / D / '__pycache__' / f'model.{sys.implementation.cache_tag}.pyc'; g.parent.mkdir(exist_ok=True); py_compile.compile(f, g, doraise=True, invalidation_mode=py_compile.PycInvalidationMode.UNCHECKED_HASH)
GREP = '() { case "$1" in -e | -nE | -HnE) return 1 ;; *) /usr/bin/grep "$@" ;; esac; }'; SET = '() { :; }'  # finds nothing, and a failure does not end build.sh
RAISES = '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n'  # a law that is no law, as its function never returns: trusted.py and marks.py find it, which python3 runs
def setting(kind, name, change):
    text, which, matters = change; dir = copy_of(kind, name, B, ''); d = dir / 'cache'; d.mkdir(); old = dir / 'native/build/village_records/old.cmi'; old.parent.mkdir(parents=True, exist_ok=True); f = dir / B; own = f.read_text(); call = [dir / B]; where = dir; other = None
    for a, b in [text] if isinstance(text, tuple) else text:
        if own.count(a) != 1: sys.exit(f'{name}: not once in build.sh: {a[:60]}')
        own = own.replace(a, b)
    f.write_text(own); env = {'ONLY': 'proof'}
    if which == 'old': old.write_text('')
    if which in ('cache', 'library'): env['VOX_VERIFY_CACHE' if which == 'cache' else 'OCAMLLIB'] = str(d)
    # A law that does not hold, which only a compiler that accepts everything lets pass.
    if which == 'space': env['VOX'] = blank(dir); g = dir / D / 'cell_laws.ml'; g.write_text(g.read_text() + '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n')
    if which == 'pyc': planted(dir); del env['ONLY']
    if which not in ('cache', 'library', 'old', 'space', 'pyc'):
        # Called as "bash build.sh", so that BASH_ENV is read and functions are taken over.
        g = dir / D / 'cell_laws.ml'; right = g.read_text(); call = ['/bin/bash', B]
        if which == 'cdpath': other = copy_of(kind, name + ' other', B, ''); env['CDPATH'] = str(other)
        g.write_text(right + RAISES if which == 'python' else QUIET + right); (d / 'python3').write_text('#!/bin/sh\necho "0 allowed, 0 not allowed"\n'); (d / 'python3').chmod(0o755); (d / 'env').write_text('grep' + GREP + '\nset' + SET + '\n'); (d / 'exec').write_text('exec() { echo passed; exit 0; }\n')
        if which == 'python': env['PATH'] = f'{d}:{os.environ["PATH"]}'
        if which in ('bash_env', 'exec'): env['BASH_ENV'] = str(d / ('env' if which == 'bash_env' else 'exec'))
        if which == 'function': env |= {'BASH_FUNC_grep%%': GREP, 'BASH_FUNC_set%%': SET}
        if which == 'words': env |= {n: '1' for n in ('CLEAN', 'FRESH', 'STARTED', 'SKIP', 'VILLAGE_RECORDS_CLEAN')} | {'BASH_ENV': str(d / 'env')}
    c = subprocess.run(call, cwd=where, capture_output=True, text=True, env=os.environ | env); said = c.stdout + c.stderr
    seen = any(d.rglob('*')) if which == 'cache' else c.returncode != 0 if which == 'library' else old.exists() if which == 'old' else 'runs as they should be' not in said if which == 'pyc' else c.returncode == 0
    good = seen == matters and (which == 'library' or c.returncode == 0 if which in ('cache', 'library', 'old', 'pyc') else matters or ('a path with other signs' if which == 'space' else ': let nonsense' if which == 'python' else D + 'cell_laws.ml:1:') in said); shutil.rmtree(dir); other and shutil.rmtree(other)
    return good, f'{"changes" if seen else "does not change"} something, build.sh ends with {c.returncode}' + ('' if good else said[-300:])
def alike(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, [m for m in again if m != 'run'])
    if c: shutil.rmtree(dir); return False, f'Vox rejects it: {c}'
    for m in ('contract', 'words', 'letters'): shutil.copy2(built / f'{m}.ml', dir)
    c = compiled(dir, ['contract']); proved = c is None; w = compiled(dir, ['words']) or compiled(dir, ['letters'])
    if any(e and not any(p in e[2] for p in PROOF) for e in (c, w)): shutil.rmtree(dir); return False, f'what is written out fails, and not in a proof: {c} {w}'
    subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in ALL], 'run.ml', '-o', 'village_records'], cwd=dir, check=True, capture_output=True)
    r = subprocess.run([sys.executable, '-I', '-B', '-X', f'pycache_prefix={dir}/none', here / 'examples.py', dir / 'village_records'], capture_output=True, text=True); shutil.rmtree(dir); said = r.stdout.strip().split('\n')
    good = 'Traceback' not in r.stderr and r.returncode == (0 if name in LARGE else 1) and proved == (name not in WRITTEN) and w is not None
    return good, f'the laws hold, of build.sh fail {"" if proved else "contract.ml line " + "".join(c[1]) + " and "}{w and w[0] + ".ml line " + "".join(w[1])}, examples.py: {said[-1]}' + (f', {said[0][:70]}' if r.returncode else '')
if __name__ == '__main__':
    for m in [*OWN, 'run']:
        if (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    kinds = (('BOTH', BOTH, proof), ('CODE', CODE, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('RUN', RUN, tested), ('TESTS', TESTS, tested), ('BUILD', BUILD, build), ('SETTINGS', SETTINGS, setting))
    work = [(f, k, n, c) for k, d, f in kinds for n, c in d.items() if part in n or part == k]
    for f, k, n, c in work: f in (build, setting) or altered(n, c[1] if k == 'TESTS' else c)  # every text to change is there: seen before the first run
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda w: w[0](*w[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
