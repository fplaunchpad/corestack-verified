"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code but for the tree, the index, the scan, the writing and the program. The code has to pass, or to fail in a
proof, and if it passes one of the files of laws has to fail in a proof, not in a type.
CODE: in the code alone. A proof has to fail there.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, plain.ml or [line_right], which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement, and in laws that say the same words. All files of laws pass. What build.sh writes out of the second
statement, words.ml or letters.ml, has to fail in a proof, and for those in WRITTEN the limits in contract.ml too. examples.py has to find it as well,
but for one in LARGE, as the question that shows it takes more than 3 GB.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
TESTS: in the definition, and the program is built without the laws. The test that is named has to find it.
BUILD: a step on trust, a law that is not total or says less, a file that is left out, another compiler or solver, or a failing trusted.py, in a
copy of the folders. build.sh has to end with an error that names it. For some, trusted.py is switched off, as it may refuse the same.
SETTINGS: a setting of the caller or an old file that could change the answer does not when build.sh is as it is, and does without its lines for it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. That a proof fails does not show that the
law is false."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/village_indicators'; voxc = native / 'areas/voxc'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CODE_FILES = ['tree', 'sort', 'index', 'scan', 'writing', 'program']; LAWS = OWN[OWN.index('text_laws'):]; LAWS.remove('plain')
def of(file): return lambda a, b: [(file, a, b)]
c, r, q, t, s, p, i, tr, so, wr, w, l, x = map(of, ('cell_spec', 'rule_spec', 'question_spec', 'text_spec', 'scan', 'program', 'index', 'tree', 'sort', 'writing', 'whole_laws', 'plain', 'text_laws'))
BOTH = {
 # sections 1 and 2
 'a half goes down': c('(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)'), 'no layer is no line': c('Absent -> missing 1Z', 'Absent -> missing 2Z'), 'no line is 0': c('[] -> missing 2Z', '[] -> { value = Num 0Z; why = 0Z }'), 'lines that differ, the first counts': c('if not (all_same v rest) then missing 3Z else ', ''), 'only the next line is compared': c('same_value v w && all_same v rest', 'same_value v w'),
 'blank before differ': c('if not (all_same v rest) then missing 3Z else (match v with Blank -> missing 4Z | Num _ | Entries _ ->', '(match v with Blank -> missing 4Z | Num _ | Entries _ -> if not (all_same v rest) then missing 3Z else'), 'a blank is 0': c('Blank -> missing 4Z | Num _', 'Blank -> { value = Num 0Z; why = 0Z } | Num _'), 'M is the same as a known value': c('Blank, Blank -> true', 'Blank, _ -> true'), 'lists of one length are the same': c('v = w && same_list a b', 'same_list a b'),
 'the last missing cell gives the reason': c('if c.why <> 0Z then c.why else first_missing rest', 'if first_missing rest <> 0Z then first_missing rest else c.why'), 'a missing figure is 0': c('{ v = m (); reason }', '{ v = 0Z; reason }'), 'no answer before a missing cell': c('if why <> 0Z then why else if answer then 0Z else 5Z', 'if not answer then 5Z else why'), 'no answer has reason 4': c('else if answer then 0Z else 5Z', 'else if answer then 0Z else 4Z'),
 'a missing place counts': c('one_if (why = 0Z) + knowns rest', '1Z + knowns rest'), 'strict and skip exchanged': c('else if gaps = 1Z then', 'else if gaps = 0Z then'), 'no place has no reason': c('if length l = 0Z then 5Z else if', 'if'), 'skip without a known one': c('(if knowns l = 0Z then first_reason l else 0Z)', '0Z'), 'the last missing place gives the reason': c('if why <> 0Z then why else first_reason rest', 'if first_reason rest <> 0Z then first_reason rest else why'),
 # section 3
 '0 is a village': r('if v < 1Z then villages rest', 'if v < 0Z then villages rest'), 'a village counts as often as it stands': r('v :: without v (villages rest)', 'v :: villages rest'), 'only the next one is taken out': r('if w = v then without v rest', 'if w = v then rest'), 'all and any exchanged': r('if of_ = 1Z then smaller', 'if of_ = 0Z then smaller'), 'the cash machine is forgotten': r('figure [ a; b; c ]', 'figure [ a; b ]'), 'b before a': r('figure [ a; b; c ]', 'figure [ b; a; c ]'),
 'the bank is the cooperative': r('let o = cell layer v 3Z', 'let o = cell layer v 2Z'), 'large animals count twice': r('3Z * num l + num s', '2Z * num l + num s'), 'small animals before large ones': r('figure [ l; s ]', 'figure [ s; l ]'), 'the weight for the small ones': r('3Z * num l + num s', 'num l + 3Z * num s'), 'the smallest village': r('None -> f.v | Some v -> larger f.v v', 'None -> f.v | Some v -> smaller f.v v'), 'a missing village is 0': r('if f.reason <> 0Z then later else', 'if f.reason = 9Z then later else'),
 'the villages before the list': r("if list.why <> 0Z then counted (none list.why) 0Z 0Z rest\n", "if list.why = 1Z then counted (none list.why) 0Z 0Z rest\n"), 'first and largest exchanged': r('else if over = 1Z then', 'else if over = 0Z then'), 'k and n exchanged': r('f.v :: f.reason :: k :: n', 'f.v :: f.reason :: n :: k'), 'k is n with first': r('counted f (one_if (f.reason = 0Z)) (length r)', 'counted f (length r) (length r)'), 'k counts all with first': r('counted f (one_if (f.reason = 0Z)) (length r)', 'counted f (knowns r) (length r)'), 'no village has reason 2': r('match l with [] -> counted (none 5Z)', 'match l with [] -> counted (none 2Z)'), 'groups and animals exchanged': q('(figure 3Z animals (figure 4Z people rest))', '(figure 4Z people (figure 3Z animals rest))'), 'the watersheds in the other order': q('watershed of_ over gaps (cell lists w 0Z)', 'watershed of_ over gaps (cell lists 1Z 0Z)'),
 # section 4
 'a line that is not full counts': r('if is_full x then x :: full rest else full rest', 'x :: full rest'), 'blank lines are a layer': r('| _ -> some_full l)', '| _ -> true)'), 'an empty layer is absent': r('(match l with [] -> true |', '(match l with [] -> false |'), 'an absent layer has 0': r('match layer with Absent -> false | Lines l -> (match', 'match layer with Absent -> true | Lines l -> (match'), 'absent has reason 2': r('unless (if there then 0Z else 1Z) v', 'unless (if there then 0Z else 2Z) v'), 'sectors outside the tehsil count': r('(sectors there (inside w l) 1Z s)', '(sectors there l 1Z s)'), 'a layer full outside is absent': r('let there = is_there layer in', 'let there = is_there (match layer with Absent -> Absent | Lines k -> (match k with [] -> layer | _ -> Lines (inside w k))) in'),
 'the flag from 2 on': r('one_if (1Z <= n)', 'one_if (2Z <= n)'), 'the flag is the number': r('put (feature there (one_if (1Z <= n)))', 'put (feature there n)'), 'the last sector is forgotten': r('if s < i then put', 'if s <= i then put'), 'lines without a sector are forgotten': r('put (feature there (with_sector l Blank)) []', 'put (feature there 0Z) []'), 'watershed W is forgotten': r('x.key <= w then x :: inside', 'x.key < w then x :: inside'),
 # section 5
 'lo before hi': r('figure_if [ x.hi; x.lo ]', 'figure_if [ x.lo; x.hi ]'), 'relief below 0': r('(num x.lo <= num x.hi)', 'true'), 'relief of 0 has no answer': r('(num x.lo <= num x.hi)', '(num x.lo < num x.hi)'), 'relief needs a mean': r('figure_if [ x.hi; x.lo ]', 'figure_if [ x.hi; x.lo; x.mean ]'), 'the area before the mean': r('[ x.mean; x.area ] else', '[ x.area; x.mean ] else'), 'equal and area exchanged': r('if weigh = 1Z then num x.area', 'if weigh = 0Z then num x.area'), 'the area is asked for with equal': r('else [ x.mean ])', 'else [ x.mean; x.area ])'),
 'the area of a missing height counts': r('(if why_spot weigh x = 0Z then weight weigh x else 0Z) + weights', 'weight weigh x + weights'), 'areas of 0 before the places': r('if why <> 0Z then why else if weights weigh l = 0Z then 5Z else 0Z', 'if weights weigh l = 0Z then 5Z else why'), 'areas of 0 have a mean': r('else if weights weigh l = 0Z then 5Z else 0Z', 'else 0Z'), 'the mean before the own height': r('if x.mean.why <> 0Z then x.mean.why else why)', 'if why <> 0Z then why else x.mean.why)'), 'against the rounded mean': r('nearest (num x.mean * d - b) d', '(num x.mean - nearest b d)'), 'turned round': r('num x.mean * d - b', 'b - num x.mean * d'), 'the tehsil without its last watershed': q('(spots h.heights h.areas 1Z h.w)', '(spots h.heights h.areas 1Z (h.w - 1Z))'),
 # section 6
 'a panchayat of 0 is known': r('1Z <= x.key && 1Z <= g', '1Z <= x.key && 0Z <= g'), 'village 0 is known': r('1Z <= x.key && 1Z <= g', '0Z <= x.key && 1Z <= g'), 'M alone is counted': r('one_if (v < 1Z)', 'one_if (v = m ())'), 'ours of 0 is a village': r('if 1Z <= v then v :: numbered', 'if 0Z <= v then v :: numbered'), 'added from every panchayat': r('not (is_in p.village ours) && is_in p.gp gps', 'not (is_in p.village ours)'), 'ours are added too': r('not (is_in p.village ours) && is_in p.gp gps', 'is_in p.gp gps'), 'those with a blank panchayat are not left': q('panchayats p.ours p.source', 'panchayats (numbered p.ours) p.source'), 'a village without a panchayat has 0': r('{ village = v; gp = m () }', '{ village = v; gp = 0Z }'),
 'M first': r('if s.at.gp = m () then true else if r.at.gp = m () then false', 'if s.at.gp = m () then false else if r.at.gp = m () then true'), 'by the village first': r('r.at.gp < s.at.gp\n', 'r.at.village < s.at.village\n'), 'a pair may come twice': r('if same_row r x then l else', ''), 'two of the same panchayat are two': r('h <> g || some_unlike g rest', 'true'), 'a village is counted twice': r('not (is_in v rest) && has_two', 'has_two'), 'the kinds exchanged': r('rows 1Z one (rows 2Z', 'rows 2Z one (rows 1Z'), 'the villages of step 3 are left out': r('(rows 3Z (left_out (villages_in one) ours) [])', '[]'),
 # refusals and reading
 'W up to 100,001 in section 3': q('100_000Z < v.w', '100_001Z < v.w'), 'W of 0 is Argument in section 4': q('from_to 0Z f.s 1_000Z &&', 'from_to 0Z f.s 1_000Z && 1Z <= f.w &&'), 'S up to 1,001': q('from_to 0Z f.s 1_000Z', 'from_to 0Z f.s 1_001Z'), '1,001 villages': q('length l <= 1_000Z', 'length l <= 1_001Z'), 'the animals have no limit of lines': q(' && layer_small v.animals', ''), 'areas are looked at with equal': q('(h.weigh = 0Z || layer_right Areas h.areas)', 'layer_right Areas h.areas'), 'areas are never looked at': q('(h.weigh = 0Z || layer_right Areas h.areas)', 'true'), 'range before size': q('h.w 100_000Z && layer_small h.heights && (h.weigh = 0Z || layer_small h.areas)) then 12Z\n    else if not (layer_right Height h.heights && (h.weigh = 0Z || layer_right Areas h.areas)) then 13Z', 'h.w 100_000Z && layer_small h.heights && (h.weigh = 0Z || layer_small h.areas)) then 13Z\n    else if not (layer_right Height h.heights && (h.weigh = 0Z || layer_right Areas h.areas)) then 12Z'),
 'gaps is not looked at': q('zero_or_one v.over && zero_or_one v.gaps', 'zero_or_one v.over'), 'full may be blank': q('Kinds _ -> j <> 0Z', 'Kinds _ -> true'), 'a sector of 0': q('else from_to 1Z v s', 'else from_to 0Z v s'), 'a share above 10,000': q('from_to 0Z v 10_000Z', 'from_to 0Z v 10_001Z'), 'heights from 0 on': q('from_to (-1_000_000Z) v 10_000_000Z', 'from_to 0Z v 10_000_000Z'), 'a key of 0': q('1Z <= x.key', '0Z <= x.key'), 'only the first field is held to its range': q('value_right sort j v && values_right sort (j + 1Z) rest', 'value_right sort j v'), 'a word in the source is M': q('if p.odd || not (none_odd p.source)', 'if p.odd'),
 'words behind the end': q('Layer (x, []) -> Some x', 'Layer (x, _) -> Some x'), 'no watershed is a question': q('if q < 1Z then None', 'if q < 0Z then None'), 'a list of -1 is empty': q('else if n < 0Z then No_line', 'else if n < -1Z then No_line'), 'a digit less': t('Bigint.of_int (c - 48)', 'Bigint.of_int (c - 47)'), 'numbers without a blank between': t('written v (32 :: line_text later)', 'written v (line_text later)'),
}
CODE = {
 'digits with a wrong scale': s('Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) n) v, Bigint.mul 10Z n)', 'Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) n) v, n)'), 'a form feed is a blank': s('if c = 32 || c = 9 || c = 13 then', 'if c = 32 || c = 9 || c = 13 || c = 12 then'), 'a minus is lost': s('Minus (Bigint.sub 0Z v)', 'Minus v'), 'a wrong word is passed over': s('| Wrong -> None :: l', '| Wrong -> l'), 'the last line is lost': p('else Line (t, { from = e })', 'else Done'), 'a line is given twice': p('Line (t, { from = e + 1 })', 'Line (t, { from = i })'),
 'the tree keeps one line of a key': tr('Fork (l, x :: here, r)', 'Fork (l, [ x ], r)'), 'even keys to the right': tr('else if is_even key then Fork (add l (half key) x, here, r) else Fork (l, here, add r (half key) x)', 'else if is_even key then Fork (l, here, add r (half key) x) else Fork (add l (half key) x, here, r)'), 'large keys are lost': tr('large = x :: i.large }', 'large = i.large }'), 'all large keys are one': tr('if k = 0 then those key i.large', 'if k = 0 then i.large'),
 'an absent layer is empty': i('match i with Without -> Absent', 'match i with Without -> Lines []'), 'people from the distances': i('of_villages_quick 4Z of_ (ghost_ people) p l', 'of_villages_quick 4Z of_ (ghost_ distances) d l'), 'the heights of the next one': i('let x = spot (few h v) (few a v) v in x', 'let x = spot (few h v) (few a v) (v + 1Z) in x'), 'the sectors of all lines': i('(index (by_sector here))', '(index (by_sector l))'), 'small numbers without their last digit': wr('if n < 10 then 48 + r :: rest', 'if n < 10 then rest'), 'a written line without blanks': wr('number v (32 :: line later)', 'number v (line later)'),
}
SAME = {'a blank in another order': t('c = 32 || c = 9 || c = 13', 'c = 13 || c = 32 || c = 9'), 'a key of 1 or more is above 0': q('1Z <= x.key', '0Z < x.key'), 'the animals in another order': r('3Z * num l + num s', 'num s + num l * 3Z'), 'a hi that is not below lo': r('(num x.lo <= num x.hi)', '(not (num x.hi < num x.lo))'), 'the reasons of a size, the lines first': q('100_000Z < v.w || not (layer_small v.lists &&', 'not (layer_small v.lists) || 100_000Z < v.w || not (layer_small v.lists &&')}
LOOSE = {
 'the quotient has no upper limit': l(' && 2Z * (r * q) <= 2Z * p + q\n', '\n'), 'a half goes up or down': l('2Z * p - q < 2Z * (r * q)', '2Z * p - q <= 2Z * (r * q)'), 'a missing figure may have any value': l('(if reason = 0Z then v else gone ())\n', '(if reason = 0Z then v else out a o)\n'), 'a missing quotient may have any value': l('then is_nearest p q (out a o) else out a o = gone ())', 'then is_nearest p q (out a o) else true)'),
 'a larger village may be there': l(' && not (some_above what is_any y (out a o) i stop)', ''), 'the largest need not be of a village': l('some_has what is_any y (out a o) i stop && not', 'not'), 'k is not said with largest': l('out a (o + 2Z) = k && out a (o + 3Z) = n)\n', 'out a (o + 3Z) = n)\n'), 'n is not said with largest': l('out a (o + 2Z) = k && out a (o + 3Z) = n)\n', 'out a (o + 2Z) = k)\n'), 'k is not said with first': l(' && out a (o + 2Z) = (if village_why what z = 0Z then 1Z else 0Z)', ''), 'k is not said without a list': l('out a (o + 1Z) = why x 0Z && out a (o + 2Z) = 0Z', 'out a (o + 1Z) = why x 0Z'), 'n is not said for an empty list': l('out a (o + 1Z) = 5Z && out a (o + 2Z) = 0Z && out a (o + 3Z) = 0Z', 'out a (o + 1Z) = 5Z && out a (o + 2Z) = 0Z'), 'the groups are not said': l(' && figure_says 4Z x g a (o + 12Z)', ''),
 'more numbers than watersheds': l('if lists_from l <= i then size a = o', 'if lists_from l <= i then o <= size a'), 'the flags are not said': l('is_figure a o (why_features l) (if n = 0Z then 0Z else 1Z) && ', ''), 'the lines without a sector are not said': l('then is_figure a o (why_features l) (n (gone ())) && size a = o + 2Z', 'then size a = o + 2Z'), 'numbers behind the sectors': l('(n (gone ())) && size a = o + 2Z', '(n (gone ())) && o + 2Z <= size a'), 'numbers behind the heights': l('if w < v then size a = o', 'if w < v then o <= size a'), 'n is not said for the tehsil': l(' && out a 4Z = w', ''), 'the relief is not said': l('is_figure a o (or_else (why x 1Z) (or_else (why x 0Z) (if hi < lo then 5Z else 0Z))) (hi - lo)\n    && ', ''),
 'rows need not be in order': l(' && in_order rows && source_is_in', ' && source_is_in'), 'a pair of the source may be missing': l(' && source_is_in l (source_from l) rows', ''), 'a village without a panchayat may be missing': l(' && ours_are_in l 2Z rows', ''), 'any row may be there': l('in_threes more && rows_right l rows', 'in_threes more'), 'numbers behind the rows': l('in_threes more && rows_right', 'rows_right'), 'how many are M is not said': l('missing = no_numbers l 2Z && ', ''), 'how many have two is not said': l('two = in_two l 2Z && ', ''),
 'any reason of a refusal that holds': l('wrong l why && none_holds l 11Z (why - 1Z)', 'wrong l why'), 'any number for no question': w('then a === [ 2Z ]', 'then size a = 1Z'), 'a list of lines may be any': x('ghost_ (no_feeds l && glued l === bytes b 0 (stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b))', 'ghost_ true'),
}
ALIKE = {
 'a form feed is a blank': t('c = 32 || c = 9 || c = 13', 'c = 32 || c = 9 || c = 13 || c = 12') + s('c = 32 || c = 9 || c = 13 then', 'c = 32 || c = 9 || c = 13 || c = 12 then') + x('32 | 9 | 13 -> Between', '32 | 9 | 13 | 12 -> Between'),
 'W of 100,001 in section 3': q('100_000Z < v.w', '100_001Z < v.w') + l('100_001Z <= v 4Z', '100_002Z <= v 4Z'), 'S of 1,001': q('from_to 0Z f.s 1_000Z', 'from_to 0Z f.s 1_001Z') + l('outside 0Z (v 1Z) 1_000Z', 'outside 0Z (v 1Z) 1_001Z') + [('refusal_laws', '1_000Z', '1_001Z', True)], 'lists of 1,001': q('length l <= 1_000Z', 'length l <= 1_001Z') + l('1_000Z < number_at l (p + 1Z)', '1_001Z < number_at l (p + 1Z)'), 'no limit for the lines of the animals': q(' && layer_small v.animals', '') + l(' || too_many l (animals_from l)', ''),
 'a distance of 10^8 + 1': q('from_to 0Z v 100_000_000Z', 'from_to 0Z v 100_000_001Z') + l('100_000_000Z', '100_000_001Z') + [(f, '100_000_000Z', '100_000_001Z', True) for f in ('row_laws', 'refusal_laws')], 'heights to -1,000,001': q('from_to (-1_000_000Z) v', 'from_to (-1_000_001Z) v') + l('if which = 6Z then -1_000_000Z', 'if which = 6Z then -1_000_001Z') + [(f, '-1_000_000Z', '-1_000_001Z', True) for f in ('row_laws', 'refusal_laws', 'height_laws', 'heart_laws')] + [('height_laws', '(h + 1_000_000Z)', '(h + 1_000_001Z)'), ('heart_laws', '-11_000_000Z', '-11_000_001Z')], 'an area of 10^13 + 1': q('from_to 0Z v 10_000_000_000_000Z', 'from_to 0Z v 10_000_000_000_001Z') + l('10_000_000_000_000Z', '10_000_000_000_001Z') + [(f, '10_000_000_000_000Z', '10_000_000_000_001Z', True) for f in ('row_laws', 'refusal_laws')],
 'large animals weigh 4': r('3Z * num l', '4Z * num l') + l('b + a * 3Z', 'b + a * 4Z') + [('village_laws', '3Z * num a', '4Z * num a', True), ('heart_laws', '3Z * num l', '4Z * num l', True), ('heart_laws', '3Z * p + q', '4Z * p + q', True)], 'an empty layer is absent': r('(match l with [] -> true |', '(match l with [] -> false |') + l('else if 1Z <= number_at l 4Z && not (some_is_full', 'else if not (some_is_full') + [('feature_laws', '(match xs with [] -> () | _ :: r -> Refusal_laws.how_many_up r)\n', '(match xs with [] -> some_full_def [] | _ :: r -> Refusal_laws.how_many_up r)\n')],
 'more than 100,000 asked are no question': q('if q < 1Z then None', 'if q < 1Z || 100_000Z < q then None') + l('&& 1Z <= number_at l 5Z &&', '&& 1Z <= number_at l 5Z && number_at l 5Z <= 100_000Z &&') + [('place_laws', '|| n < 1Z then ()', '|| n < 1Z || 100_000Z < n then ()')],
 'a source of more than 1,000,000 lines is no question': q('if m < 0Z then None', 'if m < 0Z || 1_000_000Z < m then None') + l('0Z <= number_at l (source_from l - 1Z)\n', '0Z <= number_at l (source_from l - 1Z) && number_at l (source_from l - 1Z) <= 1_000_000Z\n'),
 'village 9999 is a mark for none': r('if v < 1Z then villages rest', 'if v < 1Z || v = 9999Z then villages rest') + [('plain', 'if number_at l i < 1Z || comes_again', 'if number_at l i < 1Z || number_at l i = 9999Z || comes_again'), ('plain', 'if number_at y.l i < 1Z ||', 'if number_at y.l i < 1Z || number_at y.l i = 9999Z ||'), ('plain', 'else if 1Z <= number_at l i then i', 'else if 1Z <= number_at l i && number_at l i <> 9999Z then i'), ('plain', '1Z <= number_at y.l i &&', '1Z <= number_at y.l i && number_at y.l i <> 9999Z &&', True), ('village_laws', '1Z <= v &&', '1Z <= v && v <> 9999Z &&', True), ('village_laws', '(1Z <= w && is_in w e)', '(1Z <= w && w <> 9999Z && is_in w e)'), ('unique_laws', '1Z <= number_at y.l i', '1Z <= number_at y.l i && number_at y.l i <> 9999Z', True), ('village_laws', '1Z <= w && (of_village', '1Z <= w && w <> 9999Z && (of_village'), ('village_laws', 'if v < 1Z then ()', 'if v < 1Z || v = 9999Z then ()', True)],
}
LARGE = {'no limit for the lines of the animals'}
WRITTEN = LARGE | {'W of 100,001 in section 3', 'S of 1,001', 'lists of 1,001', 'a distance of 10^8 + 1', 'heights to -1,000,001', 'an empty layer is absent', 'an area of 10^13 + 1'}
EACH = 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t'; READ = 'let s = In_channel.with_open_bin file In_channel.input_all in'; LINES = '\n      let b = lines s in'; OPEN = '\n      let ch = open_out_bin out in'; WRITE = 'Buffer.output_buffer ch b; close_out ch;'
u = lambda *l: [('run', a, b) for a, b in l]
RUN = {
 'IN named - is the standard input': u(('In_channel.with_open_bin file In_channel.input_all', '(if file = "-" then In_channel.input_all stdin else In_channel.with_open_bin file In_channel.input_all)')), 'IN is cut after 200,000,000 bytes': u((READ, READ + ' let s = if String.length s > 200_000_000 then String.sub s 0 200_000_000 else s in')), 'OUT is removed before it is written': u((OPEN, '\n      (if Sys.file_exists out then Sys.remove out);' + OPEN)),
 'a signal to stop ends it with 0': u(('  try Sys.with_async', '  Sys.Safe.set_signal Sys.sigterm (Sys.Signal_handle (Obj.magic_portable (fun _ -> exit 0)));\n  try Sys.with_async')), 'an interrupt ends it with 0': u(('  try Sys.with_async', '  Sys.Safe.set_signal Sys.sigint (Sys.Signal_handle (Obj.magic_portable (fun _ -> exit 0)));\n  try Sys.with_async')), 'a pipe that nobody reads ends it by a signal': u(('  Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;\n', '')),
 'only the first line': u((EACH + '; go later', EACH + '; ignore (later : Program.place)')), 'each line twice': u((EACH, EACH + '; ' + EACH)), 'the old output is not cut': u(('open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out')), 'the output is added to the old one': u(('open_out_bin out', 'open_out_gen [Open_append; Open_creat; Open_binary] 0o644 out')), 'a failure to close is hidden': u(('close_out ch;', 'close_out_noerr ch;')), 'the output is not closed': u((' close_out ch;', '')),
 'files that fail end with 0': u(('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0')), 'other words end with 0': u(('exit 1', 'exit 0')), 'nothing is printed': u(('print_endline "done"; ', '')), 'the standard output is not closed': u(('print_endline "done"; close_out stdout', 'print_string "done\\n"')), 'at most 64 KB are read': u((READ, 'let s = In_channel.with_open_bin file (fun c -> let b = Bytes.create 65536 in Bytes.sub_string b 0 (input c b 0 65536)) in')), 'IN is read by its length': u((READ, 'let s = In_channel.with_open_bin file (fun c -> really_input_string c (in_channel_length c)) in')), 'OUT is opened before IN is read': u((READ + LINES + OPEN, OPEN.strip() + '\n      ' + READ + LINES)),
 'a long line is cut': u((EACH, 'List.iteri (fun i v -> if i < 100 then Buffer.add_char b (Char.chr v)) t')), 'an answer is cut at 400 characters': u((EACH, 'List.iteri (fun i v -> if i < 400 then Buffer.add_char b (Char.chr v)) t')), 'OUT named - is the standard output': u((OPEN, '\n      let ch = if out = "-" then stdout else open_out_bin out in')), 'a reader that goes away is a success': u((WRITE, '(try ' + WRITE[:-1] + ' with Sys_error said when String.ends_with ~suffix:"roken pipe" said -> close_out_noerr ch);')), 'OUT is opened before its lines are there': u((LINES + OPEN, OPEN + LINES)), 'a line ends with CR LF': u((EACH, 'List.iter (fun v -> if v = 10 then Buffer.add_string b "\\r\\n" else Buffer.add_char b (Char.chr v)) t')), 'a byte order mark is passed over': u((READ, READ + ' let s = if String.starts_with ~prefix:"\\xef\\xbb\\xbf" s then String.sub s 3 (String.length s - 3) else s in')), 'done is said before the file is closed': u(('close_out ch;\n      print_endline "done"; close_out stdout', 'print_endline "done"; close_out ch; close_out stdout')),
 'the loop needs stack for each line': u(('| Program.Done -> ()', '| Program.Done -> 0'), (EACH + '; go later in\n  go (Program.first s)', EACH + '; 1 + go later in\n  ignore (go (Program.first s) : int)')), 'a full stack ends with 2': u(('Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match')), 'a full stack ends with 0': u(('| _ -> Printexc.to_string why); close_out_noerr stdout; exit 3', '| _ -> Printexc.to_string why); close_out_noerr stdout; exit (match why with Sys_error _ -> 3 | _ -> 0)')), 'the message of a failure may raise': u(('with why -> say (', 'with why -> prerr_endline (')), 'the message for other words may raise': u(('say "village_indicators IN OUT"', 'prerr_endline "village_indicators IN OUT"')), 'the message is tried again at the end': u(('with _ -> close_out_noerr stderr', 'with _ -> ()')),
 'large files are cut': u((READ, READ + ' let s = if String.length s > 50_000_000 then String.sub s 0 50_000_000 else s in')), 'OUT can be read by its owner only': u(('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] 0o600 out')), 'OUT is another file with its name': u((OPEN, OPEN.replace('open_out_bin out', 'open_out_bin (if Sys.file_exists out && Sys.is_regular_file out then out ^ ".part" else out)')), (WRITE, WRITE + ' (if Sys.file_exists (out ^ ".part") then Sys.rename (out ^ ".part") out);')),
 'lines are written from 100,000,000 characters on': u(('let lines s =', 'let lines out s ='), (EACH, EACH + '; if Buffer.length b > 100_000_000 then (let ch = open_out_bin out in Buffer.output_buffer ch b; close_out ch; Buffer.clear b)'), ('lines s in', 'lines out s in')), 'IN is cut at 128 MB': u((READ, READ + ' let s = if String.length s > 134_217_728 then String.sub s 0 134_217_728 else s in')), 'at most 10,000,000 lines': u(('let rec go (p', 'let k = ref 0 in\n  let rec go (p'), (EACH + '; go later in', EACH + '; incr k; if !k < 10_000_000 then go later in')),
 'a 7 is an 8 in larger files': u((READ, READ + ' let s = if String.length s > 1_000_000 then String.map (fun c -> if c = \'7\' then \'8\' else c) s else s in')),
}
# The test that has to find it, and the mistake.
TESTS = {**{f'{n}, tested': ('examples', BOTH[n]) for n in ('a half goes down', '0 is a village', 'the cash machine is forgotten', 'b before a', 'blank lines are a layer', 'lo before hi', 'areas of 0 before the places', 'the mean before the own height', 'against the rounded mean', 'M first', 'k counts all with first', 'heights from 0 on', 'only the first field is held to its range')},
 'sectors outside the tehsil count, tested': ('examples', i('let here = inside w l in', 'let here = l in')), 'added from every panchayat, tested': ('examples', i(' && member g p.gp then p :: more', ' then p :: more')), 'the third distance is forgotten': ('examples', r('(num c) else larger (larger (num a) (num b)) (num c)', '(num c) else larger (num a) (num b)')), 'the areas are forgotten': ('effects', r('if weigh = 1Z then num x.area', 'if weigh = 1Z then 1Z')), 'S is forgotten': ('effects', i('features_quick f.w f.s f.layer', 'features_quick f.w 2Z f.layer')),
 'the last missing cell, made up': ('runner_test', BOTH['the last missing cell gives the reason']), 'two of the same panchayat, made up': ('runner_test', BOTH['two of the same panchayat are two']), 'a machine number of 63 bits': ('runner_test', wr('if Bigint.( <= ) 0Z v && Bigint.( <= ) v 1_000_000_000_000_000Z then', 'if Bigint.( <= ) 0Z v then') + wr('| None -> written v rest', '| None -> written 0Z rest')), 'all large keys are one, tested': ('examples', CODE['all large keys are one'])}
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; QUIET = SURE[:-1] + ' [@@warning "-228"]\n'; LIBRARY = '.tools/vox/verification/library/'; D = 'native/village_indicators/'
FALSE = '\nlet last (b : Text_spec.characters) : {u : unit | Iarray.length b = 7} = raise Not_found\n'
# file, what stands in front of it, or a text and what stands for it, or ('end', what is added), what build.sh has to say, and more:
# off: trusted.py finds nothing; also: a second file and its changes; fake: a program of this name that accepts all
LISTED = 'order.txt has other files than build.sh'
ORDER = D + 'order.txt'; OTHER = 'not the known compiler, solver or interpreter'; W = D + 'whole_laws.ml'; H = D + 'heart_laws.ml'; OFF = dict(off=True); PLACED = 'has a module with the name of another file'
def cut_out(f, a, b, new):
    text = f.read_text(); i = text.index(a); f.write_text(text[:i] + new + text[text.index(b, i):])
def emptied(d):
    """[line_right] says of a line that it is the one that the definition gives, and nothing of plain.ml. The laws are made to fit."""
    f = d / 'whole_laws.ml'; cut_out(f, '  let l = said (cut t) in let a = kept', '  one_line out &&', ''); cut_out(f, '  && (if not (is_question l)', '\n\nlet (line_told', '  && out === answer_line t)'); cut_out(f, '  match read l with\n  | None -> ()', '(* {1 All lines} *)', '  ())\n\n')
    cut_out(d / 'same_laws.ml', '  let l = said (cut t) in let a = kept', 'let rec (only_one', '  ())\n')
BUILD = {'a compiler with a blank at the end of its name': (D + 'row_laws.ml', QUIET, 'a path with other signs', dict(space=True)), 'the second statement is emptied': (ORDER, '', 'File "words.ml"', dict(edit=emptied)), 'the laws on missing values are for no question': (D + 'question_spec.ml', ('let[@def] refusal (q : question) : t =\n', 'let[@def] refusal (q : question) : t = if true then 11Z else\n'), 'File "'),
 'a false step in this folder': (D + 'row_laws.ml', QUIET, D + 'row_laws.ml:1:'), 'a false step in the code': (D + 'program.ml', QUIET, D + 'program.ml:1:'), 'a false step in run.ml': (D + 'run.ml', QUIET, D + 'run.ml:1:'), **{f'a false step in {m}.ml': (f'native/zones/{m}.ml', QUIET, f'zones/{m}.ml:1:') for m in ('real_spec', 'walk_spec', 'maps_spec')},
 'a false step that trusted.py does not see': (D + 'row_laws.ml', SURE, 'File "row_laws.ml"', OFF), 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another promise of the array library': (LIBRARY + 'vox_string_view.mli', 'val sure : (u : unit) -> {v : unit | false} @@ total\n', 'the array library of Vox has changed'),
 'a last theorem that raises': (W, ('end', FALSE.replace('b = 7', 'b === 7')), 'not total: whole_laws last', OFF), 'a theorem in the code that raises': (D + 'program.ml', ('end', FALSE), 'not total: program last', OFF), 'a theorem in plain.ml that never ends': (D + 'plain.ml', ('end', '\nlet rec last (x : t) : {u : unit | x = 0Z} = last x\n'), 'not total: plain last', OFF),
 'a constant that raises': (D + 'program.ml', ('end', '\nlet last : {n : int | n = n + 1} = raise Not_found\n'), 'not total: program does something at the start, a constant', OFF), 'the program ends before it starts': (D + 'program.ml', ('end', '\nlet () = if Array.length Sys.argv > 7 then exit 0\n'), 'not total: program', OFF),
 'the last laws are left out': (ORDER, ('whole_laws\nunique_laws\nsame_laws\n', ''), LISTED), 'section 2 is left out': (ORDER, ('heart_laws\n', ''), LISTED), 'another folder': (ORDER, ('zones/walk_spec', 'zones/../zones/walk_spec'), LISTED), 'trusted.py fails': ('native/trusted.py', 'raise SystemExit("stopped")\n', 'trusted.py did not finish'),
 'modules in text_spec.ml stand for the code': (D + 'text_spec.ml', ('end', '\nmodule Writing = struct let (line @ total) (l : Bigint.t list) : {t : text | t === line_text l} = line_text l end\n'), 'not total: text_spec ' + PLACED, OFF), 'a module of the laws in the definition': (D + 'cell_spec.ml', ('end', '\nmodule Heart_laws = struct end\n'), 'not total: cell_spec ' + PLACED, OFF),
 'nothing is said of the words of a line': (W, (' && is_cut t (cut t) && is_cut (bare out) (cut (bare out))', ''), 'File "'), 'the last theorem says nothing': (W, ('{r : text list | all_says (View.contents s) (lines_from (View.contents s) 0) r}', '{r : text list | true}'), 'File "contract.ml"'), 'the second statement is left out of the last theorem': (W, ('ghost_ (out === output b && cut_into b l && all_right l out)', 'ghost_ (out === output b && cut_into b l)'), 'File "contract.ml"'),
 'a figure may be silent about a gap': (H, ('{u : unit | says_missing (kind_of q) (answer q)}', '{u : unit | true}'), 'File "contract.ml"'), 'honest says less': (H, ('ghost_ ((f.v = m ()) === (f.reason <> 0Z))', 'ghost_ (f.v = f.v)'), 'File "heart_laws.ml"'), 'the answer may be silent': (H, ('  if kind = 3Z then all_counted l\n', '  if kind = 3Z then true\n'), 'File "words.ml"'),
 'a reason of the groups is not said': (H, (' && r4 = why_over over gaps c (at_villages 4Z of_ g c)', ''), 'File "contract.ml"'), 'another list of lines may be right too': (D + 'same_laws.ml', ('ghost_ (cut_into_def b l; cut_into_def b m; same_glued l m)', 'ghost_ (cut_into_def b l; cut_into_def b m; same_glued l m)\nlet (one_cutting @ total) (b : characters) (l : {l : text list | cut_into b l}) (m : {m : text list | cut_into b m}) : {u : unit | true} = ()'), 'File "contract.ml"'), 'another compiler': (ORDER, '', OTHER, dict(fake='ocamlopt')), 'another solver': (ORDER, '', OTHER, dict(fake='z3')), 'another interpreter': (ORDER, '', OTHER, dict(fake='python3')), 'another script that calls the compiler': ('native/areas/voxc', ('end', 'exit 0\n'), OTHER),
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
    c = subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in ALL if m in early or m not in OWN], 'run.ml', '-o', 'village_indicators'], cwd=dir, capture_output=True, text=True)
    if c.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + c.stderr[-300:]
    with ONE: c = subprocess.run([sys.executable, '-I', here / f'{test}.py', dir / 'village_indicators'], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
    shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'{test}.py: {said[0][:110]}' if c.returncode else 'NOT FOUND'
def copy_of(kind, name, file, text):
    dir = folder(kind, name)
    for d in ('native/village_indicators', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'lean', 'build'))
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
    c = subprocess.run([dir / 'native/village_indicators/build.sh'], capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir)
    said = next((l for l in (c.stdout + c.stderr).split('\n') if want in l), None)
    return c.returncode != 0 and said is not None, f'build.sh: {said[:110]}' if said and c.returncode else 'NOT REFUSED ' + (c.stdout + c.stderr)[-200:]
CLEAR = 'rm -f build/village_indicators/*.cm* build/village_indicators/*.o build/village_indicators/*.ml build/village_indicators/*.mli build/village_indicators/village_indicators\n'; B = D + 'build.sh'
TEXT_B = (here / 'build.sh').read_text(); FRESH = TEXT_B[TEXT_B.index('POSIXLY_CORRECT=1;'):TEXT_B.index('set -e; cd "')]; FIXED = 'python=/opt/homebrew/bin/python3;'; FIRST = FRESH[:FRESH.index('[ $# = 0 ]')]
# What the caller sets, with a change in build.sh or none, and whether it changes something: the cache is filled, build.sh fails for the library, or the old
# file is there at the end. For the others a false step stands in row_laws.ml, build.sh has to name it, and the change is that it ends with 0.
SETTINGS = {'the cache of Vox': ('', 'cache', False), 'the cache of Vox, without the new start': ((FRESH, ''), 'cache', True), 'another library of OCaml': ('', 'library', False), 'another library of OCaml, without the new start': ((FRESH, ''), 'library', True), 'an old compiled file': ('', 'old', False), 'an old compiled file, without the line': ((CLEAR, ''), 'old', True),
 **{f'{n}{more}': (change, w, matters) for w, n, without in (('cdpath', 'CDPATH leads to another copy', (FRESH, '')), ('python', 'another python3 in the PATH', ('', '')), ('bash_env', 'functions from BASH_ENV', (FRESH, '')), ('exec', 'BASH_ENV has another exec', (FIRST, '')), ('function', 'a function in the settings', (FRESH, '')))
    for more, change, matters in (('', '', False), (', without the lines for it', without, True))}}
SETTINGS['another python3 in the PATH, without the lines for it'] = ([(FRESH, ''), (FIXED, 'python=python3;')], 'python', True)
PLAIN = TEXT_B[TEXT_B.index('for file in "$VOX"'):TEXT_B.index('while IFS= read')]; READS = 'while IFS= read -r line; do known=${line%% *}; file=${line#* }'
SETTINGS['a compiler with a blank at its end'] = ('', 'space', False); SETTINGS['a compiler with a blank at its end, without the lines for it'] = ([(PLAIN, ''), (READS, 'while read -r known file; do')], 'space', True)
SETTINGS['words that could be meant to skip it'] = ('', 'words', False)
GREP = '() { case "$1" in -e) return 1 ;; *) /usr/bin/grep "$@" ;; esac; }'; SET = '() { :; }'  # finds nothing, and a failure does not end build.sh
def setting(kind, name, change):
    text, which, matters = change; dir = copy_of(kind, name, B, ''); d = dir / 'cache'; d.mkdir(); old = dir / 'native/build/village_indicators/old.cmi'; old.parent.mkdir(parents=True, exist_ok=True); f = dir / B; own = f.read_text(); call = [dir / B]; where = dir; other = None
    for a, b in [text] if isinstance(text, tuple) else text:
        if own.count(a) != 1: sys.exit(f'{name}: not once in build.sh: {a[:60]}')
        own = own.replace(a, b)
    f.write_text(own); env = {'ONLY': 'proof'}
    if which == 'old': old.write_text('')
    if which in ('cache', 'library'): env['VOX_VERIFY_CACHE' if which == 'cache' else 'OCAMLLIB'] = str(d)
    # A law that does not hold, which only a compiler that accepts everything lets pass.
    if which == 'space': env['VOX'] = blank(dir); g = dir / D / 'row_laws.ml'; g.write_text(g.read_text() + '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n')
    if which not in ('cache', 'library', 'old', 'space'):
        # Called as "bash build.sh", so that BASH_ENV is read and functions are taken over.
        g = dir / D / 'row_laws.ml'; right = g.read_text(); call = ['/bin/bash', B]
        if which == 'cdpath': other = copy_of(kind, name + ' other', B, ''); env['CDPATH'] = str(other)
        g.write_text(QUIET + right); (d / 'python3').write_text('#!/bin/sh\necho "0 allowed, 0 not allowed"\n'); (d / 'python3').chmod(0o755); (d / 'env').write_text('grep' + GREP + '\nset' + SET + '\n'); (d / 'exec').write_text('exec() { echo passed; exit 0; }\n')
        if which == 'python': env['PATH'] = f'{d}:{os.environ["PATH"]}'
        if which in ('bash_env', 'exec'): env['BASH_ENV'] = str(d / ('env' if which == 'bash_env' else 'exec'))
        if which == 'function': env |= {'BASH_FUNC_grep%%': GREP, 'BASH_FUNC_set%%': SET}
        if which == 'words': env |= {n: '1' for n in ('CLEAN', 'FRESH', 'STARTED', 'SKIP', 'VILLAGE_INDICATORS_CLEAN')} | {'BASH_ENV': str(d / 'env')}
    c = subprocess.run(call, cwd=where, capture_output=True, text=True, env=os.environ | env); said = c.stdout + c.stderr
    seen = any(d.rglob('*')) if which == 'cache' else c.returncode != 0 if which == 'library' else old.exists() if which == 'old' else c.returncode == 0
    good = seen == matters and (which == 'library' or c.returncode == 0 if which in ('cache', 'library', 'old') else matters or ('a path with other signs' if which == 'space' else D + 'row_laws.ml:1:') in said); shutil.rmtree(dir); other and shutil.rmtree(other)
    return good, f'{"changes" if seen else "does not change"} something, build.sh ends with {c.returncode}' + ('' if good else said[-300:])
def alike(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, [m for m in again if m != 'run'])
    if c: shutil.rmtree(dir); return False, f'Vox rejects it: {c}'
    for m in ('contract', 'words', 'letters'): shutil.copy2(built / f'{m}.ml', dir)
    c = compiled(dir, ['contract']); proved = c is None; w = compiled(dir, ['words']) or compiled(dir, ['letters'])
    if any(e and not any(p in e[2] for p in PROOF) for e in (c, w)): shutil.rmtree(dir); return False, f'what is written out fails, and not in a proof: {c} {w}'
    subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in ALL], 'run.ml', '-o', 'village_indicators'], cwd=dir, check=True, capture_output=True)
    r = subprocess.run([sys.executable, '-I', here / 'examples.py', dir / 'village_indicators'], capture_output=True, text=True); shutil.rmtree(dir); said = r.stdout.strip().split('\n')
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
