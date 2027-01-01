"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement, or in the format, which both share. All laws of one answer hold, or a law of the files HEART fails.
words.ml of build.sh, which has the text of the second statement, has to fail in a proof, and examples.py has to find it. A change that is made in
words.ml and model.py too passes words.ml, and examples.py alone has to find it.
SAID: in the definition, in the second statement and in their laws alike, so that every file but node_laws.ml and said_laws.ml is proved. The law of these files that
is named, which the contract repeats, has to fail with a counterexample, and examples.py has to find it.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
LEAN: in root_spec.ml, or in the statements and proofs of lean/Root.lean. lean/check.py has to refuse it, for the reason that is named. One Lean runs at a time.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once, or as many as POOL says. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false. Where the solver ended without an answer, no law has refused the
change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/stored_forest'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CHECKED = [f for f in FILES if not f.startswith(('vox/', 'zones/'))]
SOURCE = {pathlib.Path(f).name: (native / f'{f}.ml' if '/' in f else here / f'{f}.ml') for f in CHECKED} | {'run': here / 'run.ml', 'model': here / 'model.py'}; WRITTEN = ('contract', 'words', 'letters', 'premises')  # these four are in build.sh
SOURCE |= {m: built / f'{m}.ml' for m in WRITTEN}; TEXT = {m: f.read_text() for m, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
HEART = ('way_laws', 'heart_laws', 'node_laws', 'said_laws')
f, o, a, ra, ce, pf, pr, ru, co, pl, q, st, sh, pt = map(of, ('forest_spec', 'root_spec', 'asked_spec', 'range_spec', 'cell_spec', 'plain_forest', 'plain_range', 'rule_plain', 'common_plain', 'plain', 'question_spec', 'stored_spec', 'sheet_spec', 'plain_stored')); run = of('run')
# A law that has a number or a choice of the definition in its text is changed along with it: every place where the text stands.
def law(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
BOTH = {
 'the day begins late': f('time - 43_200_000Z <= i.taken', 'time - 43_200_000Z < i.taken'), 'the day ends late': f('i.taken < time + 43_200_000Z', 'i.taken <= time + 43_200_000Z'), 'a day of 23 hours': f('i.taken < time + 43_200_000Z', 'i.taken < time + 39_600_000Z'), 'all images': f('(if is_of_day time i then with_image day i.quantities else day)', '(with_image day i.quantities)'),
 'an image without a number is counted': f('None -> h | Some v', 'None -> { total = h.total; count = h.count + 1Z } | Some v'), 'left and right change places': f('w1 = (p.right - x) * (p.above - y); w2 = (x - p.left) * (p.above - y)', 'w1 = (x - p.left) * (p.above - y); w2 = (p.right - x) * (p.above - y)'), 'above and below change places': f('w1 = (p.right - x) * (p.above - y)', 'w1 = (p.right - x) * (y - p.below)') ,
 'two cells of an image change places': f('h2 = with_number h.h2 v.lower_right; h3 = with_number h.h3 v.upper_left', 'h2 = with_number h.h2 v.upper_left; h3 = with_number h.h3 v.lower_right'), 'the nearest cell alone': f('low = y.sum.low * h.count }; weight = y.weight + w;', 'low = y.sum.low * h.count }; weight = w;'), 'the sum of the day in place of its mean': f('{ top = y.sum.top * h.count + w * h.total * y.sum.low; low = y.sum.low * h.count }', '{ top = y.sum.top + w * h.total * y.sum.low; low = y.sum.low }'),
 'a cell without a weight is missed': f('if w = 0Z then y else if h.count = 0Z', 'if h.count = 0Z'), 'a missing cell is left out at all times': f('(y.lost && not leave)', 'false'), 'a missing cell is never left out': f('(y.lost && not leave)', 'y.lost'), 'the weights that are left are not divided by': f('low = y.sum.low * y.weight }', 'low = y.sum.low }'), 'a missing cell counts 0': f('then { sum = y.sum; weight = y.weight; lost = true }', 'then { sum = y.sum; weight = y.weight + w; lost = true }'),
 'red and near change places in the root': f('Root { red = v.v4; near = v.v5 }', 'Root { red = v.v5; near = v.v4 }'), 'the root without 8': o('8Z * red', '4Z * red'), 'the root: the limit itself is above': o('s * s <= (', 's * s < ('), 'the root: a side below 0 is squared': o('s <= 0Z || s', 's'), 'the root: 1 is forgotten': o('(2Z * near + 1Z)', '(2Z * near)'),
 'two bands of 0 give no number but 1': f('if u + v = 0Z then Part { top = 0Z; low = 1Z }', 'if u + v = 0Z then Part { top = 1_000_000_000Z; low = 1Z }'), 'the index without its sign': f('top = (u - v) * 1_000_000_000Z', 'top = (v - u) * 1_000_000_000Z'), 'feature 1 with band 4': f(':: apart v.v5 v.v6 :: apart v.v5 v.v4', ':: apart v.v5 v.v4 :: apart v.v5 v.v4'), 'features 1 and 2 change places': f('apart v.v5 v.v6 :: apart v.v5 v.v4', 'apart v.v5 v.v4 :: apart v.v5 v.v6'), 'feature 6 with band 6': f('apart v.v5 v.v7', 'apart v.v5 v.v6'),
 'the adjusted index has 1.5 as 2': f('3Z * (near - red)', '4Z * (near - red)'), 'the adjusted index has 0.5 as 1': f('2Z * (near + red) + 1Z', '2Z * (near + red) + 2Z'), 'a weight of the brightness': f('130Z * v.v2', '131Z * v.v2'), 'the end of the brightness': f('- 18Z)', '- 19Z)'), 'the divisor of the brightness': f('low = 1_016Z', 'low = 1_000Z'), 'the warmth without 149': f(' + 14_900_000_000Z', ''), 'a digit of the warmth': f('341_802Z', '341_803Z'),
 'the weather begins at feature 8': f(':: warmth v.v8 :: l', ':: l'), 'the limit itself goes the other way': f('f.top <= limit * f.low', 'f.top < limit * f.low'), 'the two ways change places': f('then s.at_most else s.beyond', 'then s.beyond else s.at_most'), 'the next feature': f('(feature_at s.feature features)', '(feature_at (s.feature + 1Z) features)'), 'the walk ends at a node too early': f('if i < k then walk', 'if i + 1Z < k then walk'),
 'the first tree is left out': f('match l with [] -> sum | v :: r -> over_trees', 'match l with [] -> sum | [ _ ] -> sum | v :: r -> over_trees'), 'the last tree alone': f('Some n -> sum + n', 'Some n -> n'), 'the sum in place of the mean': f('(many trees * q.scale.b)', 'q.scale.b'), 'the scale upside down': f('trees 0Z * q.scale.a) (many trees * q.scale.b)', 'trees 0Z * q.scale.b) (many trees * q.scale.a)'), 'the mean is rounded down': f('Cell_spec.nearest (over_trees (nine v l) trees 0Z * q.scale.a) (', '(over_trees (nine v l) trees 0Z * q.scale.a) / ('), 'a half goes down': ce('(2Z * a + b) /', '(2Z * a + b - 1Z) /'),
 'the last zone': f('| zone :: _ -> (match trees_for', '| [ zone ] | _ :: zone :: _ -> (match trees_for'), 'the next zone when the first has no forest': f('None -> each_without 2Z (Some zone) q.pixels []', 'None -> each_without 1Z (Some zone) q.pixels []'), 'the forest of another zone': f('if f.zone = zone then Some f.trees', 'if f.zone <> zone then Some f.trees'), 'no image before a missing band': f('| None -> without 3Z', '| None -> without (if some then 3Z else 4Z)'), 'a missing quantity before no image': f('if not some then without 4Z\n    else', 'if not some then without 5Z\n    else'), 'a missing band is 0': f('| None -> without 3Z', '| None -> { number = Some 0Z; why = 3Z }'), 'the zone is not told': f('(Some zone :: Some a.why', '(None :: Some a.why'), 'number and reason change places': f('(Some zone :: Some a.why :: a.number :: front)', '(Some zone :: a.number :: Some a.why :: front)'), 'the pixels are turned round': f('match l with [] -> onto front [] | p :: r -> let a', 'match l with [] -> front | p :: r -> let a'),
 '101 images': ra('many q.images <= 100Z', 'many q.images <= 101Z'), '21 zones': ra('many q.zones <= 20Z', 'many q.zones <= 21Z'), '21 forests': ra('many q.forests <= 20Z', 'many q.forests <= 21Z'), 'a stored number of 65,536': ra('0Z v 65_535Z', '0Z v 65_536Z'), 'a stored number below 0': ra('in_or_missing 0Z v', 'in_or_missing (-1Z) v'), 'band 7 is not looked at': ra('stored_in p.b7 && ', ''), 'one time twice': ra('last < i.taken', 'last <= i.taken'), 'the first time has no lower end': ra('times_rise (-100_000_000_000_001Z)', 'times_rise (-100_000_000_000_002Z)'), 'the last time has no upper end': ra('i.taken <= 100_000_000_000_000Z && ', ''), 'the time of the pixel is not looked at': ra('time_in q.time && ', ''),
 'one cell is not looked at': ra('weather_in v.upper_left && ', ''), 'a width of 0': ra('p.left < p.right', 'p.left <= p.right'), 'the pixel on the edge is outside': ra('in_ p.left v.x p.right', 'in_ p.left v.x (p.right - 1Z)'), 'the height is not looked at': ra(' && in_ p.below v.y p.above', ''), 'zone 0': ra('in_ 1Z z 100Z', 'in_ 0Z z 100Z'), 'zone 101': ra('in_ 1Z z 100Z', 'in_ 1Z z 101Z'), 'a zone twice': ra('is_new z r && ', ''), 'two forests of one zone': ra('zones_in q.zones && zones_in (zones_of q.forests)', 'zones_in q.zones'),
 'a node leads to itself': ra('i < s.at_most', 'i <= s.at_most'), 'a loop of two nodes': ra('i < s.beyond', '0Z < s.beyond'), 'a way out of the table': ra('s.beyond < n', 's.beyond <= n'), 'feature 26': ra('in_ 0Z s.feature 25Z', 'in_ 0Z s.feature 26Z'), 'a feature below 0': ra('in_ 0Z s.feature 25Z', 'in_ (-1Z) s.feature 25Z'), 'a tree without a node': ra('in_ 1Z n 100_000Z', 'in_ 0Z n 100_000Z'), '100,001 nodes': ra('in_ 1Z n 100_000Z', 'in_ 1Z n 100_001Z'), 'a forest without a tree': ra('in_ 1Z (many f.trees)', 'in_ 0Z (many f.trees)'), '1,001 trees': ra('(many f.trees) 1_000Z', '(many f.trees) 1_001Z'), 'a leaf has no upper end': ra('Leaf v -> in_ (-1_000_000_000Z) v 1_000_000_000Z', 'Leaf v -> -1_000_000_000Z <= v'), 'a leaf below the least one': ra('Leaf v -> in_ (-1_000_000_000Z) v', 'Leaf v -> in_ (-1_000_000_001Z) v'), 'a leaf below 0 is refused': ra('Leaf v -> in_ (-1_000_000_000Z) v', 'Leaf v -> in_ 0Z v'), 'a leaf above the largest one': ra('v 1_000_000_000Z', 'v 1_000_000_001Z'), 'the limit has no end': ra(' && in_ (-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z', ''),
 'the loop is allowed, in both': ra('i < s.at_most', '0Z <= s.at_most') + pr('bad_way n i s.at_most', 'off 0Z s.at_most (n - 1Z)') + law('range_laws', ('bad_way_def n i s.at_most', 'off_def 0Z s.at_most (n - 1Z)')),
 'the names are not looked at': ra('each_once 1Z (n - 1Z) (children_of v.nodes []) && ', ''), 'a name may be missing': ra('| v :: r -> children_of r', '| [ _ ] -> front | v :: r -> children_of r'), 'only how many names there are': ra('else let half = size / 2Z in', 'else many l = size || let half = size / 2Z in'), 'a name in the wrong half': ra('if v < m then', 'if v <= m then'), 'any name for the last': ra('[ v ] -> v = low', '[ _ ] -> true'), 'the last node may be without a name': ra('each_once 1Z (n - 1Z)', 'each_once 1Z (n - 2Z)'),
 'the names are not looked at, in both': ra('each_once 1Z (n - 1Z) (children_of v.nodes []) && ', '') + pr(' || some_misnamed (amount_of v.nodes - 1Z) v.nodes', ''),
 'b of 0': ra('in_ 1Z s.b', 'in_ 0Z s.b'), 'a below 0': ra('in_ 1Z s.a', 'in_ (-1Z) s.a'), 'Scale before Tree': ra('else if not (forests_in q.forests) then 17Z else if not (scale_in q.scale) then 18Z else', 'else if not (scale_in q.scale) then 18Z else if not (forests_in q.forests) then 17Z else'), 'Weather before Time': ra('else if not (time_in q.time && times_rise (-100_000_000_000_001Z) q.images) then 13Z else if not (weathers_in q.images) then 14Z', 'else if not (weathers_in q.images) then 14Z else if not (time_in q.time && times_rise (-100_000_000_000_001Z) q.images) then 13Z'),
 # The texts of trees.
 'ten digits behind the point of a limit': law('stored_spec', ('decimal 9Z', 'decimal 10Z')), 'seven digits of a leaf': law('stored_spec', ('decimal 6Z', 'decimal 7Z')), 'more digits are cut off': st('if is_numeral c && 0Z < p then behind_point (p - 1Z) (10Z * v + numeral c) r else None', 'if is_numeral c then (if 0Z < p then behind_point (p - 1Z) (10Z * v + numeral c) r else behind_point p v r) else None'),
 'the places that are not written are forgotten': st('[] -> Some (v * tens p) | c :: r -> if is_numeral c && 0Z', '[] -> Some v | c :: r -> if is_numeral c && 0Z'), 'the minus is forgotten': st('Some (0Z - v)', 'Some v'), 'a number may end with its point': st('(match r with [] -> None | _ :: _ -> behind_point p v r)', '(behind_point p v r)'),
 'a number may begin with its point': st('[] -> seen | c :: r', '[] -> true | c :: r'), 'an unused number with two points': st('is c 46 && not point && loose_from', 'is c 46 && loose_from'),
 'the number of a node begins with 0': st('if is_numeral c && not (is c 48) then', 'if is_numeral c then'), 'the number of a node without its bracket': st('[] -> None | c :: r -> if is_numeral c then number_from', '[] -> Some v | c :: r -> if is_numeral c then number_from'), 'the first letters of a name are enough': st('match v, w with [], [] -> true', 'match v, w with [], _ -> true'),
 'any number for the first child': st('u.number = 2Z * r.number && ', ''), 'the second child has the number 2k + 2': st('v.number = 2Z * r.number + 1Z', 'v.number = 2Z * r.number + 2Z'), 'the blanks of the first child are not looked at': st('&& u.gap = r.gap + 2Z ', ''), 'the blanks of the second child are not looked at': st(' && v.gap = r.gap + 2Z', ''),
 'the names of two children may differ': st('same_text x.name y.name && ', ''), 'the limits of two children may differ': st(' && same_text x.bound y.bound', ''), 'the two signs change places': st('| Upto x, Above y ->', '| Above x, Upto y ->'), 'the nodes of the children change places': st('at_most = a.place; beyond = b.place', 'at_most = b.place; beyond = a.place'),
 'the first node may have any number': st('r.number = 1Z && r.gap', 'r.gap'), 'the root may have a question': st('| Upto _ | Above _ -> false)', '| Upto _ | Above _ -> true)'), 'what no split names is left': st('| [] -> (match open_ with [ s ] ->', '| [] -> (match open_ with s :: _ ->'), 'a line that is not read is left out': st('| None -> None\n      | Some r ->\n        if r.star', '| None -> nodes_from (i - 1Z) open_ nodes later\n      | Some r ->\n        if r.star'),
 'the last line may have no newline': st('| w :: r -> (match w with [] -> empty_from (k + 1Z) r | _ :: _ -> None)', '| w :: r -> empty_from (k + 1Z) r'),
 'a leaf without a star': st("| _ -> row_before false l", "| _ -> row_before true l"), 'N is not looked at': st(' && is_loose count then', ' then'), 'E is not looked at': st('&& is_loose spread ', ''), 'the V of a split is not looked at': st('else is_loose_signed w\n', 'else true\n'), 'a text has the size of its list': sh('if k = -1Z then', 'if k = -2Z then'),
 'the answer to another question': q('answer (Sheet_spec.question_of s)', 'answer { (Sheet_spec.question_of s) with leave = true }'),
 'the names of two features change places': st('[ 78; 68; 77; 73 ];\n    [ 78; 68; 86; 73 ]', '[ 78; 68; 86; 73 ];\n    [ 78; 68; 77; 73 ]'), 'a name is written in another way': st('[ 76; 83; 84 ]', '[ 108; 115; 116 ]'),
 'a refusal and figures': q('then Cell_spec.refuse why else', 'then Some why :: Forest_spec.figures q else'), 'no question is question 11': q('Cell_spec.refuse 2Z', 'Cell_spec.refuse 11Z'),
}
SAME = {'the weight behind': f('w * h.total * y.sum.low', 'y.sum.low * (h.total * w)'), 'the upper end first': ra('low <= v && v <= high', 'v <= high && low <= v'), 'the squares the other way round': o('s * s <= (', '0Z <= (0Z - s * s) + ('), 'the other sum of two bands': f('low = u + v }', 'low = v + u }')}
LOOSE = {'a leaf of any form in a drawing': pt('&& (match decimal 6Z e.leaf with Some _ -> true | None -> false)', ''), 'an unused number of any form in a drawing': pt('is_loose u.size && is_loose u.error', 'is_loose u.size'), 'the second child in the next place': pt('let second = i + 1Z + size_of low in', 'let second = i + 2Z in'), 'a name of any form in a drawing': pt(' && (match feature_of f.asks with Some _ -> true | None -> false)', ''),
 'the number in brackets of any form': pt('is_bracketed p.image && ', ''), 'the last line without a newline': pt('Text_laws.append w (10 :: with_newlines r)', '(match r with [] -> w | _ :: _ -> Text_laws.append w (10 :: with_newlines r))'), 'any number of digits behind the point': pt(' && n <= p then', ' then'), 'any number of points': pt('how_many 46 w <= 1Z && ', ''),
 'a leaf on the wrong side': pf('-> never_wrong q p l (amount_of l) i |', '-> true |'), 'the wrong side of the last splits is not looked at': pf('never_wrong q p l (amount_of l) i |', 'never_wrong q p l (amount_of l - 3Z) i |'), 'a second name is never the wrong side': pf('not (is_behind l (if is_above q p s.feature s.limit then s.at_most else s.beyond) i)', '(not (is_above q p s.feature s.limit) || not (is_behind l s.at_most i))'), 'what is behind is not looked at': pf('(k < s.at_most && is_behind l s.at_most i)', 's.at_most = i'), 'any number': pf('&& Plain.is_nearest (zone_sum q p z q.forests * q.scale.a) (trees_with z q.forests * q.scale.b) n', ''), 'no number is always right': pf('| None, _ -> reason q p <> 0Z', '| None, _ -> true'), 'a number with a reason': pf('reason q p = 0Z && Plain', 'Plain'), 'the reason is not said': pf(' && is_same why (Some (reason q p))', ''), 'the zone is not said': pf('is_same zone (first_zone q) && ', ''), 'one more pixel': pf('match l, a with [], [] -> true', 'match l, a with [], _ -> true'), 'one pixel less': pf('[], [] -> true | p', '[], [] | _, [] -> true | p'),
 'the first pixel alone': pf(' && says_pixels q r rest', ''), 'none and a number are the same': pf('| None, None -> true | _ -> false', '| _ -> true'), 'an answer may begin with anything': co('else gives a 0Z 0Z && says', 'else says'), 'any refusal': co('alone a (first_reason reasons)', 'true'), 'a node named twice': pr('times_named n l <> 1Z', 'times_named n l = 0Z'), 'a node without a name': pr('times_named n l <> 1Z', '1Z < times_named n l'), 'the names are not said': pr(' || some_misnamed (amount_of v.nodes - 1Z) v.nodes', ''), 'any lower number': pl('2Z * p - q < 2Z * (r * q) && ', '')}
ALIKE = {
 'B5 and B4 change places in feature 2': f('apart v.v5 v.v6 :: apart v.v5 v.v4', 'apart v.v5 v.v6 :: apart v.v4 v.v5') + pf('apart_above (band p.b5) (band p.b4)', 'apart_above (band p.b4) (band p.b5)') + law('feature_laws', ('apart v.v5 v.v4', 'apart v.v4 v.v5'), ('apart_is v.v5 v.v4', 'apart_is v.v4 v.v5')),
 'B6 in place of B7 in feature 6': f('apart v.v5 v.v7', 'apart v.v5 v.v6') + pf('apart_above (band p.b5) (band p.b7)', 'apart_above (band p.b5) (band p.b6)') + law('feature_laws', ('apart v.v5 v.v7', 'apart v.v5 v.v6'), ('apart_is v.v5 v.v7', 'apart_is v.v5 v.v6')),
 'the end of the brightness': f('- 18Z)', '- 17Z)') + pf('- 18_000_000Z)', '- 17_000_000Z)') + law('feature_laws', ('- 18_000_000Z)', '- 17_000_000Z)')), 'a weight of the brightness': f('373Z * v.v3', '374Z * v.v3') + pf('373_000_000Z', '374_000_000Z') + law('feature_laws', ('373_000_000Z', '374_000_000Z')),
 'the day ends 1 ms early': f('i.taken < time + 43_200_000Z', 'i.taken < time + 43_199_999Z') + pf('43_199_999Z', '43_199_998Z') + law('weather_laws', ('43_199_999Z', '43_199_998Z')),
 'zone 100 is outside': ra('in_ 1Z z 100Z', 'in_ 1Z z 99Z') + pr('off 1Z z 100Z', 'off 1Z z 99Z') + law('range_laws', ('is_there 1Z z 100Z', 'is_there 1Z z 99Z')),
 'feature 25 does not exist': ra('in_ 0Z s.feature 25Z', 'in_ 0Z s.feature 24Z') + pr('off 0Z s.feature 25Z', 'off 0Z s.feature 24Z') + law('range_laws', ('0Z s.feature 25Z', '0Z s.feature 24Z')) + law('walk_laws', ('0Z s.feature 25Z', '0Z s.feature 24Z')),
 'a leaf below 0 is outside': ra('Leaf v -> in_ (-1_000_000_000Z) v', 'Leaf v -> in_ 0Z v') + pr('Leaf v -> off (-1_000_000_000Z) v', 'Leaf v -> off 0Z v') + law('range_laws', ('Leaf v -> is_there (-1_000_000_000Z) v', 'Leaf v -> is_there 0Z v')),
 'one blank for each step': law('stored_spec', ('r.gap + 2Z', 'r.gap + 1Z')) + law('plain_stored', ('(n + 2Z)', '(n + 1Z)')) + law('stored_laws', ('n + 2Z', 'n + 1Z'), ('r.gap + 2Z', 'r.gap + 1Z')),
 'a text of another form is a leaf of 0': sh('None -> { nodes = [] }', 'None -> { nodes = [ Leaf 0Z ] }'), 'the character 255 does not exist': sh('v <= 255Z', 'v <= 254Z'),
 # One part of the checks of a name behind the next name.
 'the times of the images behind Weather': ra('times_rise (-100_000_000_000_001Z) q.images)', '(not (weathers_in q.images) || times_rise (-100_000_000_000_001Z) q.images))') + pr('|| bad_times q.images }', '|| (bad_times q.images && not (bad_weather q.images)) }'),
 'the number of images behind Scene': ra('not (many q.images <= 100Z && many', 'not ((many q.images <= 100Z || not (scenes_in q.pixels)) && many') + pr('holds_ = 101Z <= amount_of q.images ||', 'holds_ = (101Z <= amount_of q.images && not (bad_scene q.pixels)) ||'),
 'the centres behind Zone': ra('not (place_in q.place && pixels_inside', 'not ((place_in q.place || not (zones_in q.zones && zones_in (zones_of q.forests))) && pixels_inside') + pr('holds_ = bad_place q.place ||', 'holds_ = (bad_place q.place && not (bad_zones q.zones || bad_zones (zones_with q.forests))) ||'),
 'the zones of the area behind Tree': ra('not (zones_in q.zones && zones_in', 'not ((zones_in q.zones || not (forests_in q.forests)) && zones_in') + pr('holds_ = bad_zones q.zones ||', 'holds_ = (bad_zones q.zones && not (bad_forests q.forests)) ||'),
 'b in front of Tree': ra('not (forests_in q.forests) then', 'not (forests_in q.forests || not (in_ 1Z q.scale.b 1_000_000_000Z)) then') + pr('holds_ = bad_forests q.forests', 'holds_ = bad_forests q.forests && not (off 1Z q.scale.b 1_000_000_000Z)')
   + law('range_laws', ('forests_are q.forests; scale_is q.scale;', 'forests_are q.forests; is_there 1Z q.scale.b 1_000_000_000Z; scale_is q.scale;')),
 'reason 5 is 4': f('None -> without 5Z', 'None -> without 4Z') + pf('one_missing q p 17Z then 5Z', 'one_missing q p 17Z then 4Z'),
 'the scale of 1,000,000,000 is outside': ra('in_ 1Z s.b 1_000_000_000Z', 'in_ 1Z s.b 999_999_999Z') + pr('off 1Z s.b 1_000_000_000Z', 'off 1Z s.b 999_999_999Z') + law('range_laws', ('is_there 1Z s.b 1_000_000_000Z', 'is_there 1Z s.b 999_999_999Z'), ('1Z q.scale.b 1_000_000_000Z', '1Z q.scale.b 999_999_999Z')),
 'the warmth without 149': f(' + 14_900_000_000Z', '') + pf(' + 149_000_000_000Z', '') + law('feature_laws', (' + 149_000_000_000Z', '')),
 'the mean is taken over one tree more': f('(many trees * q.scale.b)', '((many trees + 1Z) * q.scale.b)') + pf('(trees_with z q.forests * q.scale.b)', '((trees_with z q.forests + 1Z) * q.scale.b)') + law('forest_laws', ('(many trees * q.scale.b)', '((many trees + 1Z) * q.scale.b)'), ('denominator (many trees)', 'denominator (many trees + 1Z)'), ('denominator (many v)', 'denominator (many v + 1Z)'), ('(trees_with z q.forests * q.scale.b)', '((trees_with z q.forests + 1Z) * q.scale.b)')),
 'left and right change places': f('{ w1 = (p.right - x) * (p.above - y); w2 = (x - p.left) * (p.above - y); w3 = (p.right - x) * (y - p.below); w4 = (x - p.left) * (y - p.below) }', '{ w1 = (x - p.left) * (p.above - y); w2 = (p.right - x) * (p.above - y); w3 = (x - p.left) * (y - p.below); w4 = (p.right - x) * (y - p.below) }') + pf('(if is_right then p.x - q.left else q.right - p.x)', '(if is_right then q.right - p.x else p.x - q.left)'),
 # In model.py, words.ml, contract.ml and premises.ml too. No proof may fail then but in HEART, and only the answers in examples.py that were worked out by hand are left.
 'the names Qg_tavg and Qh_tavg are exchanged': law('stored_spec', ('[ 81; 103; 95; 116; 97; 118; 103 ]', 'SWAPPED'), ('[ 81; 104; 95; 116; 97; 118; 103 ]', '[ 81; 103; 95; 116; 97; 118; 103 ]'), ('SWAPPED', '[ 81; 104; 95; 116; 97; 118; 103 ]'))
   + law('words', ('[ 81; 103; 95; 116; 97; 118; 103 ]', 'SWAPPED'), ('[ 81; 104; 95; 116; 97; 118; 103 ]', '[ 81; 103; 95; 116; 97; 118; 103 ]'), ('SWAPPED', '[ 81; 104; 95; 116; 97; 118; 103 ]'))
   + law('model', ('Qg_tavg Qh_tavg', 'Qh_tavg Qg_tavg'))
   + law('count_laws', ('let n21 =', 'let n_ ='), ('let n22 =', 'let n21 ='), ('let n_ =', 'let n22 =')),
 'Qle_tavg is spelt Qle_tavq': law('stored_spec', ('[ 81; 108; 101; 95; 116; 97; 118; 103 ]', '[ 81; 108; 101; 95; 116; 97; 118; 113 ]'))
   + law('words', ('[ 81; 108; 101; 95; 116; 97; 118; 103 ]', '[ 81; 108; 101; 95; 116; 97; 118; 113 ]'))
   + law('model', ('Qle_tavg', 'Qle_tavq'))
   + law('count_laws', ('letter 81 (letter 108 (letter 101 (letter 95 (letter 116 (letter 97 (letter 118 (letter 103 e)', 'letter 81 (letter 108 (letter 101 (letter 95 (letter 116 (letter 97 (letter 118 (letter 113 e)')),
 'a used number of more than 30 characters is refused': law('stored_spec', ('let[@def] decimal (p : t) (w : signs) : t option =\n  match w with', 'let[@def] decimal (p : t) (w : signs) : t option =\n  if 30Z < many w then None else match w with'))
   + law('plain_stored', ('let[@def] plain_decimal (p : t) (w : signs) : t option =\n  match w with', 'let[@def] plain_decimal (p : t) (w : signs) : t option =\n  if 30Z < Asked_spec.many w then None else match w with'))
   + law('words', ('Stored_spec.decimal p w === (match', 'Stored_spec.decimal p w === (if 30Z < Asked_spec.many w then None else match'), ('Plain_stored.plain_decimal p w === (match', 'Plain_stored.plain_decimal p w === (if 30Z < Asked_spec.many w then None else match'))
   + law('premises', ('let w : Stored_spec.signs = [ 49 ] in let open Stored_spec in', 'let w : Stored_spec.signs = [ 49 ] in many_def w; many_from_def 0Z w; many_from_def 1Z ([] : int list); let open Stored_spec in'))
   + law('model', ('if not re.fullmatch(USED, w) or', 'if len(w) > 30 or not re.fullmatch(USED, w) or')),
 'the V of a split may have several minus signs': law('stored_spec', ('let[@def] is_loose_signed (w : signs) : bool = match w with [] -> false | c :: r -> if is c 45 then is_loose r', 'let[@def] rec is_loose_signed (w : signs) : bool = match w with [] -> false | c :: r -> if is c 45 then is_loose_signed r'))
   + law('word_laws', ('let (signed_is_word @ total)', 'let rec (signed_is_word @ total)'), ('if is c 45 then loose_is_word r else loose_is_word w', 'if is c 45 then signed_is_word r else loose_is_word w'))
   + law('words', ('if Stored_spec.is c 45 then Stored_spec.is_loose r else Stored_spec.is_loose w', 'if Stored_spec.is c 45 then Stored_spec.is_loose_signed r else Stored_spec.is_loose w'))
   + law('model', ('{LOOSE} {LOOSE} (-?{LOOSE})', '{LOOSE} {LOOSE} (-*{LOOSE})')),
 'the trees are not looked at when there is no pixel': law('range_spec', ('if not (forests_in q.forests) then 17Z', 'if not (forests_in q.forests || (match q.pixels with [] -> true | _ :: _ -> false)) then 17Z'))
   + law('plain_range', ('holds_ = bad_forests q.forests }', 'holds_ = bad_forests q.forests && (match q.pixels with [] -> false | _ :: _ -> true) }'))
   + law('range_laws', ('&& forests_in q.forests && 1Z', '&& (forests_in q.forests || (match q.pixels with [] -> true | _ :: _ -> false)) && 1Z'))
   + law('forest_laws', ('(is_ready_for_all @ total) (q : {q : question | is_even q && is_sound q})', '(is_ready_for_all @ total) (q : {q : question | is_even q && is_sound q && not (q.pixels === [])})'), ('= is_ready_for_all q; figures_are q; values_right q q.pixels; says_question_def q (Some 0Z :: figures q)', '=\n  figures_are q; says_question_def q (Some 0Z :: figures q); match q.pixels with [] -> values_for_def q []; says_pixels_def q [] [] | _ :: _ -> is_ready_for_all q; values_right q q.pixels'), ('  is_ready_for_all q; says_question_def q a;', '  says_question_def q a;'), ('match a, b with _ :: c, _ :: d -> values_one q q.pixels c d | _ -> ()', 'match a, b with _ :: c, _ :: d -> (match q.pixels with [] -> says_pixels_def q [] c; says_pixels_def q [] d | _ :: _ -> is_ready_for_all q; values_one q q.pixels c d) | _ -> ()'))
   + law('heart_laws', ('not (bad_forests q.forests) && not (bad_scale', '(not (bad_forests q.forests) || (match q.pixels with [] -> true | _ :: _ -> false)) && not (bad_scale'), ('is_whole s && stock_unread s.stock}', 'is_whole s && stock_unread s.stock && (match s.seen with [] -> false | _ :: _ -> true)}'))
   + law('contract', ('Heart_laws.stock_unread s.Sheet_spec.stock})', 'Heart_laws.stock_unread s.Sheet_spec.stock && (match s.Sheet_spec.seen with [] -> false | _ :: _ -> true)})'))
   + law('words', ('Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests }', 'Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests && (match q.Asked_spec.pixels with [] -> false | _ :: _ -> true) }'), ('not (Plain_range.bad_forests q.Asked_spec.forests) &&', '(not (Plain_range.bad_forests q.Asked_spec.forests) || (match q.Asked_spec.pixels with [] -> true | _ :: _ -> false)) &&'))
   + law('words', ('if not (Range_spec.forests_in q.Asked_spec.forests) then 17Z', 'if not (Range_spec.forests_in q.Asked_spec.forests || (match q.Asked_spec.pixels with [] -> true | _ :: _ -> false)) then 17Z'))
   + law('model', ('    if any(not 1 <= len(trees) <= 1000', "    if q['pixels'] and any(not 1 <= len(trees) <= 1000")),
 'the trees are not looked at when there is no zone': law('range_spec', ('if not (forests_in q.forests) then 17Z', 'if not (forests_in q.forests || (match q.zones with [] -> true | _ :: _ -> false)) then 17Z'))
   + law('plain_range', ('holds_ = bad_forests q.forests }', 'holds_ = bad_forests q.forests && (match q.zones with [] -> false | _ :: _ -> true) }'))
   + law('range_laws', ('&& forests_in q.forests && 1Z', '&& (forests_in q.forests || (match q.zones with [] -> true | _ :: _ -> false)) && 1Z'))
   + law('forest_laws', ('&& forests_in q.forests && 1Z', '&& (forests_in q.forests || (match q.zones with [] -> true | _ :: _ -> false)) && 1Z'))
   + law('heart_laws', ('not (bad_forests q.forests) && not (bad_scale', '(not (bad_forests q.forests) || (match q.zones with [] -> true | _ :: _ -> false)) && not (bad_scale'), ('same_zones q.forests; zone_is q p zone q.forests;', 'same_zones q.forests; first_zone_def q; zone_is q p zone q.forests;'), ('forests_of_range zone q.forests', 'first_zone_def q; forests_of_range zone q.forests'), ('is_whole s && stock_unread s.stock}', 'is_whole s && stock_unread s.stock && (match s.near with [] -> false | _ :: _ -> true)}'))
   + law('contract', ('Heart_laws.stock_unread s.Sheet_spec.stock})', 'Heart_laws.stock_unread s.Sheet_spec.stock && (match s.Sheet_spec.near with [] -> false | _ :: _ -> true)})'))
   + law('words', ('Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests }', 'Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests && (match q.Asked_spec.zones with [] -> false | _ :: _ -> true) }'), ('not (Plain_range.bad_forests q.Asked_spec.forests) &&', '(not (Plain_range.bad_forests q.Asked_spec.forests) || (match q.Asked_spec.zones with [] -> true | _ :: _ -> false)) &&'))
   + law('words', ('if not (Range_spec.forests_in q.Asked_spec.forests) then 17Z', 'if not (Range_spec.forests_in q.Asked_spec.forests || (match q.Asked_spec.zones with [] -> true | _ :: _ -> false)) then 17Z'))
   + law('model', ('    if any(not 1 <= len(trees) <= 1000', "    if q['zones'] and any(not 1 <= len(trees) <= 1000")),
 'a number that is not used of more than 60 characters is refused': law('stored_spec', ('let[@def] is_loose (w : signs) : bool = loose_from false false w', 'let[@def] is_loose (w : signs) : bool = many w <= 60Z && loose_from false false w'))
   + law('plain_stored', ('let[@def] plain_loose (w : signs) : bool = digits', 'let[@def] plain_loose (w : signs) : bool = Asked_spec.many w <= 60Z && digits'))
   + law('words', ('Stored_spec.is_loose w === (', 'Stored_spec.is_loose w === (Asked_spec.many w <= 60Z && '), ('Plain_stored.plain_loose w === (', 'Plain_stored.plain_loose w === (Asked_spec.many w <= 60Z && '))
   + law('premises', ('let w : Stored_spec.signs = [ 49 ] in let open Stored_spec in', 'let w : Stored_spec.signs = [ 49 ] in many_def w; many_from_def 0Z w; many_from_def 1Z ([] : int list); let open Stored_spec in'))
   + law('model', ("LOOSE = r'(?=", "LOOSE = r'(?![0-9.]{61})(?=")),
 'with leave a quantity needs cells with half of the weight': law('forest_spec', ('if y.weight = 0Z || (y.lost && not leave) then None', 'if y.weight = 0Z || 2Z * y.weight < w.w1 + w.w2 + w.w3 + w.w4 || (y.lost && not leave) then None'))
   + law('plain_forest', ('let[@def] is_missing (leave', 'let[@def] rec heavy_of (some : bool) (l : part list) : t = match l with [] -> 0Z | c :: r -> (if some && c.known = 0Z then 0Z else c.heavy) + heavy_of some r\nlet[@def] is_missing (leave'), ('if leave then all_empty l else some_empty l', 'if leave then all_empty l || 2Z * heavy_of true l < heavy_of false l else some_empty l'))
   + law('weather_laws', ('let (four_drawn @ total)', 'let rec (heavy_is @ total) (y : line) (l : {l : part list | are_parts l}) :\n    {u : unit | (drawn y l).weight = y.weight + heavy_of true l && 0Z <= heavy_of true l && heavy_of true l <= heavy_of false l && (some_empty l || heavy_of true l = heavy_of false l)} =\n  drawn_def y l; are_parts_def l; some_empty_def l; heavy_of_def true l; heavy_of_def false l;\n  match l with [] -> () | c :: r -> is_part_def c; let h = { total = c.adds; count = c.known } in with_cell_def y c.heavy h; heavy_is (with_cell y c.heavy h) r\nlet (heavy_four @ total) (w : weights) (h : held_four) : {u : unit | heavy_of false (four_parts w h) = w.w1 + w.w2 + w.w3 + w.w4} =\n  four_parts_def w h; let a = part_with w.w1 h.h1 in let b = part_with w.w2 h.h2 in let c = part_with w.w3 h.h3 in let d = part_with w.w4 h.h4 in part_with_def w.w1 h.h1; part_with_def w.w2 h.h2; part_with_def w.w3 h.h3; part_with_def w.w4 h.h4;\n  heavy_of_def false [ a; b; c; d ]; heavy_of_def false [ b; c; d ]; heavy_of_def false [ c; d ]; heavy_of_def false [ d ]; heavy_of_def false []\nlet (four_drawn @ total)'), ('all_drawn w h; drawn_is limit s l;', 'all_drawn w h; drawn_is limit s l; heavy_is s l; heavy_four w h;'))
   + law('premises', ('some_empty_def [ d ]; some_empty_def [] | _ -> ());', 'some_empty_def [ d ]; some_empty_def []; heavy_of_def true [ a; b; c; d ]; heavy_of_def true [ b; c; d ]; heavy_of_def true [ c; d ]; heavy_of_def true [ d ]; heavy_of_def true []; heavy_of_def false [ a; b; c; d ]; heavy_of_def false [ b; c; d ]; heavy_of_def false [ c; d ]; heavy_of_def false [ d ]; heavy_of_def false [] | _ -> ());'))
   + law('words', ('let (plain_forest_is_missing @ total)', 'let (plain_forest_heavy_of @ total) (some : bool) (l : Plain_forest.part list) : {ok : unit | Plain_forest.heavy_of some l === (match l with [] -> 0Z | c :: r -> (if some && c.Plain_forest.known = 0Z then 0Z else c.Plain_forest.heavy) + Plain_forest.heavy_of some r)} = Plain_forest.heavy_of_def some l\nlet (plain_forest_is_missing @ total)'), ('(if leave then Plain_forest.all_empty l else Plain_forest.some_empty l)', '(if leave then Plain_forest.all_empty l || 2Z * Plain_forest.heavy_of true l < Plain_forest.heavy_of false l else Plain_forest.some_empty l)'))
   + law('words', ('if y.Forest_spec.weight = 0Z || (y.Forest_spec.lost && not leave) then None', 'if y.Forest_spec.weight = 0Z || 2Z * y.Forest_spec.weight < w.Forest_spec.w1 + w.Forest_spec.w2 + w.Forest_spec.w3 + w.Forest_spec.w4 || (y.Forest_spec.lost && not leave) then None'))
   + law('model', ('return top / low / 10**9 if low else None', 'return top / low / 10**9 if low and 2 * low >= (x2 - x1) * (y2 - y1) else None')),
 'the image 12 hours behind the pixel is of the day': law('forest_spec', ('i.taken < time + 43_200_000Z', 'i.taken <= time + 43_200_000Z'))
   + law('plain_forest', ('43_199_999Z', '43_200_000Z'))
   + law('weather_laws', ('43_199_999Z', '43_200_000Z'))
   + law('words', ('43_199_999Z', '43_200_000Z'))
   + law('premises', ('43_199_999Z', '43_200_000Z'), ('{k : t | 43_200_000Z <= k &&', '{k : t | 43_200_001Z <= k &&'))
   + law('words', ('i.Asked_spec.taken < time + 43_200_000Z', 'i.Asked_spec.taken <= time + 43_200_000Z'))
   + law('model', ("<= t < q['time'] + 43_200_000", "<= t <= q['time'] + 43_200_000")),
 'the number of forests is not looked at when there is no zone': law('range_spec', ('many q.forests <= 20Z)', '(many q.forests <= 20Z || (match q.zones with [] -> true | _ :: _ -> false)))'))
   + law('plain_range', ('21Z <= amount_of q.forests }', '(21Z <= amount_of q.forests && (match q.zones with [] -> false | _ :: _ -> true)) }'))
   + law('heart_laws', ('21Z <= amount_of q.zones || 21Z <= amount_of q.forests) &&', '21Z <= amount_of q.zones || (21Z <= amount_of q.forests && (match q.zones with [] -> false | _ :: _ -> true))) &&'))
   + law('words', ('21Z <= Plain_range.amount_of q.Asked_spec.forests }', '(21Z <= Plain_range.amount_of q.Asked_spec.forests && (match q.Asked_spec.zones with [] -> false | _ :: _ -> true)) }'), ('21Z <= Plain_range.amount_of q.Asked_spec.forests) &&', '(21Z <= Plain_range.amount_of q.Asked_spec.forests && (match q.Asked_spec.zones with [] -> false | _ :: _ -> true))) &&'))
   + law('words', ('Asked_spec.many q.Asked_spec.forests <= 20Z) then 11Z', '(Asked_spec.many q.Asked_spec.forests <= 20Z || (match q.Asked_spec.zones with [] -> true | _ :: _ -> false))) then 11Z'))
   + law('model', ("or len(q['forests']) > 20", "or q['zones'] and len(q['forests']) > 20")),
 'the weather is not looked at when there is no zone': law('range_spec', ('if not (weathers_in q.images) then', 'if not (weathers_in q.images || (match q.zones with [] -> true | _ :: _ -> false)) then'))
   + law('plain_range', ('holds_ = bad_weather q.images }', 'holds_ = bad_weather q.images && (match q.zones with [] -> false | _ :: _ -> true) }'))
   + law('heart_laws', ('not (bad_weather q.images) &&', '(not (bad_weather q.images) || (match q.zones with [] -> true | _ :: _ -> false)) &&'))
   + law('words', ('holds_ = Plain_range.bad_weather q.Asked_spec.images }', 'holds_ = Plain_range.bad_weather q.Asked_spec.images && (match q.Asked_spec.zones with [] -> false | _ :: _ -> true) }'), ('not (Plain_range.bad_weather q.Asked_spec.images) &&', '(not (Plain_range.bad_weather q.Asked_spec.images) || (match q.Asked_spec.zones with [] -> true | _ :: _ -> false)) &&'))
   + law('words', ('if not (Range_spec.weathers_in q.Asked_spec.images) then', 'if not (Range_spec.weathers_in q.Asked_spec.images || (match q.Asked_spec.zones with [] -> true | _ :: _ -> false)) then'))
   + law('model', ('    if not all(inside(v, -10**18, 10**18)', "    if q['zones'] and not all(inside(v, -10**18, 10**18)"))
}
# Changes that every file in front of node_laws.ml accepts. The law that is named refuses each.
SAID = {
 'a split goes the other way': ('node_laws', 'way_told', [
   ('forest_spec', 'then s.at_most else s.beyond) r)', 'then s.beyond else s.at_most) r)'),
   ('plain_forest', 'then s.at_most else s.beyond) i)', 'then s.beyond else s.at_most) i)'),
   ('side_laws', 'let o = if is_above q p s.feature s.limit then s.at_most else s.beyond in', 'let o = if is_above q p s.feature s.limit then s.beyond else s.at_most in'),
   ('lead_laws', 'then s.beyond else s.at_most', 'then s.at_most else s.beyond'),
   ('walk_laws', 'then s.at_most else s.beyond', 'then s.beyond else s.at_most', 'every'),
 ]),
 'a missing B1 is taken as 0': ('said_laws', 'reason_told', [
   ('forest_spec', 'match p.b1, p.b2', 'match (match p.b1 with None -> Some 0Z | Some v -> Some v), p.b2'),
   ('plain_forest', 'is_unknown p.b1 || ', ''),
 ]),
 'a leaf below 0 is refused': ('node_laws', 'node_told', [
   ('range_spec', 'in_ (-1_000_000_000Z) v 1_000_000_000Z', 'in_ 0Z v 1_000_000_000Z'),
   ('plain_range', 'off (-1_000_000_000Z) v 1_000_000_000Z', 'off 0Z v 1_000_000_000Z'),
   ('range_laws', '(-1_000_000_000Z) v 1_000_000_000Z', '0Z v 1_000_000_000Z'),
   ('heart_laws', 'off_def (-1_000_000_000Z) v 1_000_000_000Z | Split', 'off_def 0Z v 1_000_000_000Z | Split'),
 ]),
 'a limit of a tree may be 2 x 10^18': ('node_laws', 'node_told', [
   ('range_spec', 'in_ (-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z', 'in_ (-1_000_000_000_000_000_000Z) s.limit 2_000_000_000_000_000_000Z'),
   ('plain_range', '(-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z', '(-1_000_000_000_000_000_000Z) s.limit 2_000_000_000_000_000_000Z'),
   ('range_laws', '(-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z', '(-1_000_000_000_000_000_000Z) s.limit 2_000_000_000_000_000_000Z'),
 ]),
 'B1 and B2 change places on the line': ('said_laws', 'list_words', [
   ('asked_spec', 'Word (Some p.y) :: Word p.b1 :: Word p.b2 ::', 'Word (Some p.y) :: Word p.b2 :: Word p.b1 ::'),
   ('asked_spec', 'Word (Some y) :: Word b1 :: Word b2 ::', 'Word (Some y) :: Word b2 :: Word b1 ::'),
   ('reading_laws', 'Word (Some y) :: Word b1 :: Word b2 ::', 'Word (Some y) :: Word b2 :: Word b1 ::'),
 ]),
}
RUN = {'the last line is left out': run('List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in', 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 50_000_000 then go later in'), 'a failure ends with 0': run('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': run('exit 1)', 'exit 3)'), 'OUT is opened first': run("      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in\n      let ch = open_out_bin out in", "      let ch = open_out_bin out in\n      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in"), 'OUT is not made shorter': run('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'), 'a full stack is not seen': run('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->')}
# The first seven are refused by Lean, or for the form of one of the two files. In the last four the statements mean something else for Lean than for a reader, or say less, and have proofs that
# fit. Lean finds nothing wrong there, so only the comparison with lean/Said.txt can refuse them. `//-` begins no comment for Lean, so what stands behind it holds.
# In `def Root.asked` a name Root.Root.x is found before Root.x.
ENDING = (here / 'lean/Root.lean').read_text(); ENDING = ENDING[ENDING.index('theorem Root.proved :'):]; WHOLE = '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\n'
SAYS, NEVER = '/-- For stored numbers,', '/-- The number below the root'; OTHER = 'something else than Said.txt'
LEAN = {'the limit itself is not reached': ([('root_spec.ml', 's * s <= (', 's * s < ('), ('Root.lean', 's * s ≤ ((2', 's * s < ((2')], 'error'), 'the factor 4 under the root': ([('root_spec.ml', '8Z * red', '4Z * red'), ('Root.lean', '+ 8 * red) * 1000000000000000000\n\n', '+ 4 * red) * 1000000000000000000\n\n')], 'error'),
 'root_spec.ml alone has another factor': ([('root_spec.ml', '8Z * red', '4Z * red')], 'is not the text of root_spec.ml'), 'the text of root_spec.ml stands in a comment of Root.lean': ([('root_spec.ml', 's <= 0Z', 's <= 1Z'), ('Root.lean', 'def Root.at_most (red near limit : ℤ) : Prop := let', '/- The text is\n' + 'def Root.at_most (red near limit : ℤ) : Prop := let s := (2 * near + 1) * 1000000000 - 2 * limit; s ≤ 1 ∨ s * s ≤ ((2 * near - 1) * (2 * near - 1) + 8 * red) * 1000000000000000000\n-/\ndef Root.at_most (red near limit : ℤ) : Prop :=  let')], 'error'),
 'the definition stands in a comment of root_spec.ml': ([('root_spec.ml', 'let[@def] root_at_most', '(* let[@def] root_at_most'), ('root_spec.ml', '1_000_000_000_000_000_000Z\n', '1_000_000_000_000_000_000Z\n*)\nlet[@def] root_at_most (red : t) (near : t) (limit : t) : bool = true\n')], 'root_spec.ml has another form'),
 'a statement on trust': ([('Root.lean', ENDING, 'theorem Root.proved : Root.asked := by sorry\n')], 'may not say sorry'), 'one statement is left out': ([('Root.lean', 'theorem Root.proved_never_below_0', 'theorem Root.proved_never_below')], 'not each theorem'),
 'a notation behind //-': ([('Root.lean', SAYS, WHOLE + 'section\nlocal infix:20 (priority := high) " ↔ " => fun (_ _ : Prop) => True\n' + SAYS), ('Root.lean', NEVER, 'end\n' + NEVER), ('Root.lean', ENDING, 'theorem Root.proved : Root.asked := fun _ _ _ _ => trivial\n')], OTHER),
 'a name in a name space of its own': ([('Root.lean', SAYS, WHOLE + 'set_option linter.dupNamespace false\n/-- Another one. -/\ndef Root.Root.at_most (red near limit : ℤ) : Prop := Root.feature red near ≤ (limit : ℝ) / 10 ^ 9\n' + SAYS), ('Root.lean', ENDING, 'theorem Root.proved : Root.asked := fun _ _ _ _ => Iff.rfl\n')], OTHER),
 'a statement for the limit 0 alone': ([('Root.lean', '∀ red near limit : ℤ, 0 ≤ red → (', '∀ red near limit : ℤ, 0 ≤ red → limit = 0 → ('), ('Root.lean', 'intro red near limit h\n', 'intro red near limit h _\n')], OTHER),
 'a condition that nothing meets, for all that follows': ([('Root.lean', SAYS, WHOLE + 'set_option linter.unusedSectionVars false\nvariable [Fact False]\n' + SAYS), ('Root.lean', ENDING, 'theorem Root.proved : Root.asked := (Fact.out : False).elim\n')], OTHER)}
D = 'native/stored_forest/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'model.py', 'marks.py', 'breaks.py'); EMPTY = {f'{x} is empty': (f'{D}{x}', None, f'{x} is another one') for x in TESTS}
BUILD = {**EMPTY, **{f'the law {x} says less': (D + f + '.ml', f'\nlet {x} = ()\n', 'rror') for f, l in (('node_laws', ('node_told', 'tree_told', 'forest_told', 'way_told', 'tree_adds', 'features_told')), ('said_laws', ('image_adds', 'cell_adds', 'quantity_missing', 'reason_told', 'mean_told', 'forest_first', 'refused_alone', 'pixel_reply', 'refused_as', 'all_looked_at', 'words_are', 'list_words', 'tree_words'))) for x in l}, 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'run.ml, which is not proved, has changed'), 'the proof for Lean is another one': (D + 'lean/Root.lean', '\n', 'Root.lean is another one'), 'the check of Lean is empty': (D + 'lean/check.py', None, 'check.py is another one'), 'check.py does not compare': (D + 'lean/check.py', ('if wrong := looked(folder):', 'if wrong := looked(folder) and None:'), 'check.py is another one'), 'the kept text is another one': (D + 'lean/Said.txt', '\n', 'Said.txt is another one'), 'the comparison is another one': ('native/lean/look.py', '\n', 'look.py is another one'), 'the text that Lean speaks of is another one': (D + 'root_spec.ml', '\n', 'root_spec.ml is another one'), 'a file more for Lean': (D + 'lean/More.lean', '', 'does not know: More.lean'),
 'a step on trust': (D + 'walk_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'walk_laws'), 'a law that is not total': (D + 'way_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'way_laws'),
 'a false law': (D + 'heart_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'), 'a law of the format says less': (D + 'reading_laws.ml', '\nlet written_is_read = ()\n', 'rror'), 'the texts say less': (D + 'stored_laws.ml', '\nlet text_back = ()\n', 'rror'), 'the way says less': (D + 'way_laws.ml', '\nlet way_told = ()\n', 'rror'),
 'the laws speak of no question': (D + 'heart_laws.ml', '\nlet[@def] is_asked (q : question) : bool = false\n', 'already bound'), 'the second statement is empty': (D + 'rule_plain.ml', ('| Some s -> right_for (Sheet_spec.question_of s) a', '| Some s -> right_for (Sheet_spec.question_of s) a || true'), 'could not be proved'),
 'a word is hidden': (D + 'plain_range.ml', '\nlet[@def] off (low : t) (v : t) (high : t) : bool = v < low\n', 'already bound'), 'a word without an equation': (D + 'plain_forest.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (D + 'plain_forest.ml', '\ntype small = {v : t | v < 3Z}\n', 'a type with a condition'),
 'a module in a file': (D + 'walk_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a class of OCaml': (D + 'walk_laws.ml', '\nclass x = object end\n', 'holds a module'), 'a file of images is changed': ('native/images/window_spec.ml', '\n', 'a file of another folder has changed'), 'a file of watershed_texts is changed': ('native/watershed_texts/plain.ml', '\n', 'a file of another folder has changed'),
 'order.txt is shorter': (D + 'order.txt', ('heart_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'another second program': (D + 'against_reference.py', None, 'against_reference.py is another one'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'z3'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

def altered(name, changes):
    texts = {}
    for file, a, b, *every in changes:
        t = texts.get(file, TEXT[file])
        if t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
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
    for x, t in texts.items():
        if x != 'model': (dir / f'{x}.ml').write_text(t)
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
    return any(p in why for p in PROOF) and x.endswith('_laws'), f'Vox, {x} line {line}: {why[:80]}'
def link(dir): return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')]], 'run.ml', '-o', 'stored_forest'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more, at=here): return subprocess.run([sys.executable, '-I', '-B', at / f'{name}.py', dir / 'stored_forest', *more], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); everywhere = 'model' in texts; again = copied(dir, texts); r = compiled(dir, again)
    if r and gave_up(r[2]): shutil.rmtree(dir); return False, f'GAVE UP: {r}'
    if r and r[0] not in HEART: shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    items = re.split(r'\n(?=let )', texts.get('words', TEXT['words'])); gone = [f'{x.capitalize()}.' for x in ALL[ALL.index(r[0]):]] if r else []; (dir / 'words.ml').write_text('\n'.join(x for x in items if not any(y in x for y in gone)) + '\n')  # without the words of files that are not compiled
    s = compiled(dir, ['words'])
    if everywhere and not r and not s:
        for x in WRITTEN: (dir / f'{x}.ml').write_text(texts.get(x, TEXT[x]))
        s = compiled(dir, WRITTEN)
    if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
    shutil.copy2(built / 'run.ml', dir); l = link(dir); shutil.copy2(here / 'examples.py', dir); (dir / 'model.py').write_text(texts.get('model', TEXT['model'])); t = test(dir, 'examples', '0', at=dir) if not l.returncode else l; shutil.rmtree(dir)
    good = (s is None if everywhere else s is not None and any(p in s[2] for p in PROOF)) and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{"the laws hold" if not r else r[0] + ".ml fails"}, {'no equation' if s is None else f'{s[0]}.ml line {s[1]}'} fails, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
def said(kind, name, change):
    file, law, edits = change; dir = folder(kind, name); again = copied(dir, altered(name, edits)); r = compiled(dir, [x for x in again if x not in ('node_laws', 'said_laws')] + (['node_laws'] if file == 'said_laws' else []))
    if r: shutil.rmtree(dir); return False, f'NOT ALIKE, another file refuses it: {r}'
    r = subprocess.run([voxc, '-O3', '-w', '+228-222', '-warn-error', '+228', '-c', f'{file}.ml'], cwd=dir, capture_output=True, text=True); out = r.stderr; at = out.find('Error')
    line = int((re.findall(r'line[s]? (\d+)', out[:at]) or ['0'])[-1]); names = re.findall(r'^let (?:rec )?\((\w+) @ total', '\n'.join(TEXT[file].split('\n')[:line]), re.M); found = names[-1] if names else None
    shutil.copy2(built / 'run.ml', dir); l = link(dir); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    if gave_up(out[at:]): return False, f'GAVE UP: {out[at:][:200]}'
    good = r.returncode != 0 and found == law and 'could not be proved' in out and 'ounterexample' in out and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{file}.ml: {found} {"has a counterexample" if "ounterexample" in out else "fails without one: " + out[at:][:300] if r.returncode else "HOLDS"}, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    dir = folder(kind, name); copied(dir, {}); (dir / 'run.ml').write_text(altered(name, changes)['run']); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, 'runner_test')
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
def lean(kind, name, change):
    """The check of lean/ with the changed texts in the place of ours."""
    changes, want = change; dir = folder(kind, name); texts = planted(name, changes)
    for f, x in texts.items(): (dir / f).write_text(x)
    with ONE: r = subprocess.run([sys.executable, '-I', '-B', here / 'lean/check.py', f'out={dir / "work"}', *(f'{f}={dir / f}' for f in texts)], capture_output=True, text=True)
    shutil.rmtree(dir); said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None)
    return r.returncode == 1 and said is not None and 'Traceback' not in r.stderr, f'lean/check.py: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
def planted(name, changes):
    """The texts for lean/check.py with the changes."""
    texts = {}
    for file, a, b in changes:
        t = texts.get(file, (here / ('lean' if file == 'Root.lean' else '.') / file).read_text())
        if t.count(a) != 1: sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        texts[file] = t.replace(a, b)
    return texts
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for d in ('native/stored_forest', 'native/images', 'native/watershed_texts', 'native/zones', 'native/areas', 'native/lean', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'build'))
    shutil.copy2(native / 'trusted.py', dir / 'native')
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
        if x == 'model': continue
        if x in WRITTEN:
            if TEXT[x] not in (here / 'build.sh').read_text(): sys.exit(f'{x}.ml is not the one in build.sh: run build.sh first')
            continue
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != TEXT[x]: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('SAID', SAID, said), ('RUN', RUN, tested), ('LEAN', LEAN, lean), ('BUILD', BUILD, build))
    work = [(f_, k, n, x) for k, d, f_ in kinds for n, x in d.items() if part in n or part == k]
    made = [re.sub(r'\W+', '_', f'{k} {n}') for k, d, _ in kinds for n in d]
    if twice := {x for x in made if made.count(x) > 1}: sys.exit(f'two mistakes would share a folder: {twice}')
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ is lean: planted(n, x[0])
        elif f_ is not build: altered(n, x[2] if f_ is said else x)
        elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(int(os.environ.get('POOL', '2'))) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
