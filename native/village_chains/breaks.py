"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file of laws has to fail. Then the program is built with the mistake and without the laws, as if
every statement had it, and the answers that are written out in examples.py have to find it, without model.py.
HAND: the same, in what native/village_texts hands from one step to the next. Its own breaks.py plants the mistakes inside of the steps.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition, in the second statement and in laws that say the same words. All laws hold but, for some, those for a reader in figure_laws.ml. words.ml of build.sh, which has the text of the second
statement, has to fail in a proof, and the answers that are written out in examples.py have to find it.
READ: in the statements or in a type or a word of one, so that they say less, or could. All proofs hold. marks.py or said.py has to refuse it with the words that are given.
MODEL: in model.py alone. examples.py has to find it with the program as it is.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
run.ml is that of native/village_texts but for its name, and its mistakes are planted there.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false.
GAVE UP: the solver ended a step without an answer. Then no law has refused the change, so this counts as not as it should be, for a harmless change too."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/village_chains'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CHECKED = [f for f in FILES if not f.startswith(('vox/', 'zones/'))]
SOURCE = {pathlib.Path(f).name: (native / f'{f}.ml' if '/' in f else here / f'{f}.ml') for f in CHECKED} | {'run': here / 'run.ml'}; TEXT = {m: f.read_text() for m, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
st, wo, re_, ho, ma, chs, asp, wop, rep, hop, map_, chp, asl, wol, rel, hol, mal, ol = map(of, ('ask_spec', 'works_spec', 'reach_spec', 'homes_spec', 'marked_spec', 'chain_spec', 'ask_plain', 'works_plain', 'reach_plain', 'homes_plain', 'marked_plain', 'chain_plain', 'ask_laws', 'works_laws', 'reach_laws', 'homes_laws', 'marked_laws', 'one_laws'))
ce, ru, ws = map(of, ('cell_spec', 'rule_spec', 'words_spec'))
READER = ['figure_laws']  # the laws on how the figures lie
LAWS = [m for m in ALL[8:] if not m.endswith(('_spec', 'plain')) and m not in ('plain_texts', 'plain_answers')]
LINKED = [m for m in ALL[:ALL.index('text_laws')] + ALL[ALL.index('ask_spec'):ALL.index('ask_plain')]]
# The answer without the trees of the quick files, so that a mistake in the definition can be run also where the proof of a quick file refuses it.
SLOW = 'open Question_spec\nlet (quick_chain @ total) (l : word list) : {r : Bigint.t list | r === Chain_spec.chain_reply l} = Chain_spec.chain_reply l\n'
ORGANIC = 'let numbers = all_filled (arg l 3Z) numbers in'; SCORE = '(nearest (organic.v + 10_000Z * Rule_spec.score works) 2Z)'
BOTH = {
 # What the sections share
 'a missing line is never 0': st('absent = 1Z && c.why = 2Z', 'absent = 2Z && c.why = 2Z'), 'a missing line is always 0': st('absent = 1Z && c.why = 2Z', 'c.why = 2Z'), 'every missing number is 0': st('absent = 1Z && c.why = 2Z', 'absent = 1Z && c.why <> 0Z'), 'a missing layer is 0': st('c.why = 2Z then', 'c.why = 1Z then'),
 'the total always strict': st('over (gap_reason gaps l) (sum l)', 'over (gap_reason 0Z l) (sum l)'), 'the total always skips': st('over (gap_reason gaps l) (sum l)', 'over (gap_reason 1Z l) (sum l)'), 'a total without its reason': st('over (gap_reason gaps l) (sum l)', 'known (sum l)'), 'a total of nothing is 0': st('over (gap_reason gaps l) (sum l)', 'over (if knowns l = 0Z then 0Z else gap_reason gaps l) (sum l)'),
 'a missing cell adds its mark': st('(if c.why = 0Z then c.v else 0Z) + sum rest', 'c.v + sum rest'), 'Size before Argument': st('if not argument then 11Z else if not size then 12Z', 'if not size then 12Z else if not argument then 11Z'), 'Range before Size': st('if not size then 12Z else if not range then 13Z', 'if not range then 13Z else if not size then 12Z'),
 'a cell with the reason 6': st('from_to 1Z c.why 5Z', 'from_to 1Z c.why 6Z'), 'a missing cell may have a value': st('from_to 1Z c.why 5Z && c.v = m ()', 'from_to 1Z c.why 5Z'), 'the first cell has no range': st('cell_right low high c && cells_right low high rest', '(match rest with [] -> cell_right low high c | _ :: _ -> true) && cells_right low high rest'),
 'words behind the tables': st('(match l with [] -> Tables [] | _ -> No_tables)', '(match l with [] -> Tables [] | _ -> Tables [])'),
 # Section 5
 'no name has the reason 4': wo('if c.why = 4Z then missing index.why else c', 'c'), 'a wrong name has the reason of the index': wo('if c.why = 4Z then missing index.why else c', 'if c.why <> 0Z && index.why <> 0Z then missing index.why else c'), 'the irrigation by its index alone': wo('Rule_spec.class_of 2Z low', 'Rule_spec.class_of 1Z low'),
 'the irrigation by its name alone': wo('Rule_spec.class_of 2Z low', 'Rule_spec.class_of 0Z low'), 'missing works have the reason 4': wo('then missing works.why else', 'then missing 4Z else'), 'missing works are of class 3': wo('if works.why <> 0Z then missing works.why else', 'if works.why <> 0Z then known 3Z else'),
 'the works are named first': wo('first_missing [ organic; works ]', 'first_missing [ works; organic ]'), 'the score is that of the works alone': wo('first_missing [ organic; works ]', 'first_missing [ works ]'), 'a mean of one': wo(SCORE, '(if organic.why <> 0Z then 10_000Z * Rule_spec.score works else nearest (organic.v + 10_000Z * Rule_spec.score works) 2Z)') + wo('first_missing [ organic; works ]', 'first_missing [ works ]'),
 'the score is a sum': wo(SCORE, '(organic.v + 10_000Z * Rule_spec.score works)'), 'the points are hundredths of a percent': wo('10_000Z * Rule_spec.score works', '1_000Z * Rule_spec.score works'), 'the class in place of its score': wo('10_000Z * Rule_spec.score works', '10_000Z * works.v'),
 'the organic farming is rounded to hundredths first': wo(SCORE, '(nearest (10_000Z * nearest organic.v 10_000Z + 10_000Z * Rule_spec.score works) 2Z)'), 'the score is a whole number': wo(SCORE, '(1_000_000Z * nearest (organic.v + 10_000Z * Rule_spec.score works) 2_000_000Z)'), 'a half goes down': wo(SCORE, '((organic.v + 10_000Z * Rule_spec.score works) / 2Z)'),
 'the score takes the irrigation for the works': wo('put (village_score organic c)', 'put (village_score organic (irrigation (arg l 4Z) (arg l 5Z) (arg l 6Z) x.one index))'), 'the score takes the index of irrigation': wo('put (village_score organic c)', 'put (village_score index c)'), 'the irrigation goes by organic farming': wo('(arg l 6Z) x.one index)', '(arg l 6Z) x.one organic)'),
 'the limits of the works for the irrigation': wo('(irrigation (arg l 4Z) (arg l 5Z)', '(irrigation (arg l 7Z) (arg l 8Z)'), 'the limits of the irrigation for the works': wo('works_class (arg l 7Z) (arg l 8Z)', 'works_class (arg l 4Z) (arg l 5Z)'), 'the top of the works from the irrigation': wo('(arg l 9Z) works in', '(arg l 6Z) works in'), 'the class of the works goes by how many are known': wo('(arg l 9Z) works in', '(arg l 9Z) (over works.why (knowns numbers)) in'),
 'a missing line is not 0 in the works': wo(ORGANIC, ''), 'a missing line is not counted': wo(ORGANIC, 'let before = numbers in ' + ORGANIC) + wo('knowns numbers', 'knowns before'), 'a missing line is 0 for organic farming too': wo(ORGANIC, 'let organic = filled (arg l 3Z) organic in ' + ORGANIC), 'gaps and absent change places': wo('all_filled (arg l 3Z)', 'all_filled (arg l 2Z)') + wo('total (arg l 2Z)', 'total (arg l 3Z)'),
 'all works are counted': wo('(knowns numbers :: rest)', '(count numbers :: rest)'), 'irrigation and works change places': wo('Rule_spec.put_class (irrigation (arg l 4Z) (arg l 5Z) (arg l 6Z) x.one index) (Rule_spec.put_class c (', 'Rule_spec.put_class c (Rule_spec.put_class (irrigation (arg l 4Z) (arg l 5Z) (arg l 6Z) x.one index) ('), 'the villages in another order': wo('| x :: rest -> village l x (villages l rest)', '| x :: rest -> (match rest with [] -> village l x [] | y :: _ -> village l y (villages l rest))'),
 'low above high is taken': wo(' && low <= high &&', ' &&'), 'low has to be below high': wo('low <= high', 'low < high'), 'limits to 10^6': wo('from_to 0Z high 1_000_000_000Z', 'from_to 0Z high 1_000_000Z'), '1,001 numbers': wo('(arg l 10Z) 1_000Z', '(arg l 10Z) 1_001Z'), 'a name of 1,001 characters': wo('all_short 1_000Z', 'all_short 1_001Z'), 'the names have no length': wo(' && all_short 1_000Z xs', ''), 'an index up to 999,999': wo('cells_right 0Z 1_000_000Z', 'cells_right 0Z 999_999Z'),
 # Section 6
 'the secondary school is no school': re_('classes = [ 1Z; 2Z; 3Z ]', 'classes = [ 1Z; 2Z ]'), 'the nearest school': re_('{ far = true; classes = [ 1Z;', '{ far = false; classes = [ 1Z;'), 'the farthest college': re_('{ far = false; classes = [ 4Z;', '{ far = true; classes = [ 4Z;'), 'the nearest health centre': re_('{ far = true; classes = [ 7Z;', '{ far = false; classes = [ 7Z;'), 'the farthest hospital': re_('{ far = false; classes = [ 9Z;', '{ far = true; classes = [ 9Z;'),
 'a hospital is a health centre': re_('classes = [ 7Z; 8Z ]', 'classes = [ 7Z; 8Z; 9Z ]'), 'the nearest bank': re_('{ far = true; classes = [ 12Z;', '{ far = false; classes = [ 12Z;'), 'the processing is not of the harvest': re_('[ 16Z; 17Z; 18Z; 19Z ]', '[ 16Z; 17Z; 19Z ]'), 'the processing is the making': re_('classes = [ 18Z ]', 'classes = [ 19Z ]'), 'the societies are the support': re_('classes = [ 22Z ]', 'classes = [ 23Z ]'),
 'two classes in another order': re_('classes = [ 4Z; 5Z; 6Z ]', 'classes = [ 5Z; 4Z; 6Z ]'), 'far and near change places': re_('if g.far then far else near', 'if g.far then near else far'), 'the distance always skips': re_('gap_reason (if g.far then far else near) l', 'gap_reason 1Z l'), 'the distance has the reason 4': re_('over (gap_reason (if g.far then far else near) l)', 'over (if gap_reason (if g.far then far else near) l <> 0Z then 4Z else 0Z)'),
 'the smallest is the first known one': re_('(r <> m () && r < c.v)', 'false'), 'a missing one is the smallest': re_('c.why <> 0Z || (r <> m () && r < c.v)', 'r <> m () && r < c.v'), 'the schools by the health centres': re_('match more with h :: _ -> Rule_spec.schools le lh (distance far near l e) (distance far near l h) | [] -> missing 5Z', 'match more with h :: more -> (match more with x :: _ -> Rule_spec.schools le lh (distance far near l e) (distance far near l x) | [] -> missing 5Z) | [] -> missing 5Z'),
 'the two distances change places': re_('Rule_spec.schools le lh (distance far near l e) (distance far near l h)', 'Rule_spec.schools le lh (distance far near l h) (distance far near l e)'), 'the two limits change places': re_('Rule_spec.schools le lh', 'Rule_spec.schools lh le'), 'the schools always strict': re_('(schools (arg l 4Z) (arg l 5Z) far near cells)', '(schools (arg l 4Z) (arg l 5Z) 0Z 0Z cells)'),
 'the distances are rounded to 10 m first': re_('Rule_spec.schools le lh (distance far near l e) (distance far near l h)', 'Rule_spec.schools le lh (let d = distance far near l e in if d.why <> 0Z then d else known (10_000Z * nearest d.v 10_000Z)) (distance far near l h)'), 'higher education is named first': re_('(distance far near l e) (distance far near l h)', '(let d = distance far near l e in let c = distance far near l h in if d.why <> 0Z && c.why <> 0Z then c else d) (distance far near l h)'),
 'all classes are counted': re_('knowns (chosen l g.classes) :: ', 'count (chosen l g.classes) :: '), '22 distances': re_('(Rule_spec.entries x) = 46Z', '(Rule_spec.entries x) = 44Z'), 'more than 23 distances': re_('(Rule_spec.entries x) = 46Z', '(Rule_spec.entries x) >= 46Z'), 'a distance beyond the half of the earth': re_('cells_right 0Z 20_015_114_000Z', 'cells_right 0Z 20_015_114_001Z'), 'half a cell': re_('length l mod 2Z = 0Z', 'length l mod 2Z < 2Z'),
 'far is not looked at': re_('is_choice (arg l 2Z) && is_choice (arg l 3Z)', 'is_choice (arg l 3Z)'), 'the services of the next village': re_('| x :: rest -> services l x (all_services l rest)', '| x :: rest -> (match rest with [] -> services l x [] | y :: _ -> services l y (all_services l rest))'),
 # Section 7
 'the households of the group before': ho('(members g keys cells)', '(members (match keys with [] -> g | k :: _ -> k) keys cells)'), 'the households of all': ho('(members g keys cells)', 'cells'), 'the first record from 0': ho('Rule_spec.place_in g 1Z keys', 'Rule_spec.place_in g 0Z keys'), 'the number of the group in place of its first record': ho('Rule_spec.place_in g 1Z keys', 'Rule_spec.place_in g 1Z (Rule_spec.sorted keys)'),
 'only the known records are counted': ho('first :: count l ::', 'first :: knowns l ::'), 'the known ones are all': ho('(knowns l :: rest)', '(count l :: rest)'), 'the households always strict': ho('total gaps l', 'total 0Z l'), 'the households lose their reason': ho('(total gaps l)', '(let c = total gaps l in if c.why <> 0Z then missing 4Z else c)'), 'a record without households is no record': ho('then c :: members g keys cells else', 'then (if c.why = 0Z then c :: members g keys cells else members g keys cells) else'),
 'a missing household has no line': ho('why = field y.nums 1Z', 'why = (if field y.nums 1Z = 0Z then 0Z else 2Z)'), 'the groups in the order in which they come': ho('(Rule_spec.sorted keys)', '(match Rule_spec.sorted keys with a :: b :: r -> b :: a :: r | l -> l)'), '10^7 + 1 households': ho('cells_right 0Z 10_000_000Z', 'cells_right 0Z 10_000_001Z'), 'fewer households than records': ho(' && how_many xs = how_many ys', ''), 'the places without a meaning are free': ho(' && arg l 4Z = 0Z', ''),
 # Section 8
 'a value that differs is blank': ma('else if c.why = 3Z then missing 3Z', 'else if c.why = 3Z then missing 4Z'), 'a missing value is known': ma('else if r.v <> 0Z then missing 4Z', ''), 'the number before': ma('data k (2Z * j + 1Z) in', 'data k (if j = 0Z then 1Z else 2Z * j - 1Z) in'), 'two lists that differ are blank': ma('then 3Z else match b', 'then 4Z else match b'), 'a missing list has no line': ma('Blank -> 4Z', 'Blank -> 2Z'), 'an absent layer of lists has no line': ma('Absent -> 1Z', 'Absent -> 2Z'),
 'at least and above change places': ma('op = 3Z then x > y', 'op = 3Z then x >= y'), 'below and at most change places': ma('op = 4Z then x < y', 'op = 4Z then x <= y'), 'the limit beside the amount': ma('holds op c.v limit', 'holds op limit c.v'), 'a missing amount is not the limit': ma('over c.why (one_if (holds op c.v limit))', 'over (if op = 2Z then 0Z else c.why) (one_if (holds op c.v limit))'), 'the test loses its reason': ma('over c.why (one_if (holds', 'over (if c.why <> 0Z then 4Z else 0Z) (one_if (holds'),
 'a village 0 is a village': ma('if 1Z <= v then test', 'if 0Z <= v then test'), 'all villages have to pass': ma('(c.why = 0Z && c.v = 1Z) || some_one rest', '(c.why = 0Z && c.v = 1Z) && (match rest with [] -> true | _ :: _ -> some_one rest)'), 'one missing village hides one that passes': ma('if some_one l then known 1Z', 'if some_one l && first_missing l = 0Z then known 1Z'), 'unknown the other way round': ma('if unknown = 1Z then 0Z', 'if unknown = 0Z then 0Z'),
 'with fails a missing list is 0': ma('if r <> 0Z then missing r else any_of', 'if r <> 0Z then over (if q.unknown = 1Z then 0Z else r) 0Z else any_of'), 'the list of the next watershed': ma('data (villages_in lists w)))', 'data (villages_in lists (w + 1Z))))'), 'the mark by works needs a list': ma('  else test q.op q.limit (total', '  else if list_reason lists w <> 0Z then missing (list_reason lists w) else test q.op q.limit (total'),
 'fails for the works too': ma('  else test q.op q.limit (total q.gaps', '  else (fun (c : figure) -> if c.why <> 0Z && q.unknown = 1Z then known 0Z else c) (test q.op q.limit (total q.gaps') + ma('(data_from data w 0Z q.f)))', '(data_from data w 0Z q.f))))'), 'the works always strict': ma('total q.gaps', 'total 0Z'), 'the works leave out absent': ma('all_filled q.absent', 'all_filled 0Z'), 'the last year of works is left out': ma('data_from data w 0Z q.f', 'data_from data w 0Z (if q.f = 1Z then 1Z else q.f - 1Z)'), 'the works of the watershed before': ma('data_from data w 0Z q.f', 'data_from data (if w = 1Z then 1Z else w - 1Z) 0Z q.f'),
 'a watershed has the mark of the next one': ma('then c :: marks_on lists rest (w + 1Z) village', 'then (match rest with [] -> c | d :: _ -> d) :: marks_on lists rest (w + 1Z) village'), 'all lists of the first watershed': ma('(villages_in lists w) then c', '(villages_in lists 1Z) then c'), 'a missing mark is 0 for the village': ma('then c :: marks_on', 'then (if c.why <> 0Z then known 0Z else c) :: marks_on'), 'a missing mark is left out': ma('if is_in village (villages_in lists w) then', 'if c.why = 0Z && is_in village (villages_in lists w) then'), 'a mark is handed on with the reason 4': ma('then c :: marks_on', 'then (if c.why <> 0Z then missing 4Z else c) :: marks_on'),
 'the villages always strict': ma('Rule_spec.mark gaps', 'Rule_spec.mark 0Z'), 'the villages take unknown for gaps': ma('village_marks q.gaps lists', 'village_marks q.unknown lists'), 'the marks behind the villages': ma('put_all l (Rule_spec.marks_answer (Rule_spec.without_list lists 1Z q.last) (village_marks q.gaps lists l villages))', 'Rule_spec.marks_answer (Rule_spec.without_list lists 1Z q.last) (village_marks q.gaps lists l villages)'), 'the watersheds without a list from 2 on': ma('without_list lists 1Z', 'without_list lists 2Z'),
 'F of 2 with villages': ma(' || (arg l 2Z = 0Z && f <> 1Z)', ''), 'a village may be asked for twice': ma(' && all_different (asked villages)', ''), 'the keys of the lists from 0': ma('&& keys_right lists', ''), 'a village 0 is asked for': ma('from_to 1Z (key x) 1_000_000_000Z', 'from_to 0Z (key x) 1_000_000_000Z'), 'the works have the range of the amounts': ma('else data_right 0Z 1_000_000Z data', 'else data_right 0Z 1_000_001Z data'), 'an amount has no lower end': ma('data_right (-100_000_000_000_000Z)', 'data_right (-100_000_000_000_001Z)'), 'a value with the reason 1': ma('c.why = 4Z && c.v = m ()', 'c.why >= 1Z && c.v = m ()'), 'op up to 5': ma('(arg l 3Z) 6Z', '(arg l 3Z) 5Z'), 'the limit has the range of the works': ma('from_to (-100_000_000_000_000Z) (arg l 4Z)', 'from_to 0Z (arg l 4Z)'),
 # What shows only with limits at 0, or with more than ten of a kind
 'a missing amount is 0 beside a limit of 0': ma('(c : figure) : figure = over c.why', '(c : figure) : figure = let c = if limit = 0Z && c.why <> 0Z then known 0Z else c in over c.why'), 'only ten numbers of works': ma('data_from data w 0Z q.f', 'data_from data w 0Z (if 10Z < q.f then 10Z else q.f)'), 'only ten watersheds of a village': ma('if is_in village (villages_in lists w) then', 'if w <= 10Z && is_in village (villages_in lists w) then'),
 'a sum of ten numbers': st('+ sum rest', '+ (if 10Z <= count rest then 0Z else sum rest)'), 'a missing index is class 1 above limits of 0': wo('if c.why = 4Z then missing index.why else c', 'if c.why = 4Z then (if high = 0Z then known 1Z else missing index.why) else c'), 'a missing school is beside a limit of 0': re_('Rule_spec.schools le lh (distance far near l e)', 'Rule_spec.schools le lh (let d = distance far near l e in if le = 0Z && d.why <> 0Z then known 0Z else d)'), 'missing works are 0 above limits of 0': wo('if works.why <> 0Z then missing works.why else', 'let works = if high = 0Z && works.why <> 0Z then known 0Z else works in if works.why <> 0Z then missing works.why else'),
 # The question
 'entry 322 for section 5': chs('entry = 324Z', '(entry = 324Z || entry = 322Z)'), 'section 8 for entry 326': chs('section = 7Z && entry = 326Z', '(section = 7Z || section = 8Z) && entry = 326Z'),
}
HAND = {
 'a figure is handed on without its reason': ce('let[@def] put (f : figure) (rest : t list) : t list = f.v :: f.why :: rest', 'let[@def] put (f : figure) (rest : t list) : t list = f.v :: 0Z :: rest'), 'nothing has the reason 4': ce('if count l = 0Z then 5Z', 'if count l = 0Z then 4Z'), 'skip gives the first reason all the same': ce('gaps = 1Z && knowns l <> 0Z', 'gaps = 1Z && knowns l <> 0Z && first_missing l <> 4Z'), 'strict and skip change places': ce('gaps = 1Z && knowns l <> 0Z', 'gaps = 0Z && knowns l <> 0Z'),
 'every reason is given as 4': ce('if why <> 0Z then missing why', 'if why <> 0Z then missing 4Z'), 'two lists of other lengths are one': ce('v = w && same_list a b | _ -> false', 'v = w && same_list a b | _ -> true'),
 'the two limits of a class change places': ru('if v < low then known 3Z', 'if v > low then known 3Z'), 'in and out change places': ru('(top = 0Z && v = high)', '(top = 1Z && v = high)'), 'a score of 67': ru('then 66Z else', 'then 67Z else'), 'the largest mark is the last': ru('if c.why <> 0Z || c.v < r then r else c.v', 'if c.why <> 0Z || r <> m () then r else c.v'), 'both distances have to reach the limit': ru('e.v > le && h.v > lh', 'e.v >= le && h.v >= lh'),
 'higher education is named first, in the step': ru('first_missing [ e; h ]', 'first_missing [ h; e ]'), 'the numbers 1 and 0 change places': ru('how_often 1Z l :: how_often 0Z l ::', 'how_often 0Z l :: how_often 1Z l ::'), 'the records keep their first order': ru('else if o < 0Z then k :: l else', 'else if o > 0Z then k :: l else'), 'a record counts from the one before': ru('then i else place_in k (i + 1Z) rest', 'then i else place_in k i rest'), 'n/a is a name': ws('same_list [ 110Z; 47Z; 97Z ] t (* n/a *) || ', ''),
}
SAME = {
 'a sum the other way round': wo('organic.v + 10_000Z * Rule_spec.score works', '10_000Z * Rule_spec.score works + organic.v'), 'the arguments in another order': wo('is_choice (arg l 2Z) && is_choice (arg l 3Z)', 'is_choice (arg l 3Z) && is_choice (arg l 2Z)'), 'at most as not above': ma('else x <= y', 'else not (x > y)'), 'missing first': st('if c.why = 0Z then from_to low c.v high else from_to 1Z c.why 5Z && c.v = m ()', 'if c.why <> 0Z then from_to 1Z c.why 5Z && c.v = m () else from_to low c.v high'),
 'the second statement with a sum the other way round': wop('number_at l (p + 2Z) + 10_000Z * points (level_of_works l p)', '10_000Z * points (level_of_works l p) + number_at l (p + 2Z)'), 'the second statement with a test turned': map_('v - number_at l 4Z)', '0Z - number_at l 4Z + v)'), 'the smallest in another form': re_('if c.why <> 0Z || (r <> m () && r < c.v) then r else c.v', 'if c.why = 0Z && (r = m () || c.v <= r) then c.v else r'), 'a place in another form': rep('p + 2Z * first_class n - 1Z', 'p + 1Z + 2Z * (first_class n - 1Z)'),
}
LOOSE = {
 'any score of a village': wop('  is_quotient a o (or_else (number_at l (p + 3Z)) (why_works l p)) (number_at l (p + 2Z) + 10_000Z * points (level_of_works l p)) 2Z\n  && class_says', '  class_says'), 'the irrigation is not said': wop('class_says (why_water l p) (water_class l p) a (o + 2Z) && ', ''), 'the class of the works is not said': wop(' && class_says (why_works l p) (level_of_works l p) a (o + 5Z)', ''), 'the works are not said': wop('is_figure a (o + 8Z) (why_works l p) (works_sum l p) && ', ''), 'how many works are known is not said': wop(' && out a (o + 10Z) = works_known l p', ''), 'the answer may be longer': wop('if m <= 0Z then size a = o else village_says', 'if m <= 0Z then o <= size a else village_says'),
 'some distance of the group': rep(' && not (some_past (is_far n) l (from_class p n) (to_class p n) (out a o))', ''), 'the processing is not said': rep('10Z < n || (group_says', '9Z < n || (group_says'), 'the known processing is not said': rep('10Z < n || (out a o = known_of', '9Z < n || (out a o = known_of'), 'how far the schools are is not said': rep('groups_say l p 1Z a o && class_says (or_else (why_group l p 1Z) (why_group l p 2Z)) (near_or_far (out a o - number_at l 4Z) (out a (o + 2Z) - number_at l 5Z)) a (o + 20Z) &&', 'groups_say l p 1Z a o &&'), 'any reason of a group': rep('out a (o + 1Z) = why_group l p n\n  && (if', '(if'),
 'the first record is not said': hop('out a o = first_of_group l n 8Z m 1Z && ', ''), 'the records are not said': hop(' && out a (o + 1Z) = all 1Z', ''), 'the households are not said': hop(' && is_figure a (o + 2Z) (why_gaps (number_at l 2Z) (all 1Z) (all 2Z) (first_unknown l n 8Z (cells_at l) m)) (all 3Z)', ''), 'the last group is not said': hop('homes_say l 1Z (all_groups', 'homes_say l 2Z (all_groups'),
 'the marks are not said': map_('marks_given l 1Z a 1Z && ', ''), 'a mark is not said': map_('is_figure a o (why_marked l w) (yes (is_marked l w)) && ', ''), 'how many are 1 is not said': map_('out a o = with_mark l 1Z 12Z stop && ', ''), 'how many have no list is not said': map_(' && out a (o + 3Z) = unlisted l 1Z', ''), 'k is not said': map_(' && out a (o + 2Z) = spoken l x 2Z 1Z', ''), 'the village is not said': map_('out a o = village_mark l x && ', ''),
 'a section says nothing': chp('(Homes_plain.homes_says l a) a', 'true a'), 'other entries say nothing': chp('else alone a 2Z\nlet', 'else true\nlet'), 'a wrong range says nothing': asp('else if range then alone a 13Z', 'else if range then true'),
}
ALIKE = {
 'a missing layer is 0 and a missing line not': st('c.why = 2Z then', 'c.why = 1Z then') + asp('r = 2Z then 0Z', 'r = 1Z then 0Z') + map_('r = 2Z && number_at l 7Z', 'r = 1Z && number_at l 7Z'), 'the total always strict in the works': wo('total (arg l 2Z)', 'total 0Z') + wop('why_gaps (number_at l 2Z)', 'why_gaps 0Z') + wol('let gaps = number_at l 2Z in let fs', 'let gaps = 0Z in let fs'),
 'the works are named first': wo('first_missing [ organic; works ]', 'first_missing [ works; organic ]') + wop('or_else (number_at l (p + 3Z)) (why_works l p)', 'or_else (why_works l p) (number_at l (p + 3Z))') + wol('first_missing_def [ organic; c ]; first_missing_def [ c ]', 'first_missing_def [ c; organic ]; first_missing_def [ organic ]') + wol('over_is (first_missing [ organic; c ])', 'over_is (first_missing [ c; organic ])') + wol('(or_else (number_at l (p + 3Z)) (why_works l p))', '(or_else (why_works l p) (number_at l (p + 3Z)))') + ol('(or_else (number_at l (p + 3Z)) (Works_plain.why_works l p))', '(or_else (Works_plain.why_works l p) (number_at l (p + 3Z)))'),
 'a score of 1,000 for each point': wo('10_000Z * Rule_spec.score works', '1_000Z * Rule_spec.score works') + wop('10_000Z * points', '1_000Z * points') + [('works_laws', '10_000Z', '1_000Z', 'each')] + ol('10_000Z * Works_plain.points', '1_000Z * Works_plain.points'), 'the limits of the two change places': wo('(irrigation (arg l 4Z) (arg l 5Z) (arg l 6Z)', '(irrigation (arg l 7Z) (arg l 8Z) (arg l 9Z)') + wo('works_class (arg l 7Z) (arg l 8Z) (arg l 9Z)', 'works_class (arg l 4Z) (arg l 5Z) (arg l 6Z)') + wop('level (number_at l 4Z) (number_at l 5Z) (number_at l 6Z)', 'level (number_at l 7Z) (number_at l 8Z) (number_at l 9Z)') + wop('level (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) (works_sum', 'level (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (works_sum')
   + wol('let low = number_at l 7Z in let high = number_at l 8Z in let top = number_at l 9Z in', 'let low = number_at l 4Z in let high = number_at l 5Z in let top = number_at l 6Z in') + wol('let i = irrigation (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) x.one index in by_name l (p + g) x.one (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) index', 'let i = irrigation (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) x.one index in by_name l (p + g) x.one (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) index'),
 'an index up to 999,999': wo('0Z 1_000_000Z', '0Z 999_999Z') + wop('0Z 1_000_000Z', '0Z 999_999Z') + [('works_laws', '0Z 1_000_000Z', '0Z 999_999Z', 'each'), ('works_laws', 'organic.v 1_000_000Z', 'organic.v 999_999Z'), ('works_laws', 'index.v 1_000_000Z', 'index.v 999_999Z'), ('works_laws', 'sum_up absent 1_000_000Z', 'sum_up absent 999_999Z')],
 'the nearest health centre': re_('{ far = true; classes = [ 7Z;', '{ far = false; classes = [ 7Z;') + rep('n = 1Z || n = 3Z || n = 5Z', 'n = 1Z || n = 5Z') + rel('{ far = true; classes = [ 7Z;', '{ far = false; classes = [ 7Z;'), 'far and near change places': re_('if g.far then far else near', 'if g.far then near else far') + rep('if is_far n then 2Z else 3Z', 'if is_far n then 3Z else 2Z') + rel('let gaps = if g.far then far else near', 'let gaps = if g.far then near else far'),
 'the processing is the making': re_('classes = [ 18Z ]', 'classes = [ 19Z ]') + rep('then 23Z else 18Z', 'then 23Z else 19Z') + rel('row_of 18Z 18Z 0Z 0Z 0Z 1Z; let g10 = { far = false; classes = [ 18Z ] }', 'row_of 19Z 19Z 0Z 0Z 0Z 1Z; let g10 = { far = false; classes = [ 19Z ] }'), 'a distance beyond the half of the earth': re_('cells_right 0Z 20_015_114_000Z', 'cells_right 0Z 20_015_114_001Z') + rep('next 0Z 20_015_114_000Z', 'next 0Z 20_015_114_001Z') + rel('cs = 23Z && cells_right 0Z 20_015_114_000Z', 'cs = 23Z && cells_right 0Z 20_015_114_001Z') + rel('let high = 20_015_114_000Z', 'let high = 20_015_114_001Z') + rel('(cells_of b) 0Z 20_015_114_000Z', '(cells_of b) 0Z 20_015_114_001Z'),
 'the households always strict': ho('total gaps l', 'total 0Z l') + hop('why_gaps (number_at l 2Z)', 'why_gaps 0Z') + hol('let t = total gaps f in total_is gaps f', 'let t = total 0Z f in total_is 0Z f') + ol('why_gaps (number_at l 2Z)', 'why_gaps 0Z'), '10^7 + 1 households': ho('10_000_000Z', '10_000_001Z') + hop('10_000_000Z', '10_000_001Z') + hol('10_000_000Z', '10_000_001Z'),
 'above is at least': ma('then x > y', 'then x >= y') + map_('op = 3Z then 0Z < d', 'op = 3Z then 0Z <= d'), 'the limit beside the amount': ma('holds op c.v limit', 'holds op limit c.v') + map_('(v - number_at l 4Z)', '(number_at l 4Z - v)') + mal('yes (is_so op (c.v - limit))', 'yes (is_so op (limit - c.v))') + mal('so_is op c.v limit; let b = holds op c.v limit in', 'so_is op limit c.v; let b = holds op limit c.v in'),
 'unknown the other way round': ma('if unknown = 1Z then 0Z', 'if unknown = 0Z then 0Z') + map_('number_at l 6Z = 1Z || list_passes', 'number_at l 6Z = 0Z || list_passes') + mal('some_one s || unknown = 1Z', 'some_one s || unknown = 0Z') + mal('if unknown = 1Z then 0Z', 'if unknown = 0Z then 0Z'), 'a village 0 is a village': ma('if 1Z <= v then test', 'if 0Z <= v then test') + [('quick_marked', 'if 1Z <= v then begin', 'if 0Z <= v then begin')] + map_('0Z < number_at l i && why_datum v 0Z', '0Z <= number_at l i && why_datum v 0Z') + map_('else if 0Z < number_at l i && why', 'else if 0Z <= number_at l i && why'),
 'the works leave out absent': ma('all_filled q.absent', 'all_filled 0Z') + [('quick_marked', 'all_filled q.absent', 'all_filled 0Z')] + map_('r = 2Z && number_at l 7Z = 1Z', 'r = 2Z && 0Z = 1Z') + mal('all_filled (number_at l 7Z) (data_from data w j n)', 'all_filled 0Z (data_from data w j n)') + mal('let absent = number_at l 7Z in', 'let absent = 0Z in') + mal('all_filled q.absent', 'all_filled 0Z'), 'the villages take unknown for gaps': ma('village_marks q.gaps', 'village_marks q.unknown') + [('quick_marked', 'villages_fast q.gaps', 'villages_fast q.unknown')] + map_('why_gaps (number_at l 5Z) (spoken', 'why_gaps (number_at l 6Z) (spoken')
   + mal('Rule_spec.mark q.gaps (marks_on', 'Rule_spec.mark q.unknown (marks_on') + mal('Rule_spec.mark_def q.gaps c; gaps_are q.gaps c', 'Rule_spec.mark_def q.unknown c; gaps_are q.unknown c') + mal('over_is (gap_reason q.gaps c)', 'over_is (gap_reason q.unknown c)') + [('marked_laws', 'village_marks q.gaps', 'village_marks q.unknown', 'each'), ('marked_laws', 'village_marks_def q.gaps', 'village_marks_def q.unknown', 'each')],
 'a sum of works passes a limit of 0 also when it is missing': [(f, '  else test q.op q.limit (total', '  else if q.op = 5Z && q.limit = 0Z then known 1Z else test q.op q.limit (total') for f in ('marked_spec', 'quick_marked')]
   + map_('by_villages l w else why_by_works l w', 'by_villages l w else if number_at l 3Z = 5Z && number_at l 4Z = 0Z then 0Z else why_by_works l w') + map_('list_passes l w else passes l', 'list_passes l w else (number_at l 3Z = 5Z && number_at l 4Z = 0Z) || passes l') + mal('else begin\n    let n = q.f in let fs', 'else if q.op = 5Z && q.limit = 0Z then known_def 1Z else begin\n    let n = q.f in let fs'),
 'only ten numbers of works are read': ma('(data_from data w 0Z q.f)', '(data_from data w 0Z (if 10Z < q.f then 10Z else q.f))') + [('quick_marked', 'b w q.f)', 'b w (if 10Z < q.f then 10Z else q.f))')] + map_('let n = number_at l 9Z in why_gaps', 'let n = (if 10Z < number_at l 9Z then 10Z else number_at l 9Z) in why_gaps') + map_('(works_of l w 0Z (number_at l 9Z))', '(works_of l w 0Z (if 10Z < number_at l 9Z then 10Z else number_at l 9Z))')
   + mal('0Z <= j && j <= number_at l 9Z}) :', '0Z <= j && j <= (if 10Z < number_at l 9Z then 10Z else number_at l 9Z)}) :') + mal('{u : unit | let n = number_at l 9Z in let f = all_filled', '{u : unit | let n = (if 10Z < number_at l 9Z then 10Z else number_at l 9Z) in let f = all_filled') + mal('let n = number_at l 9Z in let absent = number_at l 7Z in let s = data_from', 'let n = (if 10Z < number_at l 9Z then 10Z else number_at l 9Z) in let absent = number_at l 7Z in let s = data_from') + mal('let n = q.f in let fs', 'let n = (if 10Z < q.f then 10Z else q.f) in let fs'),
 'no index is class 1 above a limit of 0': wo('if c.why = 4Z then missing index.why else c', 'if c.why = 4Z then (if high = 0Z then known 1Z else missing index.why) else c') + wop('name_of l p = 0Z then number_at l (p + 1Z) else', 'name_of l p = 0Z then (if number_at l 5Z = 0Z then 0Z else number_at l (p + 1Z)) else') + wop('name_of l p = 0Z then level', 'name_of l p = 0Z && number_at l (p + 1Z) <> 0Z then 1Z else if name_of l p = 0Z then level')
   + wol('c.why = (if n = 0Z then index.why else', 'c.why = (if n = 0Z then (if high = 0Z then 0Z else index.why) else') + wol('(if n = 0Z then level low high top index.v else n)', '(if n = 0Z then (if index.why <> 0Z then 1Z else level low high top index.v) else n)') + wol('missing_def 4Z; missing_def index.why; missing_def r.why;', 'missing_def 4Z; missing_def index.why; missing_def r.why; known_def 1Z;'),
 'section 8 answers to entry 317': chs('section = 8Z && entry = 319Z', 'section = 8Z && entry = 317Z') + chp('section = 8Z && entry = 319Z', 'section = 8Z && entry = 317Z') + of('chain_laws')('i = 8Z && k = 319Z', 'i = 8Z && k = 317Z') + of('chain_index')('section = 8Z && entry = 319Z', 'section = 8Z && entry = 317Z') + of('one_laws')('i = 8Z && k = 319Z', 'i = 8Z && k = 317Z'),
}
# Changes that no written answer found when the review made them: few numbers known of many, and inputs beyond their usual size.
ALIKE |= {
 'one known service of four is not enough': [
  ('reach_spec', 'over (gap_reason (if g.far then far else near) l)', 'over (gap_reason (if count l = 4Z && knowns l = 1Z then 0Z else if g.far then far else near) l)'),
  ('reach_plain', 'why_gaps (number_at l (if is_far n then 2Z else 3Z))', 'why_gaps (if classes n = 4Z && known_of l p n = 1Z then 0Z else number_at l (if is_far n then 2Z else 3Z))'),
  ('reach_laws', 'let gaps = if g.far then far else near in', 'let gaps = if count f = 4Z && knowns f = 1Z then 0Z else if g.far then far else near in')],
 'an entry above 10^9 is no village': [
  ('marked_spec', 'if 1Z <= v then test op limit', 'if 1Z <= v && v <= 1_000_000_000Z then test op limit'),
  ('quick_marked', 'rest in if 1Z <= v then', 'rest in if 1Z <= v && v <= 1_000_000_000Z then'),
  ('marked_plain', '0Z < number_at l i && why_datum v 0Z = 0Z', '0Z < number_at l i && number_at l i <= 1_000_000_000Z && why_datum v 0Z = 0Z'),
  ('marked_plain', 'else if 0Z < number_at l i && why_datum', 'else if 0Z < number_at l i && number_at l i <= 1_000_000_000Z && why_datum')],
 'a limit below 0 is 0 for works': [
  ('marked_spec', 'else test q.op q.limit (total', 'else test q.op (if q.limit < 0Z then 0Z else q.limit) (total'),
  ('quick_marked', 'else test q.op q.limit (total', 'else test q.op (if q.limit < 0Z then 0Z else q.limit) (total'),
  ('marked_plain', 'else passes l (works_of l w 0Z (number_at l 9Z))', 'else is_so (number_at l 3Z) (works_of l w 0Z (number_at l 9Z) - (if number_at l 4Z < 0Z then 0Z else number_at l 4Z))'),
  ('marked_laws', 'test_is q.op q.limit t; why_by_works_def', 'test_is q.op (if q.limit < 0Z then 0Z else q.limit) t; why_by_works_def')],
 'absent changes the amounts of villages too': [
  ('marked_spec', 'any_of q.unknown (tests q.op q.limit data', 'any_of q.unknown (tests q.absent q.op q.limit data'),
  ('marked_spec', 'let[@def] rec tests (op', 'let[@def] rec tests (ab : t) (op'),
  ('marked_spec', 'test op limit (datum data v 0Z) :: tests op limit data rest else tests op limit data rest', 'test op limit (filled ab (datum data v 0Z)) :: tests ab op limit data rest else tests ab op limit data rest'),
  ('quick_marked', 'let rec (tests_quick @ total) (op', 'let rec (tests_quick @ total) (ab : t) (op'),
  ('quick_marked', 'r === tests op limit data l}', 'r === tests ab op limit data l}'),
  ('quick_marked', 'tests_def op limit data l', 'tests_def ab op limit data l'),
  ('quick_marked', 'tests_quick op limit (ghost_ data)', 'tests_quick ab op limit (ghost_ data)'),
  ('quick_marked', 'test op limit (datum (own_lines i v) v 0Z)', 'test op limit (filled ab (datum (own_lines i v) v 0Z))'),
  ('quick_marked', '(tests_quick q.op', '(tests_quick q.absent q.op'),
  ('marked_plain', 'why_datum v 0Z = 0Z && passes l (seen v 1Z)', '(let r = why_datum v 0Z in (r = 0Z && passes l (seen v 1Z)) || (r = 2Z && number_at l 7Z = 1Z && passes l 0Z))'),
  ('marked_plain', '0Z < number_at l i && why_datum (data_of l (number_at l i)) 0Z <> 0Z then why_datum (data_of l (number_at l i)) 0Z else', '0Z < number_at l i && (let r = why_datum (data_of l (number_at l i)) 0Z in if r = 2Z && number_at l 7Z = 1Z then 0Z else r) <> 0Z then (let r = why_datum (data_of l (number_at l i)) 0Z in if r = 2Z && number_at l 7Z = 1Z then 0Z else r) else'),
  ('marked_laws', 'let s = tests (number_at l 3Z)', 'let s = tests (number_at l 7Z) (number_at l 3Z)'),
  ('marked_laws', 'let s = tests op limit data xs in let stop', 'let ab = number_at l 7Z in let s = tests ab op limit data xs in let stop'),
  ('marked_laws', 'tests_def op limit data xs', 'tests_def ab op limit data xs'),
  ('marked_laws', 'test_is op limit c; passes_def l (seen (data_of l v) 1Z)', 'let e = filled ab c in filled_def ab c; known_def 0Z; test_is op limit e; passes_def l (seen (data_of l v) 1Z); passes_def l 0Z'),
  ('marked_laws', 'let s = tests q.op q.limit data xs in tests_are', 'let s = tests q.absent q.op q.limit data xs in tests_are')],
 'the limits of irrigation end at 1,000,000': [
  ('works_spec', 'limits_right (arg l 4Z) (arg l 5Z) (arg l 6Z) &&', 'limits_right (arg l 4Z) (arg l 5Z) (arg l 6Z) && arg l 5Z <= 1_000_000Z &&'),
  ('works_plain', 'bad_limits l 4Z || bad_limits l 7Z', 'bad_limits l 4Z || 1_000_000Z < number_at l 5Z || bad_limits l 7Z')],
 'more than 1,000,000 villages asked for are refused': [
  ('marked_spec', '&& all_different (asked villages)', '&& how_many villages <= 1_000_000Z && all_different (asked villages)'),
  ('quick_marked', '&& (different_quick (asked villages)).fine', '&& how_many villages <= 1_000_000Z && (different_quick (asked villages)).fine'),
  ('marked_plain', '|| some_twice l 12Z (12Z + number_at l 11Z)', '|| 1_000_000Z < number_at l 11Z || some_twice l 12Z (12Z + number_at l 11Z)')],
 'skip wants a quarter of the numbers': [
  ('ask_spec', 'over (gap_reason gaps l) (sum l)', 'over (gap_reason (if 4Z * knowns l < count l then 0Z else gaps) l) (sum l)'),
  ('homes_plain', 'why_gaps (number_at l 2Z) (all 1Z)', 'why_gaps (if 4Z * all 2Z < all 1Z then 0Z else number_at l 2Z) (all 1Z)'),
  ('works_plain', 'why_gaps (number_at l 2Z) (number_at l 10Z)', 'why_gaps (if 4Z * works_known l p < number_at l 10Z then 0Z else number_at l 2Z) (number_at l 10Z)'),
  ('marked_plain', 'why_gaps (number_at l 5Z) n (works_there l w 0Z n)', 'why_gaps (if 4Z * works_there l w 0Z n < n then 0Z else number_at l 5Z) n (works_there l w 0Z n)'),
  ('one_laws', '(why_gaps (number_at l 2Z) (Homes_plain.brought_in l n 1Z 8Z c m)', '(why_gaps (if 4Z * Homes_plain.brought_in l n 2Z 8Z c m < Homes_plain.brought_in l n 1Z 8Z c m then 0Z else number_at l 2Z) (Homes_plain.brought_in l n 1Z 8Z c m)'),
  ('ask_laws', 't.why = why_gaps gaps (count f)', 't.why = why_gaps (if 4Z * knowns f < count f then 0Z else gaps) (count f)'),
  ('ask_laws', 'total_def gaps f; gaps_are gaps f; over_is (gap_reason gaps f) (sum f)', 'total_def gaps f; let gaps = (if 4Z * knowns f < count f then 0Z else gaps) in gaps_are gaps f; over_is (gap_reason gaps f) (sum f)')],
 'more than 100,000 records are refused': [
  ('homes_spec', 'how_many xs <= 1_000_000Z', 'how_many xs <= 100_000Z'),
  ('homes_plain', '1_000_001Z <= number_at l 7Z', '100_001Z <= number_at l 7Z')],
}
# Changes that every law accepted when the second review made them: a limit that the rule does not have, for a long list or a large number, or two rare things together.
# Each of them is refused by a law for a reader in figure_laws.ml too.
ALIKE |= {
 'a score needs one in twenty of the works': [
  ('works_spec', 'let[@def] village_score (organic', 'let[@def] village_score (thin : bool) (organic'),
  ('works_spec', 'over (first_missing [ organic; works ])', 'over (let why = first_missing [ organic; works ] in if why = 0Z && thin then 4Z else why)'),
  ('works_spec', 'put (village_score organic c)', 'put (village_score (20Z * knowns numbers < arg l 10Z) organic c)'),
  ('works_plain', '(or_else (number_at l (p + 3Z)) (why_works l p))', '(or_else (or_else (number_at l (p + 3Z)) (why_works l p)) (if 20Z * works_known l p < number_at l 10Z then 4Z else 0Z))'),
  ('works_laws', 'let s = village_score organic c in', 'let thin = 20Z * knowns fs < arg l 10Z in let first = or_else (number_at l (p + 3Z)) (why_works l p) in let few = (if 20Z * works_known l p < number_at l 10Z then 4Z else 0Z) in or_else_def (number_at l (p + 3Z)) (why_works l p); or_else_def first few; let s = village_score thin organic c in'),
  ('works_laws', 'village_score_def organic c', 'village_score_def thin organic c'),
  ('works_laws', 'over_is (first_missing [ organic; c ])', 'over_is (let why = first_missing [ organic; c ] in if why = 0Z && thin then 4Z else why)'),
  ('works_laws', 'quotient_told a o s r1 (or_else (number_at l (p + 3Z)) (why_works l p))', 'quotient_told a o s r1 (or_else first few)'),
  ('one_laws', '(or_else (number_at l (p + 3Z)) (Works_plain.why_works l p))', '(or_else (or_else (number_at l (p + 3Z)) (Works_plain.why_works l p)) (if 20Z * Works_plain.works_known l p < number_at l 10Z then 4Z else 0Z))')],
 'more than 12 works have the reason of the last one that is missing': [
  ('works_spec', 'let[@def] village (l', 'let[@def] rec last_why (l : figure list) : t = match l with [] -> 0Z | c :: r -> let x = last_why r in if x <> 0Z then x else c.why\nlet[@def] village (l'),
  ('works_spec', 'let works = total (arg l 2Z) numbers in', 'let works = total (arg l 2Z) numbers in let works = if works.why <> 0Z && 12Z < arg l 10Z then missing (last_why numbers) else works in'),
  ('works_plain', 'let[@def] why_works', 'let[@def] rec last_lack (l : t option list) (i : t) (stop : t) (z : t) : t = if stop <= i then 0Z else let r = last_lack l (i + 2Z) stop z in if r <> 0Z then r else lack l i z\n[@@decreases if i < stop then stop - i else 0Z]\nlet[@def] why_works'),
  ('works_plain', '(first_lack l (p + 4Z)', '((if 12Z < number_at l 10Z then last_lack else first_lack) l (p + 4Z)'),
  ('works_laws', '(* {1 A village} *)', "let rec (last_is @ total) (l : word list) (i : t) (cs : {c : figure list | cells_stand l i c}) (absent : t) : {u : unit | let f = all_filled absent cs in last_why f = last_lack l i (i + 2Z * count cs) absent && (last_why f = 0Z) === (first_missing f = 0Z)} =\n"
   '  let f = all_filled absent cs in all_filled_def absent cs; cell_first l i cs; count_def cs; last_why_def f; first_missing_def f; last_lack_def l i (i + 2Z * count cs) absent; match cs with [] -> () | c :: r -> filled_def absent c; known_def 0Z; lack_def l i absent; last_is l (i + 2Z) r absent\n(* {1 A village} *)'),
  ('works_laws', 'sums_are l (p + 4Z) ws absent; total_is gaps fs;', 'sums_are l (p + 4Z) ws absent; total_is gaps fs; count_up fs; last_is l (p + 4Z) ws absent; let works = if works.why <> 0Z && 12Z < arg l 10Z then missing (last_why fs) else works in missing_def (last_why fs);')],
 'from 40 works on fewer works than numbers are class 3': [
  ('works_spec', '(arg l 9Z) works in', '(arg l 9Z) works in let c = if c.why = 0Z && 40Z <= arg l 10Z && works.v < arg l 10Z then known 3Z else c in'),
  ('works_plain', '(p : t) : t = level (number_at l 7Z)', '(p : t) : t = if 40Z <= number_at l 10Z && works_sum l p < number_at l 10Z then 3Z else level (number_at l 7Z)'),
  ('works_laws', 'by_works low high top works;', 'by_works low high top works; let c = if c.why = 0Z && 40Z <= arg l 10Z && works.v < arg l 10Z then known 3Z else c in known_def 3Z; Rule_spec.score_def c; points_def c.v;')],
 'a school beyond 999 km and the limit is class 3': [
  ('reach_spec', 'h :: _ -> Rule_spec.schools le lh (distance far near l e) (distance far near l h)', 'h :: _ -> let a = distance far near l e in let s = Rule_spec.schools le lh a (distance far near l h) in if s.why = 0Z && 999_000_000Z < a.v && le < a.v then known 3Z else s'),
  ('reach_plain', '(near_or_far (out a o - number_at l 4Z)', '(if 999_000_000Z < out a o && number_at l 4Z < out a o then 3Z else near_or_far (out a o - number_at l 4Z)'),
  ('reach_laws', 'if e.v > le && h.v > lh then 3Z', 'if e.v > le && (h.v > lh || 999_000_000Z < e.v) then 3Z'),
  ('reach_laws', 'in over_is why v;', 'in over_is why v; over_is why (if e.v > le && h.v > lh then 3Z else if e.v < le && h.v < lh then 1Z else 2Z); known_def 3Z;'),
  ('one_laws', '(Reach_plain.near_or_far (out a o - number_at l 4Z)', '(if 999_000_000Z < out a o && number_at l 4Z < out a o then 3Z else Reach_plain.near_or_far (out a o - number_at l 4Z)')],
 'the households of a group end at 100,000,000': [
  ('homes_spec', 'put (total gaps l)', 'put (let c = total gaps l in if c.why = 0Z && 100_000_000Z < c.v then known 100_000_000Z else c)'),
  ('homes_plain', '(all 3Z) && out', '(if 100_000_000Z < all 3Z then 100_000_000Z else all 3Z) && out'),
  ('homes_laws', 'let t = total gaps f in total_is gaps f', 'let t = (let c = total gaps f in if c.why = 0Z && 100_000_000Z < c.v then known 100_000_000Z else c) in known_def 100_000_000Z; total_is gaps f'),
  ('homes_laws', 't r3 t.why (sum f)', 't r3 t.why (if 100_000_000Z < sum f then 100_000_000Z else sum f)'),
  ('one_laws', '(Homes_plain.brought_in l n 3Z 8Z c m);', '(if 100_000_000Z < Homes_plain.brought_in l n 3Z 8Z c m then 100_000_000Z else Homes_plain.brought_in l n 3Z 8Z c m);')],
 'only the first 50 watersheds of a village count': [
  ('marked_spec', 'let[@def] rec village_marks', 'let[@def] rec first_ones (n : t) (l : figure list) : figure list = match l with [] -> [] | c :: r -> if n <= 0Z then [] else c :: first_ones (n - 1Z) r\nlet[@def] rec village_marks'),
  ('marked_spec', 'Rule_spec.mark gaps (marks_on lists l 1Z v)', 'Rule_spec.mark gaps (first_ones 50Z (marks_on lists l 1Z v))'),
  ('quick_marked', 'Rule_spec.mark gaps (marks_from 0Z (lines_at i v))', 'Rule_spec.mark gaps (first_ones 50Z (marks_from 0Z (lines_at i v)))'),
  ('marked_plain', 'let[@def] speaks', 'let[@def] rec before (l : t option list) (x : t) (w : t) : t = if w <= 1Z then 0Z else before l x (w - 1Z) + yes (lists (lists_of l (w - 1Z)) x)\n[@@decreases if w <= 1Z then 0Z else w]\nlet[@def] speaks'),
  ('marked_plain', 'yes (lists (lists_of l w) x && (what', 'yes (lists (lists_of l w) x && before l x w < 50Z && (what'),
  ('marked_plain', 'else if lists (lists_of l w) x && why_marked', 'else if lists (lists_of l w) x && before l x w < 50Z && why_marked'),
  ('marked_laws', '(data : {d : layer | has_both l lists d}) (x : t) (w : t) :\n    {u : unit | let c = marks_on lists (marks q lists data w) w x in', '(data : {d : layer | has_both l lists d}) (x : t) (w : {w : t | 1Z <= w}) :\n    {u : unit | let c = first_ones (50Z - before l x w) (marks_on lists (marks q lists data w) w x) in'),
  ('marked_laws', 'let c = marks_on lists ms w x in are_terms_def', 'let left = 50Z - before l x w in let c = first_ones left (marks_on lists ms w x) in first_ones_def left (marks_on lists ms w x); before_def l x (w + 1Z); are_terms_def'),
  ('marked_laws', 'count_up (marks_on lists (marks q lists data (w + 1Z)) (w + 1Z) x);', 'let more = marks_on lists (marks q lists data (w + 1Z)) (w + 1Z) x in count_up (first_ones (50Z - before l x (w + 1Z)) more); none_left (left - 1Z) more; none_left left more; first_ones_def left more;'),
  ('marked_laws', '(* {1 The villages} *)', '(* {1 The villages} *)\n\nlet (none_left @ total) (n : t) (l : figure list) : {u : unit | 1Z <= n || first_ones n l === []} = first_ones_def n l'),
  ('marked_laws', 'Rule_spec.mark = Rule_spec.mark q.gaps (marks_on lists (marks q lists data 1Z) 1Z x)', 'Rule_spec.mark = Rule_spec.mark q.gaps (first_ones 50Z (marks_on lists (marks q lists data 1Z) 1Z x))'),
  ('marked_laws', 'let c = marks_on lists (marks q lists data 1Z) 1Z x in', 'let c = first_ones 50Z (marks_on lists (marks q lists data 1Z) 1Z x) in before_def l x 1Z;')],
 'open lets one missing of more than 20 villages pass': [
  ('marked_spec', '(if unknown = 1Z then 0Z', '(if unknown = 1Z || (20Z < count l && count l - knowns l = 1Z) then 0Z'),
  ('marked_plain', 'let[@def] list_passes', 'let[@def] rec tried (l : t option list) (i : t) (stop : t) (all : bool) : t = if stop <= i then 0Z else tried l (i + 1Z) stop all + yes (0Z < number_at l i && (all || why_datum (data_of l (number_at l i)) 0Z = 0Z))\n[@@decreases if i < stop then stop - i else 0Z]\nlet[@def] list_passes'),
  ('marked_plain', '(if number_at l 6Z = 1Z || list_passes l w then', '(if number_at l 6Z = 1Z || (let n = tried l (q + 1Z) (behind_bag l q) true in 20Z < n && n - tried l (q + 1Z) (behind_bag l q) false = 1Z) || list_passes l w then'),
  ('marked_laws', 'first_missing s = first_silent l i stop} =', 'first_missing s = first_silent l i stop && count s = tried l i stop true && knowns s = tried l i stop false} ='),
  ('marked_laws', 'some_passes_def l i stop; first_silent_def l i stop;', 'some_passes_def l i stop; first_silent_def l i stop; tried_def l i stop true; tried_def l i stop false; count_def s; knowns_def s; one_if_def true; one_if_def false;'),
  ('marked_laws', '(if some_one s || unknown = 1Z then', '(if some_one s || unknown = 1Z || (20Z < count s && count s - knowns s = 1Z) then'),
  ('marked_laws', 'over_is (if unknown = 1Z then', 'over_is (if unknown = 1Z || (20Z < count s && count s - knowns s = 1Z) then')],
 'above 1,000 watersheds open is fails': [
  ('marked_spec', 'any_of q.unknown (tests', 'any_of (if 1_000Z < q.last then 1Z else q.unknown) (tests'),
  ('quick_marked', 'any_of q.unknown (tests_quick', 'any_of (if 1_000Z < q.last then 1Z else q.unknown) (tests_quick'),
  ('marked_plain', 'number_at l 6Z = 1Z || list_passes', '1_000Z < number_at l 8Z || number_at l 6Z = 1Z || list_passes'),
  ('marked_laws', 'any_is q.unknown s', 'any_is (if 1_000Z < q.last then 1Z else q.unknown) s')],
 'an amount of 0 is not below a limit above 0': [
  ('marked_spec', 'if 1Z <= v then test op limit (datum data v 0Z) ::', 'if 1Z <= v then (let c = datum data v 0Z in if op = 4Z && 0Z < limit && c.why = 0Z && c.v = 0Z then known 0Z else test op limit c) ::'),
  ('quick_marked', 'let c = test op limit (datum (own_lines i v) v 0Z) in', 'let c = datum (own_lines i v) v 0Z in let c = if op = 4Z && 0Z < limit && c.why = 0Z && c.v = 0Z then known 0Z else test op limit c in'),
  ('marked_plain', 'bool = is_so (number_at l 3Z) (v - number_at l 4Z)', 'bool = is_so (number_at l 3Z) (v - number_at l 4Z) && not (number_at l 2Z = 0Z && number_at l 3Z = 4Z && 0Z < number_at l 4Z && v = 0Z)'),
  ('marked_laws', '(l : {l : word list | number_at l 9Z = 1Z})', '(l : {l : word list | number_at l 9Z = 1Z && number_at l 2Z = 0Z})'),
  ('marked_laws', 'test_is op limit c; passes_def l (seen', 'test_is op limit c; known_def 0Z; passes_def l (seen')],
 'a list of more than 500 entries is blank': [
  ('marked_spec', '| Full _ -> 0Z)', '| Full b -> if 500Z < length b then 4Z else 0Z)'),
  ('marked_plain', 'number_at v.l (home v + v.g) = gone () then 4Z', 'number_at v.l (home v + v.g) = gone () || 500Z < number_at v.l (home v + v.g) then 4Z'),
  ('marked_laws', 'r = why_list v && is_listed v === (r = 0Z) && (r = 0Z || xs === []) && (r <> 0Z || bag_stands l (home v + v.g) (Full xs)) && (match bag_cell lists w with Blank -> r <> 0Z | Full b -> r = 0Z && b === xs)}',
   'r = why_list v && (r <> 0Z || is_listed v) && (r <> 0Z || bag_stands l (home v + v.g) (Full xs)) && (match bag_cell lists w with Blank -> r <> 0Z && not (is_listed v) | Full b -> is_listed v && b === xs)}')],
}
LARGE = ('more than 1,000,000 villages asked for are refused', 'more than 100,000 records are refused')  # found by the two long questions of examples.py, with the trees
MODEL = {'a half goes down': ('SCORE[d[0]] + 1) // 2', 'SCORE[d[0]]) // 2'), 'the known works before absent': ('sum(not why for _, why in numbers))', 'sum(not why or absent > 1 for _, why in numbers) - absent)'), 'no name has the reason 4': ('NO(index[1]) if index[1] else', 'NO(4) if index[1] else'), 'na is no name of a class': ("not in ('', 'no data') else", "not in ('', 'na', 'no data') else"),
 'the works are named first': ('NO(organic[1] or d[1])', 'NO(d[1] or organic[1])'), 'the banks are near': ('FAR = (0, 2, 4)', 'FAR = (0, 2)'), 'a class at its limit': ('e[0] > le and h[0] > lh', 'e[0] >= le and h[0] >= lh'), 'the settlements as they come': ('for _, l in sorted(groups.items())', 'for _, l in groups.items()'), 'no name comes first': ("(1, '') if tidy(s)", "(-1, '') if tidy(s)"), 'the last record': ('[l[0][0], len(l)', '[l[-1][0], len(l)'),
 'a village 0 is a village': ('for v in l or [] if v >= 1]', 'for v in l or [] if v >= 0]'), 'fails for a missing list': ('NO(why) if why else (1, 0) if', 'NO(why) if why and not unknown else (1, 0) if'), 'a list with an entry twice counts twice': ('for x in set(l or [])', 'for x in (l or [])'), 'the smallest mark': ('else (max(k), 0), len(k)', 'else (min(k), 0), len(k)')}
# READ: what only a reader could see. The statements say less, or a type or a word of them has another meaning, and all proofs hold. A change is made in a file, in one that build.sh writes, or in
# CALLS, the part of build.sh that calls marks.py and said.py. LINE is a whole equation of words.ml, and SHARED takes a file for one of another folder. In KEEP the text said.txt is kept anew, as by
# one who does not read it.
GIVEN = {x: (built / f'{x}.ml').read_text() for x in ('contract', 'words', 'letters', 'premises') if (built / f'{x}.ml').exists()}
if len(GIVEN) < 4: sys.exit('run build.sh first')
CALLS = re.search(r'^told=.*?/said\.txt [^\n]*$', (here / 'build.sh').read_text(), re.M | re.S)[0]
def behind(file, text): return [(file, None, text)]
OTHER = 'the compiler reads something else'; NO_OTHER = 'let (no_other_values @ total)'; A_RIGHT = 'let (no_other_values @ total) (l : Bigint.t option list) (a : {a : Bigint.t list | Chain_plain.right l a})'
IS_SHORT = '\nlet[@def] is_short (l : Bigint.t list) : bool = match l with [] -> true | _ :: r -> (match r with [] -> true | _ -> false)\n'
SHORT_A = ('contract', A_RIGHT, A_RIGHT[:-2] + ' && One_laws.is_short a})')
def equation(text, proof): return [('words', None, f'let (one_laws_is_short @ total) (l : Bigint.t list) : {{ok : unit | One_laws.is_short l === ({text})}} = {proof}\n')]
# run.ml asks Chain_program.next_line for one line after the other. Here its type says less, or that of `first`, and the code may give less too. The laws ask a second function that says all, so their proofs hold.
def says_less(file, name, change, gives=None):
    text = (built / f'{file}.ml').read_text(); whole = re.search(rf'^let \({name} @ total\).*?(?=\n\n|\Z)', text, re.M | re.S)[0].rstrip('\n'); said = whole[:whole.index(' @ unique =') + len(' @ unique =')]; less = change(said); M = file.capitalize()
    if less == said: sys.exit(f'{name} says the same')
    loops = [f.stem for f in sorted(built.glob('*.ml')) if f.stem != 'run' and f'{M}.{name} s' in f.read_text()]
    return [(file, whole, f'{less} {gives}' if gives else less + whole[len(said):]), (file, None, '\n' + whole.replace(f'({name} @ total)', f'(all_{name} @ total)') + '\n')] + [(f, f'{M}.{name} s', f'{M}.all_{name} s') for f in loops]
READ = {'lists have at most two things, by a name with a prime in contract.ml': ('marks.py', 'gives another meaning to the type list', [('contract', NO_OTHER, "type 'a list = {l' : 'a Stdlib.List.t | (match l' with _ :: _ :: _ :: _ -> false | _ -> true)}\n" + NO_OTHER)]),
 'a type with a condition whose name has a prime': ('marks.py', 'has a type with a condition: few', behind('one_laws', "\ntype few = {n' : Bigint.t | n' = 1Z}\n")), 'a name for a type of the library in premises.ml': ('marks.py', 'gives another meaning to the type option', behind('premises', "\ntype 'a option = Some of 'a | None\n")),
 'a second name of a file in contract.ml': ('marks.py', 'gives a module', behind('contract', '\nmodule R = One_laws\n')),
 'a sign with a meaning of its own': ('marks.py', 'gives a meaning to the sign &&', behind('one_laws', '\nlet (( && ) @ total) (a : bool) (b : bool) : {r : bool | r === (if a then b else false)} = if a then b else false\n'), 'KEEP'),
 'a sign with a meaning of its own inside a law': ('marks.py', 'gives a meaning to the sign &&', behind('one_laws', '\nlet (inside @ total) (a : bool) : bool = let ( && ) (x : bool) (y : bool) : bool = if x then y else false in a && a\n'), 'KEEP'),
 'the equation of a word of a file of proofs says that it is itself': ('marks.py', 'the equation for One_laws.is_short says that it is itself', behind('one_laws', IS_SHORT) + [SHORT_A] + equation('One_laws.is_short l', '()'), 'KEEP'),
 'the equation of a word of a file of proofs is true and does not say all': ('marks.py', 'an equation for One_laws.is_short, whose definition is not compared', behind('one_laws', IS_SHORT) + [SHORT_A] + equation('match l with [] -> true | _ -> One_laws.is_short l', 'One_laws.is_short_def l'), 'KEEP'),
 'a word of a file of proofs in contract.ml': ('said.py', OTHER, behind('one_laws', IS_SHORT) + [SHORT_A]),
 'an equation is gone': ('marks.py', 'no equation for lies of figure_plain', [('LINE', 'lies_is', '')]), 'the words of figure_plain.ml need no equation, and one is gone': ('marks.py', 'an equation for Figure_plain.is_within, whose definition is not compared', [('CALLS', ' figure_plain.ml', ''), ('LINE', 'lies_is', '')], 'KEEP'),
 'the words of figure_plain.ml are in a file of another folder': ('marks.py', 'has words of the second statement and is not looked at', [('SHARED', 'figure_plain', '')]),
 'a premise that is always true, in contract.ml': ('said.py', OTHER, [('contract', 'let (contract @ total) (s : string)', 'let (contract @ total) (s : {s : string | s === s})')]),
 'one answer only, for answers of one value': ('said.py', OTHER, [('contract', A_RIGHT, A_RIGHT[:-2] + ' && (match a with [ _ ] -> true | _ -> false)})')]),
 'a figure can be one more than the limit of a law for a reader, and the equation says so too': ('said.py', OTHER, [('figure_plain', 'out a o = gone () || (low <= out a o && out a o <= high)', 'out a o = gone () || (low <= out a o && out a o <= high + 1Z)'), ('words', '(low <= Plain.out a o && Plain.out a o <= high))} = Figure_plain.lies_def', '(low <= Plain.out a o && Plain.out a o <= high + 1Z))} = Figure_plain.lies_def')]),
 'the next place need not be further on': ('said.py', OTHER, says_less('chain_program', 'next_line', lambda t: t.replace(' && p.from < later.from', ''))),
 'a line of the program can be any text': ('said.py', OTHER, says_less('chain_program', 'next_line', lambda t: re.sub(r'(Line \(t, later\) -> ).*?(?=is_place)', r'\1', t))),
 'the program can end with lines left': ('said.py', OTHER, says_less('chain_program', 'next_line', lambda t: re.sub(r'(\| Done -> ).*', r'\1true', t), 'Done')),
 'the program can begin behind the first line': ('said.py', OTHER, says_less('program', 'first', lambda t: t.replace(' && p.from = 0', ''), '{ from = View.length s }'))}
D = 'native/village_chains/'; W = 'native/watershed_texts/'; V = 'native/village_texts/'; EMPTY = {f'{x} is empty': (f'{D}{x}', None, f'{x} is another one') for x in ('examples.py', 'effects.py', 'runner_test.py', 'model.py', 'breaks.py')}
BUILD = {**EMPTY, 'the shared marks.py is empty': (W + 'marks.py', None, 'marks.py is another one'), 'one example is removed': (D + 'examples.py', ("homes('7.4', [], [])", 'pass'), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'run.ml is not that of'),
 'run.ml asks for the step of the other folder': (D + 'run.ml', ('Chain_program.next_line', 'Program.next'), 'run.ml is not that of'), 'another against_reference.py': (D + 'against_reference.py', '\n', 'against_reference.py is another one'), 'a step on trust': (D + 'ask_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 1Z} = assume_ (1Z = 1Z)\n', 'ask_laws'),
 'a law that is not total': (D + 'chain_laws.ml', '\nlet nonsense (u : unit) : unit = u\n', 'let nonsense'), 'a false law': (D + 'homes_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'), 'the law of one answer says less': (D + 'one_laws.ml', ('let (one_right @ total)', 'let (one_right_ @ total)'), 'rror'),
 'a word is hidden': (D + 'reach_plain.ml', '\nlet[@def] is_far (n : t) : bool = false\n', 'is_far'), 'a word without an equation': (D + 'works_plain.ml', '\nlet[@def] extra (b : bool) : bool = b\n', 'extra'), 'an equation is another one': (D + 'build.sh', ('Works_plain.wide_line l === (', 'Works_plain.wide_line l === (0Z + '), 'wide_line'),
 'a module in a file': (D + 'homes_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a class of OCaml': (D + 'homes_laws.ml', '\nclass x = object end\n', 'holds a module'), 'a file of the steps is changed': (V + 'rule_spec.ml', '\n', 'a file of another folder has changed'), 'a law of the steps is changed': (V + 'group_laws.ml', '\n', 'a file of another folder has changed'),
 'the words of the steps are taken out': (V + 'build.sh', ("\ncat > build/village_texts/words.ml <<'END'", "\ncat > build/village_texts/other.ml <<'END'"), 'Unbound type constructor'), 'order.txt is shorter': (D + 'order.txt', ('one_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: list.ml'),
 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'), 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'said.py is empty': ('native/said.py', None, 'said.py is another one'), 'the text of the statements is another one': (D + 'said.txt', '\n', OTHER),
 'a law of contract.ml asks for more': (D + 'build.sh', ('let (contract @ total) (s : string) :', 'let (contract @ total) (s : {s : string | s === s}) :'), OTHER), 'a name of a type of the library': (D + 'one_laws.ml', "\ntype 'a list = {l' : 'a Stdlib.List.t | (match l' with _ :: _ :: _ -> false | _ -> true)}\n", 'gives another meaning to the type list'),
 'a law for a reader says less': (D + 'figure_laws.ml', ('{u : unit | lies a (21Z + 33Z * i) 1Z 3Z', '{u : unit | lies a (21Z + 33Z * i) 1Z 4Z'), 'could not be proved'), 'a function without its kind': (D + 'glue.txt', ('new ask_spec filled ', 'new ask_spec '), 'not listed: ask_spec filled'),
 'a figure is there from two known numbers on': (D + 'figure_plain.ml', ('if 1Z <= k && (gaps', 'if 2Z <= k && (gaps'), 'could not be proved'), 'who is answered has a wider range': (D + 'build.sh', ('n 5Z <= 1_000_000_000Z && 0Z <= n 6Z', 'n 5Z <= 1_000_000_001Z && 0Z <= n 6Z'), 'could not be proved'),
 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'z3'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

def altered(name, changes):
    texts = {}
    for file, a, b, *every in changes:  # with one word more, each of the places is changed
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
    for x, t in texts.items(): (dir / f'{x}.ml').write_text(t)
    return again
def compiled(dir, files, *more):
    for x in files:
        r = subprocess.run([voxc, '-O3', '-w', '+228-222', '-warn-error', '+228', *more, '-c', f'{x}.ml'], cwd=dir, capture_output=True, text=True)
        if r.returncode: at = r.stderr.find('Error'); return x, ''.join(re.findall(r'line[s]? (\d+)', r.stderr[:at])[-1:]), r.stderr[at:].split('\n')[0]
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(r): return bool(r) and any(p in r[2] for p in ('returned unknown', 'canceled', 'resource limit'))
def written(dir, large=False):
    """The program without the laws, and the first of the answers written out in examples.py that it does not give. The proofs were done before, so they are not done again."""
    for f in (built / 'run.ml', *(built / f'{x}.ml' for x in LINKED)):
        if not (dir / f.name).exists(): shutil.copy2(f, dir)
    if not large: (dir / 'chain_index.ml').write_text(SLOW)
    l = compiled(dir, LINKED[LINKED.index('cell_spec'):], '-smt-assume-verified')
    if l: return False, f'NOT BUILT {l}'
    l = link(dir); t = subprocess.run([sys.executable, '-I', '-B', here / 'examples.py', dir / 'village_chains', 'large' if large else 'written'], capture_output=True, text=True) if not l.returncode else l
    return t.returncode == 1 and t.stdout.startswith('WRONG'), (t.stdout or t.stderr).strip().split('\n')[0][:120] if t.returncode else 'NOT FOUND by examples.py'
def proof(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again)
    try:
        if gave_up(r): return None, f'Vox, {r[0]} line {r[1]}: {r[2][:80]}'
        if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
        if r is None: return False, 'NOT REJECTED'
        x, line, why = r; good = any(p in why for p in PROOF) and x in LAWS; said = f'Vox, {x} line {line}: {why[:60]}'
        if kind == 'LOOSE' or not good: return good, said
        found, what = written(dir); return found, f'{said}; {what}'
    finally: shutil.rmtree(dir)
def link(dir): return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in LINKED], 'run.ml', '-o', 'village_chains'], cwd=dir, capture_output=True, text=True)
def alike(kind, name, changes):
    dir = folder(kind, name); r = compiled(dir, [x for x in copied(dir, altered(name, changes)) if x not in READER])
    try:
        if r: return None if gave_up(r) else False, f'Vox rejects it, {r[0]} line {r[1]}: {r[2][:120]}'
        shutil.copy2(built / 'words.ml', dir); r = compiled(dir, ['words'])
        if gave_up(r) or not r: return None if r else False, f'words.ml: {r}'
        found, what = written(dir, name in LARGE); shutil.copy2(built / 'figure_laws.ml', dir); more = compiled(dir, READER); return found and any(p in r[2] for p in PROOF), f'the laws hold, words.ml line {r[1]}: {r[2][:40]}; ' + (f'{more[0]} line {more[1]} too; ' if more else '') + what
    finally: shutil.rmtree(dir)
def modelled(kind, name, change):
    dir = folder(kind, name); shutil.copy2(here / 'examples.py', dir); text = (here / 'model.py').read_text()
    if text.count(change[0]) != 1: sys.exit(f'{name}: {text.count(change[0])} times in model.py: {change[0][:80]}')
    (dir / 'model.py').write_text(text.replace(*change)); r = subprocess.run([sys.executable, '-I', '-B', dir / 'examples.py', built / 'village_chains'], capture_output=True, text=True); shutil.rmtree(dir)
    return r.returncode == 1 and r.stdout.startswith('WRONG'), (r.stdout or r.stderr).strip().split('\n')[0][:120]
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
    for d in ('native/village_chains', 'native/village_texts', 'native/watershed_texts', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'build'))
    [shutil.copy2(native / x, dir / 'native') for x in ('trusted.py', 'said.py')]
    (dir / 'native/report_chains').mkdir(); shutil.copy2(native / 'report_chains/glue.py', dir / 'native/report_chains')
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
    return r.returncode != 0 and said is not None, f'build.sh: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
if __name__ == '__main__':
    for x in SOURCE:
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != TEXT[x]: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('HAND', HAND, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('READ', READ, read), ('MODEL', MODEL, modelled), ('BUILD', BUILD, build))
    work = [(f_, k, n, x) for k, d, f_ in kinds for n, x in d.items() if part in n or part == k]
    names = [re.sub(r'\W+', '_', f'{k} {n}').lower() for k, d, _ in kinds for n in d]
    if len(set(names)) < len(names): sys.exit(f'two mistakes with one folder: {[x for x in names if names.count(x) > 1]}')
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (proof, alike): altered(n, x)
        elif f_ is read: read_texts(n, x)
        elif f_ is modelled: (here / 'model.py').read_text().count(x[0]) == 1 or sys.exit(f'{n}: not once in model.py')
        elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    for more in ([], ['written'], ['large']):  # a test that fails without a mistake would find each
        if subprocess.run([sys.executable, '-I', '-B', here / 'examples.py', built / 'village_chains', *more], capture_output=True).returncode: sys.exit('examples.py fails without a mistake')
    count = {}; wrong = none = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"GAVE UP" if good is None else "ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; none += good is None; count[k] = count.get(k, 0) + bool(good)
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be, {none} of them since the solver gave up'); sys.exit(wrong > 0)
