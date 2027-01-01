"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file of laws has to fail. Then the program is built with the mistake and without the laws, as if
every statement had it, and the answers that are written out in examples.py have to find it, without model.py.
HAND: the same, in what native/watershed_texts hands from one step to the next. Its own breaks.py plants the mistakes inside of the steps.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition, in the second statement and in laws that say the same words. All laws hold but, for some, those for a reader in figure_laws.ml. words.ml of build.sh, which has the text of the second
statement, has to fail in a proof, and the answers that are written out in examples.py have to find it.
READ: in the statements or in a type or a word of one, so that they say less, or could. All proofs hold. marks.py or said.py has to refuse it with the words that are given.
MODEL: in model.py alone. examples.py has to find it with the program as it is.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
run.ml is that of native/watershed_texts but for its name, and its mistakes are planted there.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false.
GAVE UP: the solver ended a step without an answer. Then no law has refused the change, so this counts as not as it should be, for a harmless change too."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/report_chains'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CHECKED = [f for f in FILES if not f.startswith(('vox/', 'zones/'))]
SOURCE = {pathlib.Path(f).name: (native / f'{f}.ml' if '/' in f else here / f'{f}.ml') for f in CHECKED} | {'run': here / 'run.ml'}; TEXT = {m: f.read_text() for m, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
st, sl, sp, fi, qu, slp, spp, fip, rup, sll, spl, fil = map(of, ('steps_spec', 'slopes_spec', 'spells_spec', 'fish_spec', 'question_spec', 'slopes_plain', 'spells_plain', 'fish_plain', 'rule_plain', 'slopes_laws', 'spells_laws', 'fish_laws'))
gr, ma, ro, stl = map(of, ('grid_spec', 'marked_spec', 'rows_spec', 'steps_laws'))
READER = ['figure_laws']  # the laws on how the figures lie
LAWS = [m for m in ALL[ALL.index('text_laws'):] if 'plain' not in m]
R = '{ top = nearest e.top e.under; under = 1Z; lack = e.lack }'; NEAR = lambda file, before: [(file, before, 'let[@def] near (e : exact) : exact = ' + R + '\n' + before)]
MILLIONTHS = lambda file, before: [(file, before, 'let[@def] near (e : exact) : exact = { top = nearest (1_000_000Z * e.top) e.under; under = 1_000_000Z; lack = e.lack }\n' + before)]
BOTH = {
 # Section 2
 'a missing line is never 0': st('absent = 1Z && c.why = 2Z', 'absent = 2Z && c.why = 2Z'), 'a missing line is always 0': st('absent = 1Z && c.why = 2Z', 'c.why = 2Z'), 'every missing share is 0': st('absent = 1Z && c.why = 2Z', 'absent = 1Z && c.why <> 0Z'), 'a missing layer is 0 and a missing line not': st('c.why = 2Z', 'c.why = 1Z'),
 'a missing line is 0 for the weight too': sl('= if n <= 0Z then [] else weight_of whole l :: weights_of whole (n - 1Z)', '= if n <= 0Z then [] else weight_of whole (all_read 1Z (pick 0Z 1Z 3Z l)) :: weights_of whole (n - 1Z)'), 'a missing line is not 0 in the farmland': sl('(all_read absent (pick first 1Z 4Z l))', '(pick first 1Z 4Z l)'), 'a missing line is not 0 in the shares': sl('= all_read absent (pick at 17Z n l)', '= pick at 17Z n l'),
 'the farmland of all four crops': sl('when single = 1Z -> kharif :: rest', 'when single = 2Z -> kharif :: rest'), 'the crop in kharif is left out': sl('match l with kharif :: _ :: rest when single = 1Z -> kharif :: rest', 'match l with _ :: outside :: rest when single = 1Z -> outside :: rest'), 'single = 0 leaves it out': sl('when single = 1Z', 'when single = 0Z'),
 'the slopes leave out a crop too': sl('farmland absent 0Z 6Z n l', 'farmland absent single 6Z n l'), 'the plains never leave out a crop': sl('farmland absent single 13Z n l', 'farmland absent 0Z 13Z n l'), 'three crops of four places': sl('(pick first 1Z 4Z l)', '(pick first 1Z 3Z l)'), 'the farmland begins at the trees': sl('farmland absent 0Z 6Z n l', 'farmland absent 0Z 5Z n l'),
 'the farmland of the plains from the slopes': sl('farmland absent single 13Z n l', 'farmland absent single 6Z n l'), 'the farmland of the watershed before': sl('single first (n - 1Z) (cells_behind 17Z l)', 'single first (n - 1Z) l'),
 'the farmland is at most the whole land': sl('let[@def] farm (absent : t) (single : t) (first : t) (l : cell list) : cell = whole_of (crops_of single (all_read absent (pick first 1Z 4Z l)))', 'let[@def] farm (absent : t) (single : t) (first : t) (l : cell list) : cell = let c = whole_of (crops_of single (all_read absent (pick first 1Z 4Z l))) in if c.why = 0Z && 1_000_000Z < num c then known 1_000_000Z else c'),
 'the farmland skips a missing crop': st('total_of 0Z (single l)', 'total_of 1Z (single l)'), 'the plains alone are the weight': sl('num area * (num plains + num slopes)', 'num area * num plains'), 'the slopes are taken away': sl('num plains + num slopes', 'num plains - num slopes'), 'the weight without the area': sl('(num area * (num plains + num slopes))', '(num plains + num slopes)'), 'the weight is rounded to whole units of area': sl('(num area * (num plains + num slopes))', '(nearest (num area * (num plains + num slopes)) 1_000_000Z)'),
 'the weight is at most the whole area': sl('(num area * (num plains + num slopes))', '(num area * (let s = num plains + num slopes in if 1_000_000Z < s then 1_000_000Z else s))'), 'parts and whole change places': sl('if whole = 1Z then area', 'if whole = 0Z then area'), 'the plains are named before the area': sl('first_missing [ area; plains; slopes ]', 'first_missing [ plains; area; slopes ]'), 'the slopes are named before the plains': sl('first_missing [ area; plains; slopes ]', 'first_missing [ area; slopes; plains ]'),
 'missing slopes are 0': sl('first_missing [ area; plains; slopes ]', 'first_missing [ area; plains ]'), 'missing slopes count with whole too': sl('if whole = 1Z then area else', 'if whole = 1Z then (if slopes.why <> 0Z then missing slopes.why else area) else'), 'the weight of the watershed before': sl('weights_of whole (n - 1Z) (cells_behind 17Z l)', 'weights_of whole (n - 1Z) l'), 'over is not looked at': sl(' && is_from_to 0Z whole 1Z', ''), 'slopes and plains change places in the farmland': sl('(put_farms slopes plains))\n', '(put_farms plains slopes))\n'),
 'the trees of the slopes on the plains': sl('share_of absent 12Z n l', 'share_of absent 5Z n l'), 'shrubs and barren land change places': sl('[ share_of absent 3Z n l; share_of absent 4Z n l;', '[ share_of absent 4Z n l; share_of absent 3Z n l;'), 'the means are totals': sl('(rounded 1Z (mean_of gaps (beside shares weights)))', '(rounded 1Z (total_of gaps (beside shares weights)))'),
 'the means without the weights': sl('(rounded 1Z (mean_of gaps (beside shares weights)))', '(rounded 1Z (mean_of gaps (single shares)))'), 'the means always strict': sl('mean_of gaps (beside', 'mean_of 0Z (beside'), 'the means always skip': sl('mean_of gaps (beside', 'mean_of 1Z (beside'), 'the numbers without the weights': sl('used_pairs (beside shares weights)', 'used_pairs (single shares)'),
 'the reason of the weight first': sl('(rounded 1Z (mean_of gaps (beside shares weights)))', '(let e = mean_of gaps (beside shares weights) in let w = first_gap_of (single weights) in rounded 1Z (if e.lack <> 0Z && w <> 0Z then { e with lack = w } else e))'), 'a share up to 999,999': sl('column_fits 0Z 1_000_000Z', 'column_fits 0Z 999_999Z'), 'fifteen shares are looked at': sl('1Z 1Z 16Z 17Z w cells', '1Z 1Z 15Z 17Z w cells'),
 'Size before Argument in section 2': sl('else if not (is_from_to 0Z gaps 1Z && is_from_to 0Z absent 1Z && is_from_to 0Z single 1Z && is_from_to 0Z whole 1Z) then refuse 11Z\n    else if not (has_no_years w y) then refuse 12Z', 'else if not (has_no_years w y) then refuse 12Z\n    else if not (is_from_to 0Z gaps 1Z && is_from_to 0Z absent 1Z && is_from_to 0Z single 1Z && is_from_to 0Z whole 1Z) then refuse 11Z'), 'years in section 2': sl('has_no_years w y', 'has_years w (y + 1Z)'),
 # Section 3
 'the weeks of moderate drought alone': sp('whole_of [ a; b ]', 'whole_of [ a; a ]'), 'severe before moderate': sp('whole_of [ a; b ]', 'whole_of [ b; a ]'), 'the weeks by the rule for later years in the count': sp('all_tested q.edge q.weeks', 'all_tested q.later q.weeks'), 'the weeks by the rule for the count in the years': sp('all_tested q.later q.weeks', 'all_tested q.edge q.weeks'), 'at least and above change places': st('if above = 1Z then', 'if above = 0Z then'),
 'the test of the weeks forgets a reason': st(': cell = over c.why (one_if (if', ': cell = over 0Z (one_if (if'), 'the drought years always strict': sp('total_of q.gaps tests', 'total_of 0Z tests'), 'the mean spell always strict': sp('mean_of q.gaps (single dry)', 'mean_of 0Z (single dry)'), 'the mean spell is the total': sp('mean_of q.gaps (single dry)', 'total_of q.gaps (single dry)'),
 'the mean spell is a whole number': NEAR('spells_spec', 'type signs =') + sp('judged q.unknown 5Z q.spell 1Z spells_', 'judged q.unknown 5Z q.spell 1Z (near spells_)'), 'the mean spell is given rounded': sp('let spells_ = mean_of q.gaps (single dry) in', 'let spells_ = (let e = mean_of q.gaps (single dry) in ' + R + ') in'), 'the mean spell of the drought years': sp('mean_of q.gaps (single dry)', 'mean_of q.gaps (beside dry (all_tested q.edge q.weeks (weeks_in moderate severe)))'),
 'the mean over all years': sp('(put (over s.spells_.lack s.spells_.under)', '(put (over s.spells_.lack (s.seen_))'), 'more droughts than often': sp('judged q.unknown 5Z q.often', 'judged q.unknown 3Z q.often'), 'longer than the limit': sp('judged q.unknown 5Z q.spell', 'judged q.unknown 3Z q.spell'), 'the limit of the spell for the droughts': sp('judged q.unknown 5Z q.often 1Z count_', 'judged q.unknown 5Z q.spell 1Z count_'),
 'a missing count stays open': sp('judged q.unknown 5Z q.often', 'judged 0Z 5Z q.often'), 'a missing spell fails': sp('judged q.unknown 5Z q.spell', 'judged 1Z 5Z q.spell'), 'one sign is enough for the pattern': sp('both_ = both frequent long', 'both_ = either frequent long'), 'both signs for a year': sp('one_ = either frequent long', 'one_ = both frequent long'), 'the spell is named first': sp('one_ = either frequent long', 'one_ = either long frequent'),
 'the spell is named first in the pattern': sp('both_ = both frequent long', 'both_ = both long frequent'), 'the spells of the severe weeks': sp('(pick 3Z 3Z years l) :: all_signs', '(pick 2Z 3Z years l) :: all_signs'), 'the last year is left out of the signs': sp('signs_of q (pick 1Z 3Z years l)', 'signs_of q (pick 1Z 3Z (years - 1Z) l)'), 'the signs of the watershed before': sp('(cells_behind (1Z + 3Z * years) l)', '(cells_behind (if n = 2Z then 0Z else 1Z + 3Z * years) l)'),
 'the next year': sp('pick (3Z * y - 2Z) size n l', 'pick (3Z * y + 1Z) size n l'), 'the severe weeks of the first year': sp('pick (3Z * y - 1Z) size n l', 'pick 2Z size n l'), 'all watersheds in the years': sp('if among <> 1Z then', 'if among <> 2Z then'), 'those with one sign when all are asked for': sp('if among <> 1Z then', 'if among = 2Z then'),
 'a watershed whose sign is open is left out': sp('then { x = missing s.one_.why; y } :: rest', 'then rest'), 'a watershed whose sign is open is looked at': sp('then { x = missing s.one_.why; y } :: rest', 'then { x; y } :: rest'), 'the years by both signs': sp('if num s.one_ = 0Z then rest', 'if num s.both_ = 0Z then rest'), 'the reason of the weeks before that of the sign': sp('then { x = missing s.one_.why; y } :: rest', 'then { x = missing (if x.why <> 0Z then x.why else s.one_.why); y } :: rest'),
 'a watershed without a sign is no drought': sp('if num s.one_ = 0Z then rest', 'if num s.one_ = 0Z then { x = known 0Z; y } :: rest'), 'the area of the next watershed': sp('all_tested q.later q.weeks weeks) (pick 0Z size n l)', 'all_tested q.later q.weeks weeks) (pick 0Z size n (cells_behind size l))'), 'the years from the second': sp('all_years q size n 1Z years', 'all_years q size n 2Z years'),
 'the years in steps of two': sp('all_years q size n (y + 1Z) years', 'all_years q size n (y + 1Z) (if y = 2Z then 2Z else years)'), 'the shares of the years without the areas': sp('mean_of gaps x)', 'mean_of gaps (single (xs x)))') + sp('let[@def] rec put_shares', 'let[@def] rec xs (l : pair list) : cell list = match l with [] -> [] | e :: r -> (if e.y.why <> 0Z then missing e.y.why else e.x) :: xs r\nlet[@def] rec put_shares'), 'the years always skip': sp('(mean_of gaps x)', '(mean_of 1Z x)'),
 'the pattern by one sign': sp('x.both_ :: boths rest', 'x.one_ :: boths rest'), 'the numbers of the years before the shares': sp('(put_shares q.gaps each (put_counts each (put_signs signs)))', '(put_counts each (put_shares q.gaps each (put_signs signs)))'), 'one before both': sp('put s.both_ (put s.one_ (', 'put s.one_ (put s.both_ ('), 'the sum without its reason': sp('put (over s.spells_.lack s.spells_.top)', 'put (known s.spells_.top)'),
 'the weeks to 99': sp('column_fits 0Z 100Z 1Z 3Z y size w cells', 'column_fits 0Z 99Z 1Z 3Z y size w cells'), 'the severe weeks have no range': sp(' && column_fits 0Z 100Z 2Z 3Z y size w cells', ''), 'the spells to 100': sp('is_area 3Z 3Z y size w cells', 'column_fits 0Z 100Z 3Z 3Z y size w cells'), 'often to 99': sp('is_from_to 0Z often 100Z', 'is_from_to 0Z often 99Z'), 'later has no range': sp(' && is_from_to 0Z later 1Z', ''),
 # Section 4
 'dry years are out': fi('if dry = 1Z && gap_of e = 0Z && num e.y = 0Z', 'if dry = 2Z && gap_of e = 0Z && num e.y = 0Z'), 'dry years are 0': fi('if dry = 1Z && gap_of e = 0Z && num e.y = 0Z', 'if gap_of e = 0Z && num e.y = 0Z'), 'a dry year only when rabi is 0 too': fi('num e.y = 0Z then', 'num e.y = 0Z && num e.x = 0Z then'), 'a missing whole is a dry year': fi('dry = 1Z && gap_of e = 0Z && num e.y = 0Z', 'dry = 1Z && num e.y = 0Z'), 'a dry year is a share of 1': fi('{ x = known 0Z; y = known 1Z }', '{ x = known 1Z; y = known 1Z }'),
 'the points of rabi and zaid change places': fi('34Z * num a + 33Z * num b', '33Z * num a + 34Z * num b'), 'zaid is named first': fi('first_missing [ a; b; c ]', 'first_missing [ b; a; c ]'), 'the trend is named first': fi('first_missing [ a; b; c ]', 'first_missing [ c; a; b ]'), 'the reason of the trend is lost': fi('first_missing [ a; b; c ]', 'first_missing [ a; b ]'),
 'the season zaid of rabi': fi('(pick 1Z 3Z years l) (pick 2Z 3Z years l)', '(pick 1Z 3Z years l) (pick 1Z 3Z years l)'), 'rabi and zaid change places': fi('(pick 1Z 3Z years l) (pick 2Z 3Z years l)', '(pick 2Z 3Z years l) (pick 1Z 3Z years l)'), 'the share of the sums': fi('let rabi = ratios_of gaps (with_dry dry (beside rabi whole)) in', 'let rabi = ratio_of gaps (with_dry dry (beside rabi whole)) in'),
 'the trend of rabi': fi('trend_of 1Z gaps crit (single whole)', 'trend_of 1Z gaps crit (single first)') + fi('  let rabi = ratios_of', '  let first = rabi in let rabi = ratios_of'),
 'the trend of the running totals': fi('trend_of 1Z gaps', 'trend_of 2Z gaps'), 'the trend by the usual limit': fi('trend_of 1Z gaps crit (single', 'trend_of 1Z gaps 384_145_882Z (single'), 'the trend always strict': fi('trend_of 1Z gaps', 'trend_of 1Z 0Z'), 'the ratio in millionths beside the limit': MILLIONTHS('fish_spec', 'type pond =') + fi('judged unknown 3Z c d rabi)', 'judged unknown 3Z c d (near rabi))'), 'the ratio of zaid in millionths': MILLIONTHS('fish_spec', 'type pond =') + fi('judged unknown 3Z c d zaid)', 'judged unknown 3Z c d (near zaid))'),
 'at least the limit in rabi': fi('judged unknown 3Z c d rabi', 'judged unknown 5Z c d rabi'), 'at least the limit in zaid': fi('judged unknown 3Z c d zaid', 'judged unknown 5Z c d zaid'), 'the limit upside down': fi('judged unknown 3Z c d rabi', 'judged unknown 3Z d c rabi'), 'the water has to grow': fi('judged unknown 2Z (-1Z) 1Z trend', 'judged unknown 1Z 1Z 1Z trend'), 'the water may not grow': fi('judged unknown 2Z (-1Z) 1Z trend', 'judged unknown 2Z 1Z 1Z trend'),
 'a missing trend stays open': fi('judged unknown 2Z', 'judged 0Z 2Z'), 'a missing season fails': fi('judged unknown 3Z c d rabi', 'judged 1Z 3Z c d rabi'), 'a score of 67 is good': fi('num score = 100Z', '67Z <= num score'), 'good without a reason': fi('good = over score.why (one_if', 'good = over 0Z (one_if'), 'the last year is left out of the water': fi('pond_of gaps unknown crit c d dry (pick 1Z 3Z years l)', 'pond_of gaps unknown crit c d dry (pick 1Z 3Z (years - 1Z) l)'),
 'the water of the watershed before': fi('(cells_behind (1Z + 3Z * years) l)', '(cells_behind (if n = 2Z then 0Z else 1Z + 3Z * years) l)'), 'the share without the areas': fi('let good = beside (flags l) areas in', 'let good = single (flags l) in'), 'the area before the share': fi('put (rounded 1_000_000Z (mean_of gaps good)) (put (rounded 1Z (total_of gaps good)) (', 'put (rounded 1Z (total_of gaps good)) (put (rounded 1_000_000Z (mean_of gaps good)) ('), 'the share always skips': fi('mean_of gaps good', 'mean_of 1Z good'), 'the area always strict': fi('total_of gaps good', 'total_of 0Z good'),
 'the number of ponds': fi('Some (used_pairs good)', 'Some (used_pairs (single (flags l)))'), 'the flag before the score': fi('put x.score (put x.good (', 'put x.good (put x.score ('), 'zaid is given in hundredths': fi('rounded 1_000_000Z x.zaid', 'rounded 100Z x.zaid'), 'c may be above d': fi('is_from_to 0Z c (number d)', 'is_from_to 0Z c 1_000Z'), 'd may be 0': fi('is_from_to 1Z d 1_000Z', 'is_from_to 0Z d 1_000Z'), 'zaid has no range': fi(' && is_area 2Z 3Z y size w cells', ''), 'crit to 999,999,999': fi('is_from_to 0Z crit 1_000_000_000Z', 'is_from_to 0Z crit 999_999_999Z'),
 # The question
 'entry 316 for 317': qu('entry = 317Z', '(entry = 317Z || entry = 316Z)'), 'section 4 for entry 317': qu('section = 4Z && entry = 320Z', 'section = 4Z && (entry = 320Z || entry = 317Z)'),
}
HAND = {
 'a figure is handed on without its reason': gr('let[@def] as_cell (e : exact) : cell = over e.lack e.top', 'let[@def] as_cell (e : exact) : cell = known e.top'), 'a figure is handed on with the reason 5': gr('let[@def] as_cell (e : exact) : cell = over e.lack e.top', 'let[@def] as_cell (e : exact) : cell = over (if e.lack <> 0Z then 5Z else 0Z) e.top'),
 'a fraction is rounded before its condition': ma('Pattern_spec.up = e.top; down = e.under', 'Pattern_spec.up = nearest e.top e.under; down = 1Z'), 'a fraction is cut in millionths before its condition': ma('Pattern_spec.up = e.top; down = e.under', 'Pattern_spec.up = nearest (1_000_000Z * e.top) e.under; down = 1_000_000Z'), 'a condition loses the reason': ma('Pattern_spec.f = None; r = e.lack', 'Pattern_spec.f = None; r = 5Z'), 'a missing figure is the number 0': ma('if e.lack <> 0Z then { Pattern_spec.f = None; r = e.lack }', 'if e.lack <> 0Z then { Pattern_spec.f = Some { Pattern_spec.up = 0Z; down = 1Z }; r = 0Z }'),
 'an open condition holds with unknown 1': ma('unknown = 1Z then known 0Z', 'unknown = 1Z then known 1Z'), 'unknown the other way round': ma('s.why <> 0Z && unknown = 1Z', 's.why <> 0Z && unknown = 0Z'), 'the states without the areas': ma('let l = beside states areas in', 'let l = single states in'), 'the marked share in hundredths': ma('rounded 1_000_000Z', 'rounded 100Z'), 'the mark of a cell is handed on as known': gr('under = 1Z; lack = c.why', 'under = 1Z; lack = 0Z'),
 'the reason of the weight first': ro('if e.x.why <> 0Z then e.x.why else e.y.why', 'if e.y.why <> 0Z then e.y.why else e.x.why'), 'the cell beside the column': gr('every step n (cells_behind at l)', 'every step n (cells_behind (at + 1Z) l)'),
}
SAME = {
 'a sum the other way round': fi('34Z * num a + 33Z * num b + 33Z * num c', '33Z * num c + (33Z * num b + num a * 34Z)'), 'above as not at most': st('if above = 1Z then limit < num c', 'if above = 1Z then not (num c <= limit)'), 'the arguments in another order': sl('is_from_to 0Z gaps 1Z && is_from_to 0Z absent 1Z', 'is_from_to 0Z absent 1Z && is_from_to 0Z gaps 1Z'), 'a dry year is 0 of 1, asked for in another order': fi('dry = 1Z && gap_of e = 0Z && num e.y = 0Z', 'num e.y = 0Z && gap_of e = 0Z && dry = 1Z'),
 'the place of a year in another form': sp('pick (3Z * y - 1Z) size n l', 'pick (3Z * (y - 1Z) + 2Z) size n l'), 'the second statement with a sum the other way round': spp('number_at l (q + 2Z) + number_at l q - number_at l 6Z', 'number_at l q - number_at l 6Z + number_at l (q + 2Z)'), 'the score of the second statement as a sum': fip('100Z - (if is_true (is_much l p 1Z) then 0Z else 34Z)', '66Z + (if is_true (is_much l p 1Z) then 34Z else 0Z)'), 'two signs at once': spp('is_true (is_frequent_ l p) || is_true (is_long l p)', 'is_true (is_long l p) || is_true (is_frequent_ l p)'),
}
LOOSE = {
 'any share of the land': slp('Figure (use_reason l side k, land_in_use l side k 8Z n, land_all l side k 8Z n)', 'Figure (use_reason l side k, land_in_use l side k 8Z n, 0Z)'), 'the farmland of the second watershed is not said': slp(':: farm_items l (p + 34Z) (n - 1Z)', ':: []'), 'the numbers are not said': slp(':: use_count l 1Z 4Z :: farm_items', ':: farm_items'), 'the first mean is not said': slp('use_item l 0Z 1Z :: use_item l 0Z 2Z', 'use_item l 0Z 2Z'),
 'the years are not said': spp('(share_items l 1Z (count_items', '(share_items l 101Z (count_items'), 'the numbers of the years are not said': spp('count_items l 1Z (sign_items', 'count_items l 2Z (sign_items'), 'the signs are not said': spp('(sign_items l 12Z (number_at l 2Z))', '[]'), 'any mean spell': spp('Figure (spells_reason l p, spells_sum l p, 1Z)', 'Figure (spells_reason l p, spells_sum l p, 0Z)'), 'the reason of a year is not said': spp('in Figure (or_else (parts_reason (number_at l 4Z) m) (no_answer_if (used_area m <= 0Z))', 'in Figure (no_answer_if (used_area m <= 0Z)'),
 'the scores are not said': fip('Number (used_parts m) :: water_items l 10Z w)', 'Number (used_parts m) :: [])'), 'any share of the ponds': fip('1_000_000Z * marked_area m, used_area m)', '1_000_000Z * marked_area m, 0Z)'), 'the trend is not said': fip('\n    :: Figure (trend_reason l p, water_trend l p, 1Z) :: water_items', ' :: water_items'), 'the range is not said': fip(' || bad_areas l 14Z 6Z y size', ''), 'Argument is not said': spp(' || bad_argument l 11Z 0Z 1Z', ''),
 'a section says nothing': rup('(Fish_plain.fish_says l a) a', 'true a'), 'other entries say nothing': rup('else alone a 2Z\nlet', 'else true\nlet'),
}
ALIKE = {
 'a missing layer is 0 and a missing line not': st('c.why = 2Z', 'c.why = 1Z') + slp('why l q = 2Z && number_at l 5Z = 1Z', 'why l q = 1Z && number_at l 5Z = 1Z'), 'every missing share is 0': st('c.why = 2Z', 'c.why <> 0Z') + slp('why l q = 2Z && number_at l 5Z = 1Z', 'why l q <> 0Z && number_at l 5Z = 1Z'), 'absent the other way round': st('absent = 1Z', 'absent = 0Z') + slp('number_at l 5Z = 1Z', 'number_at l 5Z = 0Z'),
 'the slopes leave out a crop too': sl('farmland absent 0Z 6Z n l', 'farmland absent single 6Z n l') + slp('side = 0Z || number_at l 6Z = 0Z', 'number_at l 6Z = 0Z') + sll('if side = 0Z then 0Z else number_at l 6Z', 'number_at l 6Z') + sll('let a = farmland absent 0Z 6Z n c in', 'let a = farmland absent single 6Z n c in'),
 'the plains never leave out a crop': sl('farmland absent single 13Z n l', 'farmland absent 0Z 13Z n l') + slp('side = 0Z || number_at l 6Z = 0Z', 'side = 0Z || side = 1Z') + sll('if side = 0Z then 0Z else number_at l 6Z', 'if side = 0Z then 0Z else 0Z') + sll('let b = farmland absent single 13Z n c in', 'let b = farmland absent 0Z 13Z n c in'),
 'a share up to 999,999': sl('column_fits 0Z 1_000_000Z', 'column_fits 0Z 999_999Z') + slp('(number_at l 2Z) 0Z 1_000_000Z', '(number_at l 2Z) 0Z 999_999Z') + [('slopes_laws', '1_000_000Z', '999_999Z', 'each')],
 'the two rules for the weeks change places': sp('all_tested q.edge q.weeks', 'all_tested q.later q.weeks') + sp('all_tested q.later q.weeks weeks', 'all_tested q.edge q.weeks weeks') + spp('is_drought l q (number_at l 7Z)', 'is_drought l q (number_at l 8Z)') + spp('is_drought l (year_place p j) (number_at l 8Z)', 'is_drought l (year_place p j) (number_at l 7Z)')
   + spl('(all_tested (number_at l 7Z) (number_at l 6Z)', '(all_tested (number_at l 8Z) (number_at l 6Z)') + spl('let above = number_at l 7Z in', 'let above = number_at l 8Z in') + spl('(all_tested (number_at l 8Z) (number_at l 6Z) (weeks_in a b)) areas)', '(all_tested (number_at l 7Z) (number_at l 6Z) (weeks_in a b)) areas)') + spl('let above = number_at l 8Z in let limit = number_at l 6Z in let size', 'let above = number_at l 7Z in let limit = number_at l 6Z in let size')
   + spl('all_tested q.edge q.weeks', 'all_tested q.later q.weeks'),
 'at least and above change places': st('if above = 1Z then', 'if above = 0Z then') + spp('if above = 1Z then', 'if above = 0Z then') + spl('if above = 1Z then', 'if above = 0Z then'),
 'more droughts than often': sp('5Z q.often 1Z', '3Z q.often 1Z') + spp('number_at l 9Z <= marked_area', 'number_at l 9Z < marked_area') + spl('satisfies_def 5Z (f.top', 'satisfies_def 3Z (f.top') + spl('judged_is q.unknown 5Z q.often', 'judged_is q.unknown 3Z q.often') + spl('judged q.unknown 5Z q.often', 'judged q.unknown 3Z q.often'),
 'longer than the limit': sp('5Z q.spell 1Z', '3Z q.spell 1Z') + spp('spells_years l p <= spells_sum l p', 'spells_years l p < spells_sum l p') + spl('satisfies_def 5Z (g.top', 'satisfies_def 3Z (g.top') + spl('judged_is q.unknown 5Z q.spell', 'judged_is q.unknown 3Z q.spell') + spl('judged q.unknown 5Z q.spell', 'judged q.unknown 3Z q.spell'),
 'a watershed whose sign is open is left out': sp('then { x = missing s.one_.why; y } :: rest', 'then rest') + spp('number_at l 11Z = 1Z && one_reason l p = 0Z && not (has_one l p)', 'number_at l 11Z = 1Z && (one_reason l p <> 0Z || not (has_one l p))'), 'among the other way round': sp('among <> 1Z', 'among <> 0Z') + spp('number_at l 11Z = 1Z && one_reason', 'number_at l 11Z = 0Z && one_reason') + spp('if number_at l 11Z = 1Z', 'if number_at l 11Z = 0Z'),
 'often to 99': sp('is_from_to 0Z often 100Z', 'is_from_to 0Z often 99Z') + spp('bad_argument l 9Z 0Z 100Z', 'bad_argument l 9Z 0Z 99Z') + spl('argument_is l 9Z 0Z 100Z', 'argument_is l 9Z 0Z 99Z'), 'the spell has the range of the weeks': sp('is_from_to 0Z spell 100_000_000_000_000Z', 'is_from_to 0Z spell 100Z') + spp('bad_argument l 10Z 0Z 100_000_000_000_000Z', 'bad_argument l 10Z 0Z 100Z') + spl('argument_is l 10Z 0Z 100_000_000_000_000Z', 'argument_is l 10Z 0Z 100Z'),
 'dry the other way round': fi('if dry = 1Z', 'if dry = 0Z') + fip('if number_at l 9Z = 1Z', 'if number_at l 9Z = 0Z') + fil('if dry = 1Z then used_pairs', 'if dry = 0Z then used_pairs'), 'the points of rabi and zaid change places': fi('34Z * num a + 33Z * num b', '33Z * num a + 34Z * num b') + fip('(is_much l p 1Z) then 0Z else 34Z', '(is_much l p 1Z) then 0Z else 33Z') + fip('(is_much l p 2Z) then 0Z else 33Z', '(is_much l p 2Z) then 0Z else 34Z') + fil('34Z * num a + 33Z * num b', '33Z * num a + 34Z * num b'),
 'at least the limit in rabi and zaid': fi('3Z c d rabi', '5Z c d rabi') + fi('3Z c d zaid', '5Z c d zaid') + fip('water_under l p season < water_top l p season', 'water_under l p season <= water_top l p season') + fil('satisfies_def 3Z (e.top', 'satisfies_def 5Z (e.top') + fil('satisfies_def 3Z (f.top', 'satisfies_def 5Z (f.top') + fil('judged_is unknown 3Z c d e', 'judged_is unknown 5Z c d e') + fil('judged_is unknown 3Z c d f', 'judged_is unknown 5Z c d f') + fil('(judged unknown 3Z c d e) (judged unknown 3Z c d f)', '(judged unknown 5Z c d e) (judged unknown 5Z c d f)'),
 'the water may not grow': fi('2Z (-1Z) 1Z trend', '2Z 1Z 1Z trend') + fip('water_trend l p <> -1Z', 'water_trend l p <> 1Z') + fil('satisfies_def 2Z (g.top * 1Z) (-1Z * g.under)', 'satisfies_def 2Z (g.top * 1Z) (1Z * g.under)') + fil('judged_is unknown 2Z (-1Z) 1Z g', 'judged_is unknown 2Z 1Z 1Z g') + fil('(judged unknown 2Z (-1Z) 1Z g)', '(judged unknown 2Z 1Z 1Z g)'),
 'zaid of a watershed is its rabi': fi('(pick 1Z 3Z years l) (pick 2Z 3Z years l)', '(pick 1Z 3Z years l) (pick 1Z 3Z years l)') + fip('{ x = p + 2Z * season; x_step', '{ x = p + 2Z; x_step') + fil('in_column l (p + 2Z * season) 6Z', 'in_column l (p + 2Z) 6Z') + fil('(b : {c : cell list | in_column l (p + 4Z) 6Z', '(b : {c : cell list | in_column l (p + 2Z) 6Z') + fil('(pick 1Z 3Z y c) (pick 2Z 3Z y c)', '(pick 1Z 3Z y c) (pick 1Z 3Z y c)'),
 'd up to 100': fi('is_from_to 1Z d 1_000Z', 'is_from_to 1Z d 100Z') + fip('bad_argument l 8Z 1Z 1_000Z', 'bad_argument l 8Z 1Z 100Z') + fil('argument_is l 8Z 1Z 1_000Z', 'argument_is l 8Z 1Z 100Z'), 'section 4 answers to entry 317': qu('section = 4Z && entry = 320Z', 'section = 4Z && entry = 317Z') + rup('section = 4Z && entry = 320Z', 'section = 4Z && entry = 317Z') + [('rule_laws', 'k = 320Z', 'k = 317Z', 'each')], 'every section 2 is entry 299': qu('section = 2Z && entry = 299Z', 'section = 2Z') + rup('section = 2Z && entry = 299Z', 'section = 2Z') + [('rule_laws', 'i = 2Z && k = 299Z', 'i = 2Z', 'each')],
}
# Changes that no example found when the first review made them. Each stands in the definition, in the second statement and in the laws, and alters no word that it need not.
ALIKE |= {
 'a share without an answer is read as 0 too': [
  ('steps_spec', 'absent = 1Z && c.why = 2Z then', 'absent = 1Z && (c.why = 2Z || c.why = 5Z) then'),
  ('slopes_plain', 'if why l q = 2Z && number_at l 5Z = 1Z', 'if (why l q = 2Z || why l q = 5Z) && number_at l 5Z = 1Z')],
 'a half goes down in the good share': [
  ('fish_spec', 'put (rounded 1_000_000Z (mean_of gaps good))', 'put (rounded 1Z (halved (mean_of gaps good)))'),
  ('fish_spec', 'let[@def] put_fish', 'let[@def] halved (e : exact) : exact = { top = 2_000_000Z * e.top - 1Z; under = 2Z * e.under; lack = e.lack }\nlet[@def] put_fish'),
  ('fish_plain', '1_000_000Z * marked_area m, used_area m)', '2_000_000Z * marked_area m - 1Z, 2Z * used_area m)'),
  ('fish_laws', 'let (fish_put @ total)', 'let (half_put @ total) (gaps : t) (l : pair list) (m : {m : part list | are_parts l m}) (r : t option list) (items : {i : item list | is_written r i}) :\n    {u : unit | is_written (put (rounded 1Z (halved (mean_of gaps l))) r) (Figure (or_else (parts_reason gaps m) (no_answer_if (used_area m <= 0Z)), 2_000_000Z * marked_area m - 1Z, 2Z * used_area m) :: items)} =\n  parts_sum l m; parts_reasons gaps l m; let why = why_pairs gaps l in mean_of_def gaps l; answered_is why (0Z < y_sum l) (product_sum l) (y_sum l); no_answer_if_def (not (0Z < y_sum l)); no_answer_if_def (used_area m <= 0Z);\n  halved_def (mean_of gaps l); rounded_put 1Z (halved (mean_of gaps l)) (or_else why (no_answer_if (used_area m <= 0Z))) (2_000_000Z * marked_area m - 1Z) (2Z * used_area m) r items\nlet (fish_put @ total)'),
  ('fish_laws', 'share_put gaps good m (put', 'half_put gaps good m (put')],
 'a half goes down in the mean shares of water': [
  ('fish_spec', 'put (rounded 1_000_000Z x.rabi) (put (rounded 1_000_000Z x.zaid)', 'put (rounded 1Z (halved x.rabi)) (put (rounded 1Z (halved x.zaid))'),
  ('fish_spec', 'let[@def] rec put_ponds', 'let[@def] halved (e : exact) : exact = { top = 2_000_000Z * e.top - 1Z; under = 2Z * e.under; lack = e.lack }\nlet[@def] rec put_ponds'),
  ('fish_plain', '1_000_000Z * water_top l p 1Z, water_under l p 1Z)', '2_000_000Z * water_top l p 1Z - 1Z, 2Z * water_under l p 1Z)'),
  ('fish_plain', '1_000_000Z * water_top l p 2Z, water_under l p 2Z)', '2_000_000Z * water_top l p 2Z - 1Z, 2Z * water_under l p 2Z)'),
  ('fish_laws', 'rounded_put 1_000_000Z x.zaid (water_reason l p 2Z) (water_top l p 2Z) (water_under l p 2Z) r1 i1', 'halved_def x.zaid; rounded_put 1Z (halved x.zaid) (water_reason l p 2Z) (2_000_000Z * water_top l p 2Z - 1Z) (2Z * water_under l p 2Z) r1 i1'),
  ('fish_laws', 'rounded_put 1_000_000Z x.rabi (water_reason l p 1Z) (water_top l p 1Z) (water_under l p 1Z) r2 i2', 'halved_def x.rabi; rounded_put 1Z (halved x.rabi) (water_reason l p 1Z) (2_000_000Z * water_top l p 1Z - 1Z) (2Z * water_under l p 1Z) r2 i2'),
  ('fish_laws', 'put (rounded 1_000_000Z x.zaid) r1', 'put (rounded 1Z (halved x.zaid)) r1'),
  ('fish_laws', '1_000_000Z * water_top l p 2Z, water_under l p 2Z) :: i1', '2_000_000Z * water_top l p 2Z - 1Z, 2Z * water_under l p 2Z) :: i1')],
 'a mean share of water is at most all': [
  ('fish_spec', 'put (rounded 1_000_000Z x.rabi) (put (rounded 1_000_000Z x.zaid)', 'put (rounded 1Z (halved x.rabi)) (put (rounded 1Z (halved x.zaid))'),
  ('fish_spec', 'let[@def] rec put_ponds', 'let[@def] halved (e : exact) : exact = { top = (if e.under < e.top then 1_000_000Z * e.under else 1_000_000Z * e.top); under = e.under; lack = e.lack }\nlet[@def] rec put_ponds'),
  ('fish_plain', '1_000_000Z * water_top l p 1Z, water_under', '(if water_under l p 1Z < water_top l p 1Z then 1_000_000Z * water_under l p 1Z else 1_000_000Z * water_top l p 1Z), water_under'),
  ('fish_plain', '1_000_000Z * water_top l p 2Z, water_under', '(if water_under l p 2Z < water_top l p 2Z then 1_000_000Z * water_under l p 2Z else 1_000_000Z * water_top l p 2Z), water_under'),
  ('fish_laws', 'rounded_put 1_000_000Z x.zaid (water_reason l p 2Z) (water_top l p 2Z) (water_under l p 2Z) r1 i1', 'halved_def x.zaid; rounded_put 1Z (halved x.zaid) (water_reason l p 2Z) ((if water_under l p 2Z < water_top l p 2Z then 1_000_000Z * water_under l p 2Z else 1_000_000Z * water_top l p 2Z)) (water_under l p 2Z) r1 i1'),
  ('fish_laws', 'rounded_put 1_000_000Z x.rabi (water_reason l p 1Z) (water_top l p 1Z) (water_under l p 1Z) r2 i2', 'halved_def x.rabi; rounded_put 1Z (halved x.rabi) (water_reason l p 1Z) ((if water_under l p 1Z < water_top l p 1Z then 1_000_000Z * water_under l p 1Z else 1_000_000Z * water_top l p 1Z)) (water_under l p 1Z) r2 i2'),
  ('fish_laws', 'put (rounded 1_000_000Z x.zaid) r1', 'put (rounded 1Z (halved x.zaid)) r1'),
  ('fish_laws', '1_000_000Z * water_top l p 2Z, water_under l p 2Z) :: i1', '(if water_under l p 2Z < water_top l p 2Z then 1_000_000Z * water_under l p 2Z else 1_000_000Z * water_top l p 2Z), water_under l p 2Z) :: i1')],
 'droughts are frequent with often 0 also when none is known': [
  ('spells_spec', 'let frequent = judged q.unknown 5Z q.often 1Z count_ in', 'let frequent = (if q.often = 0Z then known 1Z else judged q.unknown 5Z q.often 1Z count_) in'),
  ('spells_plain', '{ open_ = droughts_reason l p; met = number_at l 9Z <= marked_area (droughts l p) }', '{ open_ = (if number_at l 9Z = 0Z then 0Z else droughts_reason l p); met = number_at l 9Z = 0Z || number_at l 9Z <= marked_area (droughts l p) }'),
  ('spells_laws', 'judged_is q.unknown 5Z q.often 1Z f c1;', 'is_state_of_def q.unknown c1 (known 1Z); is_true_def c1; flag_def true; over_def 0Z 1Z; (if q.often = 0Z then () else judged_is q.unknown 5Z q.often 1Z f c1);'),
  ('spells_laws', 'let s1 = judged q.unknown 5Z q.often 1Z f in', 'let s1 = (if q.often = 0Z then known 1Z else judged q.unknown 5Z q.often 1Z f) in')],
 'spells are long with a limit of 0 also when none is known': [
  ('spells_spec', 'let long = judged q.unknown 5Z q.spell 1Z spells_ in', 'let long = (if q.spell = 0Z then known 1Z else judged q.unknown 5Z q.spell 1Z spells_) in'),
  ('spells_plain', '{ open_ = spells_reason l p; met = number_at l 10Z * spells_years l p <= spells_sum l p }', '{ open_ = (if number_at l 10Z = 0Z then 0Z else spells_reason l p); met = number_at l 10Z = 0Z || number_at l 10Z * spells_years l p <= spells_sum l p }'),
  ('spells_laws', 'judged_is q.unknown 5Z q.spell 1Z g c2;', 'is_state_of_def q.unknown c2 (known 1Z); is_true_def c2; flag_def true; over_def 0Z 1Z; (if q.spell = 0Z then () else judged_is q.unknown 5Z q.spell 1Z g c2);'),
  ('spells_laws', 'let s2 = judged q.unknown 5Z q.spell 1Z g in', 'let s2 = (if q.spell = 0Z then known 1Z else judged q.unknown 5Z q.spell 1Z g) in')],
 'the trend of the first ten years': [
  ('fish_spec', 'crit (single whole) in', 'crit (single (first_cells 10Z whole)) in'),
  ('fish_plain', 'y = -1Z; y_step = 0Z; n = number_at l 3Z }', 'y = -1Z; y_step = 0Z; n = (if 10Z < number_at l 3Z then 10Z else number_at l 3Z) }'),
  ('fish_laws', '(* {1 Years without water} *)\n', '(* {1 Years without water} *)\nlet rec (first_column @ total) (l : word list) (p : t) (step : t) (n : {n : t | 0Z <= n}) (m : {m : t | 0Z <= m}) (c : {c : cell list | in_column l p step n c}) : {u : unit | in_column l p step (if m < n then m else n) (first_cells m c)} =\n  in_column_def l p step n c; first_cells_def m c; in_column_def l p step (if m < n then m else n) (first_cells m c);\n  match c with [] -> () | _ :: more -> if m = 0Z then () else first_column l (p + step) step (n - 1Z) (m - 1Z) more\n[@@decreases n]\nlet rec (first_fit @ total) (low : t) (high : t) (m : {m : t | 0Z <= m}) (c : {c : cell list | are_cells low high c}) : {u : unit | are_cells low high (first_cells m c)} =\n  are_cells_def low high c; first_cells_def m c; are_cells_def low high (first_cells m c); match c with [] -> () | _ :: more -> if m = 0Z then () else first_fit low high (m - 1Z) more\n'),
  ('fish_laws', 'x_at_def r 1Z; single_is l r 1Z w; turns_is l r 1Z gaps crit (single w);', 'x_at_def r 1Z; first_column l (p + 6Z) 6Z (number_at l 3Z) 10Z w; let w10 = first_cells 10Z w in single_is l r 1Z w10; turns_is l r 1Z gaps crit (single w10);'),
  ('fish_laws', 'let g = trend_of 1Z gaps crit (single w) in', 'let g = trend_of 1Z gaps crit (single w10) in'),
  ('fish_laws', 'let (pond_is @ total) (l : word list)', 'let (pond_is @ total) (l : {l : word list | 0Z <= number_at l 3Z})')],
 'a watershed with the weight 0 is used without its share': [
  ('slopes_spec', 'let[@def] rec put_means', 'let[@def] rec no_weight (l : cell list) (weights : cell list) : cell list =\n  match l, weights with x :: l, y :: weights -> (if y.why = 0Z && num y = 0Z then known 0Z else x) :: no_weight l weights | _ -> []\nlet[@def] rec put_means'),
  ('slopes_spec', '(mean_of gaps (beside shares weights))', '(mean_of gaps (beside (no_weight shares weights) weights))'),
  ('slopes_spec', '(used_pairs (beside shares weights))', '(used_pairs (beside (no_weight shares weights) weights))'),
  ('slopes_plain', 'or_else (use_gap l p side k) (weight_gap l p)', 'if weight_gap l p = 0Z && weight_at l p = 0Z then 0Z else or_else (use_gap l p side k) (weight_gap l p)'),
  ('slopes_laws', '{u : unit | let e = beside c weights in used_pairs e =', '{u : unit | let e = beside (no_weight c weights) weights in used_pairs e ='),
  ('slopes_laws', 'let e = beside c weights in beside_def c weights; are_uses_def', 'let c0 = no_weight c weights in let e = beside c0 weights in no_weight_def c weights; beside_def c0 weights; are_uses_def'),
  ('slopes_laws', 'let h = { x; y } in gap_of_def h;', 'let h = { x = (if y.why = 0Z && num y = 0Z then known 0Z else x); y } in gap_of_def h; known_def 0Z; num_def (known 0Z);'),
  ('slopes_laws', '(mean_of (number_at l 4Z) (beside c weights))', '(mean_of (number_at l 4Z) (beside (no_weight c weights) weights))'),
  ('slopes_laws', 'let e = beside c weights in is_use_def', 'let e = beside (no_weight c weights) weights in is_use_def'),
  ('slopes_laws', '(Some (used_pairs (beside c weights)) :: r)', '(Some (used_pairs (beside (no_weight c weights) weights)) :: r)')],
 'a watershed with the area 0 is used without its flag': [
  ('fish_spec', 'let good = beside (flags l) areas in', 'let good = beside (no_weight (flags l) areas) areas in'),
  ('fish_spec', 'let[@def] put_fish', 'let[@def] rec no_weight (l : cell list) (areas : cell list) : cell list =\n  match l, areas with x :: l, y :: areas -> (if y.why = 0Z && num y = 0Z && x.why <> 0Z then known 0Z else x) :: no_weight l areas | _ -> []\nlet[@def] put_fish'),
  ('fish_plain', '{ lack_ = or_else (fish_reason l p) (why l p); marked = is_good l p;', '{ lack_ = (if why l p = 0Z && number_at l p = 0Z then 0Z else or_else (fish_reason l p) (why l p)); marked = is_good l p;'),
  ('fish_laws', 'are_parts (beside (flags s) areas) (good_parts', 'are_parts (beside (no_weight (flags s) areas) areas) (good_parts'),
  ('fish_laws', 'let b = flags s in flags_def s; beside_def b areas; are_ponds_def', 'let b0 = flags s in let b = no_weight b0 areas in flags_def s; no_weight_def b0 areas; beside_def b areas; are_ponds_def'),
  ('fish_laws', 'part_is (fish_reason l p) (is_good l p) y (number_at l p); goods_are', 'part_is (fish_reason l p) (is_good l p) y (number_at l p); over_def (fish_reason l p) (flag (is_good l p)); missing_def (fish_reason l p); known_def (flag (is_good l p)); known_def 0Z; num_def (known 0Z);\n    is_good_def l p; fish_reason_def l p; is_true_def (is_much l p 1Z); is_true_def (is_much l p 2Z); is_true_def (is_steady l p); or_else_def (is_much l p 2Z).open_ (is_steady l p).open_; or_else_def (is_much l p 1Z).open_ (or_else (is_much l p 2Z).open_ (is_steady l p).open_); let z = { x = known 0Z; y } in let zp = { lack_ = 0Z; marked = is_good l p; area = number_at l p } in is_part_def z zp; gap_of_def z; is_part_def { x = x.good; y } zp; gap_of_def { x = x.good; y }; num_def x.good; flag_def (is_good l p); or_else_def (fish_reason l p) y.why; goods_are'),
  ('fish_laws', 'let good = beside (flags s) areas in let m', 'let good = beside (no_weight (flags s) areas) areas in let m')],
 'with 0 weeks a year with unknown weeks counts': [
  ('steps_spec', ': cell = over c.why (one_if', ': cell = if limit = 0Z && above <> 1Z then known 1Z else over c.why (one_if'),
  ('spells_plain', 'if above = 1Z then 1Z <= spare else 0Z <= spare', '(number_at l 6Z = 0Z && above <> 1Z) || (if above = 1Z then 1Z <= spare else 0Z <= spare)'),
  ('spells_plain', '{ lack_ = weeks_gap l q; marked', '{ lack_ = (if number_at l 6Z = 0Z && number_at l 7Z <> 1Z then 0Z else weeks_gap l q); marked'),
  ('spells_plain', '(or_else (weeks_gap l (year_place p j)) (why l p))', '(or_else (if number_at l 6Z = 0Z && number_at l 8Z <> 1Z then 0Z else weeks_gap l (year_place p j)) (why l p))'),
  ('spells_laws', 'x === over (weeks_gap l q) (flag (is_drought l q above)) && x.why = weeks_gap l q}', 'x === over (if number_at l 6Z = 0Z && above <> 1Z then 0Z else weeks_gap l q) (flag (is_drought l q above)) && x.why = (if number_at l 6Z = 0Z && above <> 1Z then 0Z else weeks_gap l q)}'),
  ('spells_laws', 'let f = flag (is_drought l q above) in over_def g f; known_def f', 'let f = flag (is_drought l q above) in over_def g f; known_def f; over_def 0Z f; known_def 1Z'),
  ('spells_laws', 'part_is (weeks_gap l q) (is_drought l q above) (known 1Z) 1Z; or_else_def (weeks_gap l q) 0Z', 'let g = (if number_at l 6Z = 0Z && above <> 1Z then 0Z else weeks_gap l q) in part_is g (is_drought l q above) (known 1Z) 1Z; or_else_def g 0Z'),
  ('spells_laws', 'let g = weeks_gap l q in let m = is_drought', 'let g = (if number_at l 6Z = 0Z && above <> 1Z then 0Z else weeks_gap l q) in let m = is_drought')],
 'the mean shares of the first ten years': [
  ('fish_spec', '(beside rabi whole)', '(beside (first_cells 10Z rabi) (first_cells 10Z whole))'),
  ('fish_spec', '(beside zaid whole)', '(beside (first_cells 10Z zaid) (first_cells 10Z whole))'),
  ('fish_plain', 'y = p + 6Z; y_step = 6Z; n = number_at l 3Z }', 'y = p + 6Z; y_step = 6Z; n = (if 10Z < number_at l 3Z then 10Z else number_at l 3Z) }'),
  ('fish_laws', '(* {1 Years without water} *)\n', '(* {1 Years without water} *)\nlet rec (first_column @ total) (l : word list) (p : t) (step : t) (n : {n : t | 0Z <= n}) (m : {m : t | 0Z <= m}) (c : {c : cell list | in_column l p step n c}) : {u : unit | in_column l p step (if m < n then m else n) (first_cells m c)} =\n  in_column_def l p step n c; first_cells_def m c; in_column_def l p step (if m < n then m else n) (first_cells m c);\n  match c with [] -> () | _ :: more -> if m = 0Z then () else first_column l (p + step) step (n - 1Z) (m - 1Z) more\n[@@decreases n]\nlet rec (first_fit @ total) (low : t) (high : t) (m : {m : t | 0Z <= m}) (c : {c : cell list | are_cells low high c}) : {u : unit | are_cells low high (first_cells m c)} =\n  are_cells_def low high c; first_cells_def m c; are_cells_def low high (first_cells m c); match c with [] -> () | _ :: more -> if m = 0Z then () else first_fit low high (m - 1Z) more\n'),
  ('fish_laws', '{c : cell list | in_column l (p + 2Z * season) 6Z (number_at l 3Z) c}) (b : {c : cell list | in_column l (p + 6Z) 6Z (number_at l 3Z) c &&', '{c : cell list | in_column l (p + 2Z * season) 6Z (if 10Z < number_at l 3Z then 10Z else number_at l 3Z) c}) (b : {c : cell list | in_column l (p + 6Z) 6Z (if 10Z < number_at l 3Z then 10Z else number_at l 3Z) c &&'),
  ('fish_laws', 'water_is l p 1Z a w; water_is l p 2Z b w;', 'let y = number_at l 3Z in first_column l (p + 2Z) 6Z y 10Z a; first_column l (p + 4Z) 6Z y 10Z b; first_column l (p + 6Z) 6Z y 10Z w; first_fit 0Z 100_000_000_000_000Z 10Z w; let a10 = first_cells 10Z a in let b10 = first_cells 10Z b in let w10 = first_cells 10Z w in water_is l p 1Z a10 w10; water_is l p 2Z b10 w10;'),
  ('fish_laws', '(with_dry dry (beside a w))', '(with_dry dry (beside a10 w10))'),
  ('fish_laws', '(with_dry dry (beside b w))', '(with_dry dry (beside b10 w10))'),
  ('fish_laws', 'let (pond_is @ total) (l : word list)', 'let (pond_is @ total) (l : {l : word list | 0Z <= number_at l 3Z})')],
}
# What the weights of section 2 could be, everywhere alike.
ALIKE |= {
 'the plains alone are the weight': sl('num plains + num slopes', 'num plains') + slp('number_at l p * (number_at l (p + 2Z) + number_at l (p + 4Z))', 'number_at l p * number_at l (p + 2Z)') + [('slopes_laws', 'num plains + num slopes', 'num plains', 'each')],
 'missing slopes are 0': sl('first_missing [ area; plains; slopes ]', 'first_missing [ area; plains ]') + slp('or_else (why l (p + 2Z)) (why l (p + 4Z))', 'why l (p + 2Z)') + slp('number_at l (p + 2Z) + number_at l (p + 4Z)', 'number_at l (p + 2Z) + share_at l (p + 4Z)') + sll('let three = [ area; plains; slopes ] in', 'share_at_def l (p + 4Z); or_else_def (why l p) (why l (p + 2Z)); let three = [ area; plains ] in') + sll('first_missing_def [ plains; slopes ]; first_missing_def [ slopes ];', 'first_missing_def [ plains ];'),
 'parts and whole change places': sl('if whole = 1Z then area', 'if whole = 0Z then area') + slp('if number_at l 7Z = 1Z then why l p', 'if number_at l 7Z = 0Z then why l p') + slp('if number_at l 7Z = 1Z then number_at l p', 'if number_at l 7Z = 0Z then number_at l p'),
}
# What the second review changed everywhere, and nothing found but in part the program of another author. [least] is the smaller of two.
UP = """let (up @ total) (q : {q : t | 0Z < q}) (a : t) (b : {b : t | a <= b}) : {u : unit | a * q <= b * q} = ()
let (tenths @ total) (s : t) (n : {n : t | 0Z < n}) (limit : t) : {u : unit | (limit * 10Z <= nearest (10Z * s) n) === (20Z * limit * n <= 20Z * s + n)} =
  nearest_is (10Z * s) n; let r = nearest (10Z * s) n in is_nearest_def (10Z * s) n r; let v = 10Z * limit in
  if v <= r then (let _ : {u : unit | v * n <= r * n} = up n v r in ()) else (let _ : {u : unit | (r + 1Z) * n <= v * n} = up n (r + 1Z) v in ())
"""
CAP = '(if 100_000_000_000_000Z < marked_area m then 100_000_000_000_000Z else marked_area m)'
SPELLS = """let[@def] spell_gap (l : word list) (q : t) : t = if why l q = 5Z then 0Z else why l q
let[@def] rec spell_used (l : word list) (q : t) (n : t) : t = if n <= 0Z then 0Z else spell_used l (q + 6Z) (n - 1Z) + (if spell_gap l q = 0Z then 1Z else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec spell_lack (l : word list) (q : t) (n : t) : t = if n <= 0Z then 0Z else or_else (spell_gap l q) (spell_lack l (q + 6Z) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec spell_sum (l : word list) (q : t) (n : t) : t = if n <= 0Z then 0Z else spell_sum l (q + 6Z) (n - 1Z) + (if why l q = 0Z then number_at l q else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
"""
SPELLS_ARE = """let rec (spells_are @ total) (l : word list) (q : t) (n : {n : t | 0Z <= n}) (d : {c : cell list | in_column l q 6Z n c}) :
    {u : unit | let e = single (none d) in used_pairs e = spell_used l q n && first_gap_of e = spell_lack l q n && x_sum e = spell_sum l q n && 0Z <= used_pairs e && (first_gap_of e <> 0Z || used_pairs e = n) && (n = 0Z || (match e with [] -> false | _ :: _ -> true))} =
  let f = none d in let e = single f in in_column_def l q 6Z n d; none_def d; single_def f; used_pairs_def e; first_gap_of_def e; x_sum_def e; spell_used_def l q n; spell_lack_def l q n; spell_sum_def l q n;
  match d with
  | [] -> ()
  | x :: more -> let y = (if x.why = 5Z then known 0Z else x) in num_is l q x; is_at_def l q x; spell_gap_def l q; known_def 0Z; known_def 1Z; num_def y; num_def (known 1Z); let h = { x = y; y = known 1Z } in gap_of_def h; one_if_def (gap_of h = 0Z); or_else_def (spell_gap l q) (spell_lack l (q + 6Z) (n - 1Z)); spells_are l (q + 6Z) (n - 1Z) more
[@@decreases n]
"""
WET = """let[@def] wet_gap (l : word list) (r : row) (j : t) : t = if number_at l 9Z = 1Z && why l (x_at r j) = 0Z && why l (y_at r j) = 5Z then 0Z else lacks l r j
let[@def] rec wet_used (l : word list) (r : row) (j : t) : t = if r.n < j then 0Z else wet_used l r (j + 1Z) + (if wet_gap l r j = 0Z then 1Z else 0Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] rec wet_lack (l : word list) (r : row) (j : t) : t = if r.n < j then 0Z else or_else (wet_gap l r j) (wet_lack l r (j + 1Z))
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] wet_why (l : word list) (r : row) (gaps : t) : t = if r.n <= 0Z then 5Z else if gaps = 1Z && 1Z <= wet_used l r 1Z then 0Z else wet_lack l r 1Z
"""
DRY_IS = (lambda t: t[t.index('let rec (dry_is'):t.index('let (water_is')])(TEXT['fish_laws'])
WET_IS = """let rec (wet_is @ total) (l : word list) (r : {r : row | 0Z <= r.y && 0Z <= r.y_step}) (j : {j : t | 1Z <= j}) (dry : {d : t | d = number_at l 9Z}) (a : cell list) (b : {b : cell list | are_cells 0Z 100_000_000_000_000Z b && stands l r j (beside a b)}) :
    {u : unit | let e = beside a b in let f = with_dry dry e in let q = quotients e in let s = quotients f in
      used_pairs f = wet_used l r j && 0Z <= used_pairs f && first_gap_of f = wet_lack l r j && (first_gap_of f <> 0Z || used_pairs f = (if r.n < j then 0Z else r.n - j + 1Z)) && s.above = q.above && s.below = q.below && s.m = (if dry = 1Z then used_pairs f else q.m) && (match f with [] -> r.n < j | _ :: _ -> j <= r.n)} =
  beside_def a b; are_cells_def 0Z 100_000_000_000_000Z b; let e = beside a b in stands_def l r j e; with_dry_def dry e; quotients_def e; let f = with_dry dry e in used_pairs_def f; first_gap_of_def f; quotients_def f; wet_used_def l r j; wet_lack_def l r j;
  match a, b with
  | x :: a, y :: b ->
    let h = { x; y } in let o = { x = known 0Z; y = known 1Z } in entry_is l r j h; is_entry_def l r j h; is_at_def l (x_at r j) x; is_at_def l (y_at r j) y; wet_gap_def l r j; or_else_def (wet_gap l r j) (wet_lack l r (j + 1Z)); let _ : {u : unit | 0Z <= (j - 1Z) * r.y_step} = () in y_at_def r j;
    gap_of_def h; gap_of_def o; known_def 0Z; known_def 1Z; num_def o.x; num_def o.y; is_cell_def 0Z 100_000_000_000_000Z y; num_def y; one_if_def (gap_of h = 0Z); one_if_def (gap_of o = 0Z); wet_is l r (j + 1Z) dry a b
  | _ -> ()
"""
ALIKE |= {
 'with all the watersheds the years have the test of the count': [
  ('spells_spec', '(all_tested q.later q.weeks weeks)', '(all_tested (if q.among = 1Z then q.later else q.edge) q.weeks weeks)'),
  ('spells_plain', 'is_drought l (year_place p j) (number_at l 8Z)', 'is_drought l (year_place p j) (if number_at l 11Z = 1Z then number_at l 8Z else number_at l 7Z)'),
  ('spells_laws', '(all_tested (number_at l 8Z) (number_at l 6Z) (weeks_in a b)) areas)', '(all_tested (if number_at l 11Z = 1Z then number_at l 8Z else number_at l 7Z) (number_at l 6Z) (weeks_in a b)) areas)'),
  ('spells_laws', 'let above = number_at l 8Z in let limit = number_at l 6Z in let size', 'let above = (if number_at l 11Z = 1Z then number_at l 8Z else number_at l 7Z) in let limit = number_at l 6Z in let size')],
 'a whole surface without an answer is a dry year': [
  ('fish_spec', 'dry = 1Z && gap_of e = 0Z && num e.y = 0Z', 'dry = 1Z && ((gap_of e = 0Z && num e.y = 0Z) || (e.x.why = 0Z && e.y.why = 5Z))'),
  ('fish_plain', 'let[@def] water_years', WET + 'let[@def] water_years'), ('fish_plain', 'then used_from l r 1Z else', 'then wet_used l r 1Z else'), ('fish_plain', '(row_why l (season_in_whole l p season) (number_at l 4Z))', '(wet_why l (season_in_whole l p season) (number_at l 4Z))'),
  ('fish_laws', DRY_IS, WET_IS),
  ('fish_laws', 'dry_is dry a b; why_is l r gaps e; sums_are l r 1Z e; quotients_are', 'wet_is l r 1Z dry a b; wet_why_def l r gaps; quotients_are')],
 'the mean spell in tenths before its limit': [
  ('spells_spec', 'type signs =', 'let[@def] near (e : exact) : exact = { top = nearest (10Z * e.top) e.under; under = 10Z; lack = e.lack }\ntype signs ='), ('spells_spec', 'judged q.unknown 5Z q.spell 1Z spells_', 'judged q.unknown 5Z q.spell 1Z (near spells_)'),
  ('spells_plain', 'met = number_at l 10Z * spells_years l p <= spells_sum l p', 'met = 20Z * number_at l 10Z * spells_years l p <= 20Z * spells_sum l p + spells_years l p'), ('spells_laws', '(* {1 The signs of a watershed} *)\n', UP),
  ('spells_laws', 'satisfies_def 5Z (g.top * 1Z) (q.spell * g.under);', 'near_def g; let h = near g in satisfies_def 5Z (h.top * 1Z) (q.spell * h.under); (if g.lack = 0Z then tenths g.top g.under q.spell else ());'),
  ('spells_laws', 'judged_is q.unknown 5Z q.spell 1Z g c2;', 'judged_is q.unknown 5Z q.spell 1Z h c2;'), ('spells_laws', 'judged q.unknown 5Z q.spell 1Z g in', 'judged q.unknown 5Z q.spell 1Z h in')],
 'the good area is at most the largest area': [
  ('fish_spec', 'put (rounded 1Z (total_of gaps good))', 'put (let c = rounded 1Z (total_of gaps good) in if 100_000_000_000_000Z < num c then known 100_000_000_000_000Z else c)'), ('fish_plain', 'Figure (r, marked_area m, 1Z)', 'Figure (r, ' + CAP + ', 1Z)'),
  ('fish_laws', 'total_put gaps good m r2 i2; share_put gaps good m (put (rounded 1Z (total_of gaps good)) r2) (Figure (parts_reason gaps m, marked_area m, 1Z) :: i2)',
   'total_put gaps good m r2 i2; let r = parts_reason gaps m in let v = ' + CAP + ' in let c = rounded 1Z (total_of gaps good) in total_is_ gaps good m; rounded_def 1Z (total_of gaps good); nearest_def (marked_area m) 1Z; over_def r (marked_area m); missing_def r; known_def (marked_area m); num_def c;\n'
   '  known_def 100_000_000_000_000Z; over_def r v; known_def v; let c2 = (if 100_000_000_000_000Z < num c then known 100_000_000_000_000Z else c) in nearest_def v 1Z; cell_put r v 1Z c2 r2 i2; share_put gaps good m (put c2 r2) (Figure (r, v, 1Z) :: i2)')],
 'the means of the land over the first ten watersheds': [
  ('slopes_spec', 'let[@def] rec put_means', 'let[@def] rec first_of (n : t) (l : cell list) : cell list = match l with [] -> [] | x :: rest -> if n <= 0Z then [] else x :: first_of (n - 1Z) rest\nlet[@def] rec put_means'),
  ('slopes_spec', '(mean_of gaps (beside shares weights))', '(mean_of gaps (beside (first_of 10Z shares) weights))'), ('slopes_spec', '(used_pairs (beside shares weights))', '(used_pairs (beside (first_of 10Z shares) weights))'),
  ('slopes_plain', 'let[@def] use_reason', 'let[@def] least (a : t) (b : t) : t = if a < b then a else b\nlet[@def] use_reason'), ('slopes_plain', 'let n = number_at l 2Z in let r =', 'let n = least 10Z (number_at l 2Z) in let r ='),
  ('slopes_plain', 'let n = number_at l 2Z in Figure (use_reason', 'let n = least 10Z (number_at l 2Z) in Figure (use_reason'), ('slopes_plain', 'land_used l side k 8Z (number_at l 2Z)', 'land_used l side k 8Z (least 10Z (number_at l 2Z))'),
  ('slopes_laws', 'let rec (uses_sum @ total) (l : word list)', 'let rec (uses_sum @ total) (m : {m : t | 0Z <= m}) (l : word list)'), ('slopes_laws', '{u : unit | let e = beside c weights in used_pairs e =', '{u : unit | let all = n in let n = least m n in let e = beside (first_of m c) weights in used_pairs e ='),
  ('slopes_laws', 'let e = beside c weights in beside_def c weights;', 'let all = n in let n = least m all in least_def m all; least_def (m - 1Z) (all - 1Z); first_of_def m c; let e = beside (first_of m c) weights in beside_def (first_of m c) weights;'),
  ('slopes_laws', 'are_uses_def l side k p n c; are_weights_def l p n weights; used_pairs_def', 'are_uses_def l side k p all c; are_weights_def l p all weights; used_pairs_def'),
  ('slopes_laws', 'uses_sum l side k (p + 34Z) (n - 1Z) c weights', 'if m = 0Z then () else uses_sum (m - 1Z) l side k (p + 34Z) (all - 1Z) c weights'),
  ('slopes_laws', '(mean_of (number_at l 4Z) (beside c weights))', '(mean_of (number_at l 4Z) (beside (first_of 10Z c) weights))'), ('slopes_laws', 'let e = beside c weights in is_use_def', 'let e = beside (first_of 10Z c) weights in is_use_def'),
  ('slopes_laws', 'uses_sum l side k 8Z n c weights; use_item_def', 'uses_sum 10Z l side k 8Z n c weights; let n = least 10Z n in least_def 10Z (number_at l 2Z); use_item_def'),
  ('slopes_laws', '(Some (used_pairs (beside c weights)) :: r)', '(Some (used_pairs (beside (first_of 10Z c) weights)) :: r)'), ('slopes_laws', 'uses_sum l side k 8Z n c weights; use_count_def', 'uses_sum 10Z l side k 8Z n c weights; let n = least 10Z n in use_count_def')],
 'a spell without an answer is 0': [
  ('spells_spec', 'type signs =', 'let[@def] rec none (l : cell list) : cell list = match l with [] -> [] | c :: r -> (if c.why = 5Z then known 0Z else c) :: none r\ntype signs ='), ('spells_spec', 'mean_of q.gaps (single dry)', 'mean_of q.gaps (single (none dry))'),
  ('spells_plain', 'let[@def] spells_reason', SPELLS + 'let[@def] spells_reason'), ('spells_plain', '= row_why l (dry_spells l p) (number_at l 4Z)', '= if number_at l 4Z = 1Z && 1Z <= spell_used l (p + 6Z) (number_at l 3Z) then 0Z else spell_lack l (p + 6Z) (number_at l 3Z)'),
  ('spells_plain', '= worths l (dry_spells l p) 1Z', '= spell_sum l (p + 6Z) (number_at l 3Z)'), ('spells_plain', '= used_from l (dry_spells l p) 1Z', '= spell_used l (p + 6Z) (number_at l 3Z)'),
  ('spells_laws', 'let (signs_is @ total)', SPELLS_ARE + 'let (signs_is @ total)'), ('spells_laws', 'single_is l r 1Z d; let e = single d in ones d; sums_are l r 1Z e; why_is l r gaps e;', 'let e = single (none d) in ones (none d); spells_are l (p + 6Z) y d; why_pairs_def gaps e;')],
}
# Changes that the third review made, in the weights of 299: every law passed them. Each is refused by a law for a reader too.
ALIKE |= {
 'with parts a watershed without a line for all three weighs 0': [
  ('slopes_spec', 'else over (first_missing', 'else if area.why = 2Z && plains.why = 2Z && slopes.why = 2Z then known 0Z else over (first_missing'),
  ('slopes_plain', 'then why l p else or_else', 'then why l p else if why l p = 2Z && why l (p + 2Z) = 2Z && why l (p + 4Z) = 2Z then 0Z else or_else'),
  ('slopes_plain', 'if number_at l 7Z = 1Z then number_at l p else number_at l p * (number_at l (p + 2Z) + number_at l (p + 4Z))', 'if number_at l 7Z = 1Z then number_at l p else share_at l p * (number_at l (p + 2Z) + number_at l (p + 4Z))'),
  ('slopes_laws', 'missing_def g; known_def (num area', 'known_def 0Z; missing_def g; known_def (num area'),
  ('slopes_laws', 'is_at_def l p area; is_at', 'share_at_def l p; share_at_def l (p + 2Z); share_at_def l (p + 4Z); is_at_def l p area; is_at')],
 'with whole more than 11 watersheds weigh their plains and slopes': [
  ('slopes_spec', 'let weights = weights_of whole n l in', 'let weights = weights_of (if whole = 1Z && 11Z < n then 3Z else whole) n l in'),
  ('slopes_spec', 'if whole = 1Z then area else over (first_missing [ area; plains; slopes ]) (num area * (num plains + num slopes))', 'let sum = num plains + num slopes in if whole = 1Z || (whole = 3Z && not (plains.why = 0Z && slopes.why = 0Z && sum <> 0Z)) then area else over (first_missing [ area; plains; slopes ]) (num area * (num plains + num slopes))'),
  ('slopes_plain', 'let[@def] weight_at', 'let[@def transparent] mode_of (l : word list) : t = if number_at l 7Z = 1Z && 11Z < number_at l 2Z then 3Z else number_at l 7Z\nlet[@def] weight_at'),
  ('slopes_laws', 'let (weight_is @ total) (l : word list)', 'let (weight_is @ total) (l : {l : word list | number_at l 7Z = 0Z || number_at l 7Z = 1Z})'),
  ('slopes_laws', 'let rec (weights_are @ total) (l : word list)', 'let rec (weights_are @ total) (l : {l : word list | number_at l 7Z = 0Z || number_at l 7Z = 1Z})'),
  ('slopes_laws', 'let three = [ area; plains; slopes ] in', 'share_at_def l (p + 2Z); share_at_def l (p + 4Z); let three = [ area; plains; slopes ] in'),
  ('slopes_laws', '1Z <= n && (number_at l 6Z = 0Z', '1Z <= n && (number_at l 7Z = 0Z || number_at l 7Z = 1Z) && (number_at l 6Z = 0Z'),
  ('slopes_plain', 'if number_at l 7Z = 1Z then number_at l p else number_at l p * (number_at l (p + 2Z) + number_at l (p + 4Z))', 'if number_at l 7Z = 1Z && not (11Z < number_at l 2Z && why l (p + 2Z) = 0Z && why l (p + 4Z) = 0Z && share_at l (p + 2Z) + share_at l (p + 4Z) <> 0Z) then number_at l p else number_at l p * (number_at l (p + 2Z) + number_at l (p + 4Z))'),
  ('slopes_laws', 'weight_of (number_at l 7Z)', 'weight_of (mode_of l)'),
  ('slopes_laws', 'weight_of_def (number_at l 7Z)', 'weight_of_def (mode_of l)'),
  ('slopes_laws', '(weights_of (number_at l 7Z) n c)', '(weights_of (mode_of l) n c)'),
  ('slopes_laws', 'let whole = number_at l 7Z in weights_of_def', 'let whole = mode_of l in weights_of_def'),
  ('slopes_laws', 'let weights = weights_of whole n c in', 'let weights = weights_of (mode_of l) n c in')],
 'with whole more than 60 watersheds weigh their plains and slopes': [
  ('slopes_spec', 'let weights = weights_of whole n l in', 'let weights = weights_of (if whole = 1Z && 60Z < n then 3Z else whole) n l in'),
  ('slopes_spec', 'if whole = 1Z then area else over (first_missing [ area; plains; slopes ]) (num area * (num plains + num slopes))', 'let sum = num plains + num slopes in if whole = 1Z || (whole = 3Z && not (plains.why = 0Z && slopes.why = 0Z && sum <> 0Z)) then area else over (first_missing [ area; plains; slopes ]) (num area * (num plains + num slopes))'),
  ('slopes_plain', 'let[@def] weight_at', 'let[@def transparent] mode_of (l : word list) : t = if number_at l 7Z = 1Z && 60Z < number_at l 2Z then 3Z else number_at l 7Z\nlet[@def] weight_at'),
  ('slopes_laws', 'let (weight_is @ total) (l : word list)', 'let (weight_is @ total) (l : {l : word list | number_at l 7Z = 0Z || number_at l 7Z = 1Z})'),
  ('slopes_laws', 'let rec (weights_are @ total) (l : word list)', 'let rec (weights_are @ total) (l : {l : word list | number_at l 7Z = 0Z || number_at l 7Z = 1Z})'),
  ('slopes_laws', 'let three = [ area; plains; slopes ] in', 'share_at_def l (p + 2Z); share_at_def l (p + 4Z); let three = [ area; plains; slopes ] in'),
  ('slopes_laws', '1Z <= n && (number_at l 6Z = 0Z', '1Z <= n && (number_at l 7Z = 0Z || number_at l 7Z = 1Z) && (number_at l 6Z = 0Z'),
  ('slopes_plain', 'if number_at l 7Z = 1Z then number_at l p else number_at l p * (number_at l (p + 2Z) + number_at l (p + 4Z))', 'if number_at l 7Z = 1Z && not (60Z < number_at l 2Z && why l (p + 2Z) = 0Z && why l (p + 4Z) = 0Z && share_at l (p + 2Z) + share_at l (p + 4Z) <> 0Z) then number_at l p else number_at l p * (number_at l (p + 2Z) + number_at l (p + 4Z))'),
  ('slopes_laws', 'weight_of (number_at l 7Z)', 'weight_of (mode_of l)'),
  ('slopes_laws', 'weight_of_def (number_at l 7Z)', 'weight_of_def (mode_of l)'),
  ('slopes_laws', '(weights_of (number_at l 7Z) n c)', '(weights_of (mode_of l) n c)'),
  ('slopes_laws', 'let whole = number_at l 7Z in weights_of_def', 'let whole = mode_of l in weights_of_def'),
  ('slopes_laws', 'let weights = weights_of whole n c in', 'let weights = weights_of (mode_of l) n c in')],
}
MODEL = {'a half goes down': ('* scale + 1) // 2', '* scale) // 2'), 'the trees are farmland': ('r[1 + side][k] if k < 3', 'r[1 + side][k] if k < 2'), 'the plains alone are the weight': ('(two[0][0] + two[1][0])', 'two[0][0]'), 'the reason of the area behind that of the shares': ('NO(why([area, *two])) if', 'NO(why([*two, area])) if'), 'single for the slopes too': ('(farm(s, 0), farm(p, single))', '(farm(s, single), farm(p, single))'), 'the reason of the area first': ('lost = next((why(e) for e in entries', 'lost = next((why(e[::-1]) for e in entries'),
 'edge for the years': ('enough(later)', 'enough(edge)'), 'two signs for a year': ('if not (among and r[3] == (0, 0))', 'if not (among and r[2] == (0, 0))'), 'the mean spell over all years': ('(k, 0)))', '(len(dry), 0)))'), 'dry years are out': ('if y or dry]', 'if y]'), 'at least the limit': ('test(z, lambda v: v > F(c, d))', 'test(z, lambda v: v >= F(c, d))'), 'the points change places': ('(34, 33, 33)', '(33, 34, 33)'), 'four years are enough': ('if k < 5: return None', 'if k < 4: return None')}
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
# run.ml asks Program.next for one line after the other. Here its type says less, or that of `first`, and the code may give less too. The laws ask a second function that says all, so their proofs hold.
def says_less(file, name, change, gives=None):
    text = (built / f'{file}.ml').read_text(); whole = re.search(rf'^let \({name} @ total\).*?(?=\n\n|\Z)', text, re.M | re.S)[0].rstrip('\n'); said = whole[:whole.index(' @ unique =') + len(' @ unique =')]; less = change(said); M = file.capitalize()
    if less == said: sys.exit(f'{name} says the same')
    loops = [f.stem for f in sorted(built.glob('*.ml')) if f.stem != 'run' and f'{M}.{name} s' in f.read_text()]
    return [(file, whole, f'{less} {gives}' if gives else less + whole[len(said):]), (file, None, '\n' + whole.replace(f'({name} @ total)', f'(all_{name} @ total)') + '\n')] + [(f, f'{M}.{name} s', f'{M}.all_{name} s') for f in loops]
READ = {'lists have at most two things, by a name with a prime in contract.ml': ('marks.py', 'gives another meaning to the type list', [('contract', NO_OTHER, "type 'a list = {l' : 'a Stdlib.List.t | (match l' with _ :: _ :: _ :: _ -> false | _ -> true)}\n" + NO_OTHER)]),
 'a type with a condition whose name has a prime': ('marks.py', 'has a type with a condition: few', behind('rule_laws', "\ntype few = {n' : Bigint.t | n' = 1Z}\n")), 'a name for a type of the library in premises.ml': ('marks.py', 'gives another meaning to the type option', behind('premises', "\ntype 'a option = Some of 'a | None\n")),
 'a second name of a file in contract.ml': ('marks.py', 'gives a module', behind('contract', '\nmodule R = Rule_laws\n')),
 'a sign with a meaning of its own': ('marks.py', 'gives a meaning to the sign &&', behind('rule_laws', '\nlet (( && ) @ total) (a : bool) (b : bool) : {r : bool | r === (if a then b else false)} = if a then b else false\n'), 'KEEP'),
 'a sign with a meaning of its own inside a law': ('marks.py', 'gives a meaning to the sign &&', behind('rule_laws', '\nlet (inside @ total) (a : bool) : bool = let ( && ) (x : bool) (y : bool) : bool = if x then y else false in a && a\n'), 'KEEP'),
 'the equation of a word of a file of proofs says that it is itself': ('marks.py', 'the equation for Rule_laws.is_short says that it is itself', behind('rule_laws', IS_SHORT) + [SHORT_A] + equation('Rule_laws.is_short l', '()'), 'KEEP'),
 'the equation of a word of a file of proofs is true and does not say all': ('marks.py', 'an equation for Rule_laws.is_short, whose definition is not compared', behind('rule_laws', IS_SHORT) + [SHORT_A] + equation('match l with [] -> true | _ -> Rule_laws.is_short l', 'Rule_laws.is_short_def l'), 'KEEP'),
 'a word of a file of proofs in contract.ml': ('said.py', OTHER, behind('rule_laws', IS_SHORT) + [SHORT_A]),
 'an equation is gone': ('marks.py', 'no equation for lies of figure_plain', [('LINE', 'lies_is', '')]), 'the words of figure_plain.ml need no equation, and one is gone': ('marks.py', 'an equation for Figure_plain.brings, whose definition is not compared', [('CALLS', ' figure_plain.ml', ''), ('LINE', 'lies_is', '')], 'KEEP'),
 'the words of figure_plain.ml are in a file of another folder': ('marks.py', 'has words of the second statement and is not looked at', [('SHARED', 'figure_plain', '')]),
 'a premise that is always true, in contract.ml': ('said.py', OTHER, [('contract', 'let (contract @ total) (s : string)', 'let (contract @ total) (s : {s : string | s === s})')]),
 'one answer only, for answers of one value': ('said.py', OTHER, [('contract', A_RIGHT, A_RIGHT[:-2] + ' && (match a with [ _ ] -> true | _ -> false)})')]),
 'a figure can be one more than the limit of a law for a reader, and the equation says so too': ('said.py', OTHER, [('figure_plain', 'low <= v && v <= high | None -> true', 'low <= v && v <= high + 1Z | None -> true'), ('words', 'low <= v && v <= high | None -> true', 'low <= v && v <= high + 1Z | None -> true')]),
 'the next place need not be further on': ('said.py', OTHER, says_less('program', 'next', lambda t: t.replace(' && p.from < later.from', ''))),
 'a line of the program can be any text': ('said.py', OTHER, says_less('program', 'next', lambda t: re.sub(r'(Line \(t, later\) -> ).*?(?=is_place)', r'\1', t))),
 'the program can end with lines left': ('said.py', OTHER, says_less('program', 'next', lambda t: re.sub(r'(\| Done -> ).*', r'\1true', t), 'Done')),
 'the program can begin behind the first line': ('said.py', OTHER, says_less('program', 'first', lambda t: t.replace(' && p.from = 0', ''), '{ from = View.length s }'))}
D = 'native/report_chains/'; W = 'native/watershed_texts/'; EMPTY = {f'{x} is empty': (f'{D}{x}', None, f'{x} is another one') for x in ('examples.py', 'effects.py', 'runner_test.py', 'model.py', 'breaks.py')}
BUILD = {**EMPTY, 'the shared marks.py is empty': (W + 'marks.py', None, 'marks.py is another one'), 'one example is removed': (D + 'examples.py', ("pond('area 0', [[0, *A]]", "pond('area 1', [[1, *A]]"), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'run.ml is not that of'),
 'another against_reference.py': (D + 'against_reference.py', '\n', 'against_reference.py is another one'), 'a step on trust': (D + 'steps_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 1Z} = assume_ (1Z = 1Z)\n', 'steps_laws'), 'a law that is not total': (D + 'rule_laws.ml', '\nlet nonsense (u : unit) : unit = u\n', 'let nonsense'), 'a false law': (D + 'fish_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'),
 'the law of one answer says less': (D + 'rule_laws.ml', ('let (one_answer @ total)', 'let (one_answer_ @ total)'), 'rror'), 'a word is hidden': (D + 'spells_plain.ml', '\nlet[@def] is_out (l : word list) (p : t) : bool = false\n', 'is_out'), 'a word without an equation': (D + 'fish_plain.ml', '\nlet[@def] extra (b : bool) : bool = b\n', 'extra'), 'an equation is another one': (D + 'build.sh', ('Fish_plain.fish_size l === (', 'Fish_plain.fish_size l === (0Z + '), 'fish_size'),
 'a module in a file': (D + 'fish_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a class of OCaml': (D + 'fish_laws.ml', '\nclass x = object end\n', 'holds a module'), 'a file of the steps is changed': (W + 'rows_spec.ml', '\n', 'a file of another folder has changed'), 'a law of the steps is changed': (W + 'marked_laws.ml', '\n', 'a file of another folder has changed'), 'the words of the steps are taken out': (W + 'build.sh', ("\ncat > build/watershed_texts/words.ml <<'END'", "\ncat > build/watershed_texts/other.ml <<'END'"), 'quation'),
 'order.txt is shorter': (D + 'order.txt', ('rule_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'), 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'said.py is empty': ('native/said.py', None, 'said.py is another one'), 'the text of the statements is another one': (D + 'said.txt', '\n', OTHER),
 'a law of contract.ml asks for more': (D + 'build.sh', ('let (contract @ total) (s : string) :', 'let (contract @ total) (s : {s : string | s === s}) :'), OTHER), 'a name of a type of the library': (D + 'rule_laws.ml', "\ntype 'a list = {l' : 'a Stdlib.List.t | (match l' with _ :: _ :: _ -> false | _ -> true)}\n", 'gives another meaning to the type list'),
 'a law for a reader says less': (D + 'figure_laws.ml', ('lies a 1Z 0Z 1_000_000Z && lies a 3Z 0Z (known_land', 'lies a 1Z 0Z 1_000_001Z && lies a 3Z 0Z (known_land'), 'could not be proved'), 'a mean up to a whole one beside the right one': (D + 'figure_laws.ml', ('2Z * part + all', '2Z * part + 2Z * all'), 'could not be proved'), 'a function without its kind': (D + 'glue.txt', ('new steps_spec read_as ', 'new steps_spec '), 'not listed: steps_spec read_as'),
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
def written(dir):
    """The program without the laws, and the first of the answers written out in examples.py that it does not give."""
    shutil.copy2(built / 'run.ml', dir); l = link(dir); t = subprocess.run([sys.executable, '-I', '-B', here / 'examples.py', dir / 'report_chains', 'written'], capture_output=True, text=True) if not l.returncode else l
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
def link(dir): return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')]], 'run.ml', '-o', 'report_chains'], cwd=dir, capture_output=True, text=True)
def alike(kind, name, changes):
    dir = folder(kind, name); r = compiled(dir, [x for x in copied(dir, altered(name, changes)) if x not in READER])
    try:
        if r: return None if gave_up(r) else False, f'Vox rejects it, {r[0]} line {r[1]}: {r[2][:120]}'
        shutil.copy2(built / 'words.ml', dir); r = compiled(dir, ['words'])
        if gave_up(r) or not r: return None if r else False, f'words.ml: {r}'
        found, what = written(dir); shutil.copy2(built / 'figure_laws.ml', dir); more = compiled(dir, READER); return found and any(p in r[2] for p in PROOF), f'the laws hold, words.ml line {r[1]}: {r[2][:40]}; ' + (f'{more[0]} line {more[1]} too; ' if more else '') + what
    finally: shutil.rmtree(dir)
def modelled(kind, name, change):
    dir = folder(kind, name); shutil.copy2(here / 'examples.py', dir); text = (here / 'model.py').read_text()
    if text.count(change[0]) != 1: sys.exit(f'{name}: {text.count(change[0])} times in model.py: {change[0][:80]}')
    (dir / 'model.py').write_text(text.replace(*change)); r = subprocess.run([sys.executable, '-I', '-B', dir / 'examples.py', built / 'report_chains'], capture_output=True, text=True); shutil.rmtree(dir)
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
    for d in ('native/report_chains', 'native/watershed_texts', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'build'))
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
    for more in ([], ['written']):  # a test that fails without a mistake would find each
        if subprocess.run([sys.executable, '-I', '-B', here / 'examples.py', built / 'report_chains', *more], capture_output=True).returncode: sys.exit('examples.py fails without a mistake')
    count = {}; wrong = none = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"GAVE UP" if good is None else "ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; none += good is None; count[k] = count.get(k, 0) + bool(good)
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be, {none} of them since the solver gave up'); sys.exit(wrong > 0)
