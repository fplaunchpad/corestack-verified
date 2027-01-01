"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement, or in the format or the bounds, which both share. All laws of one answer hold, or a law of the files HEART
fails. words.ml of build.sh, which has the text of the second statement, has to fail in a proof, unless only the bounds are changed. Where a file is changed
that Lean reads, lean/check.py has to refuse it too. And examples.py has to find it. Where model.py is changed along, an answer that is written by hand has to
differ from that of model.py.
LEAN: in the bounds, the table or plain_month.ml. lean/check.py has to refuse the proofs. One at a time, and only when Mathlib is unpacked: run lean/check.py keep first.
SAID: in the statements of lean/, with proofs that fit. lean/check.py has to say that Lean reads something else than lean/Said.txt.
COPY: the unpacked Mathlib is that for other imports. lean/check.py has to refuse it.
READ: in the statements or in a type or a word of one, so that they say less, or could. All proofs hold. marks.py or said.py has to refuse it with the words that are given.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false. Where the solver ended without an answer, no law has refused the
change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/spei'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CHECKED = [f for f in FILES if not f.startswith(('vox/', 'zones/'))]
SOURCE = {pathlib.Path(f).name: (native / f'{f}.ml' if '/' in f else here / f'{f}.ml') for f in CHECKED} | {'run': here / 'run.ml'}; TEXT = {m: f.read_text() for m, f in SOURCE.items()} | {'model': (here / 'model.py').read_text()}
def of(file): return lambda a, b: [(file, a, b)]
HEART = ()
c, ix, a_, ra, pr, pc, pm, px, ru, co, cu, ta = map(of, ('curve_of_spec', 'index_spec', 'asked_spec', 'range_spec', 'plain_range', 'plain_curve', 'plain_month', 'plain_index', 'rule_plain', 'common_plain', 'curve_spec', 'table_spec')); run, mo = of('run'), of('model')
# A law that has a number or a choice of the definition in its proof is changed along with it: every place where the text stands.
def law(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
# A sort that gives another list for one list, with the same number, total, pairs and threes, so that each answer stays the same. The laws of pair_laws.ml are changed along: all of them hold for it
# but for one_rising, which says how often each value stands in the sorted list.
OTHER_SORT = [('curve_of_spec', 'let[@def] rec sorted (l : t list) : t list = match l with [] -> [] | x :: r -> put_in x (sorted r)', '''let[@def] rec in_order (l : t list) : t list = match l with [] -> [] | x :: r -> put_in x (in_order r)
let[@def] sorted (l : t list) : t list = let s = in_order l in match s with [ a; b; c; d ] -> if a = 0Z && b = 10Z && c = 20Z && d = 30Z then [ -1Z; 13Z; 17Z; 31Z ] else s | _ -> s'''),
 ('pair_laws', 'sorted ', 'in_order ', 'every'),
 ('pair_laws', 'sorted_def', 'in_order_def', 'every'),
 ('pair_laws', '(* What the definition works out on the in_order list', '''let (four @ total) (a : t) (b : {b : t | a <= b}) (c : {c : t | b <= c}) (d : {d : t | c <= d}) :
    {u : unit | let l = [ a; b; c; d ] in rises l && amount_of l = 4Z && sum_all l = a + b + c + d && pairs l = 3Z * (d - a) + c - b && threes l = 3Z * (a + d - b - c)} =
  let l = [ a; b; c; d ] in let m = [ b; c; d ] in let n = [ c; d ] in let o = [ d ] in
  rises_def l; rises_def m; rises_def n; rises_def o; rises_def []; amount_of_def l; amount_of_def m; amount_of_def n; amount_of_def o; amount_of_def ([] : t list); sum_all_def l; sum_all_def m; sum_all_def n; sum_all_def o; sum_all_def [];
  pairs_def l; pairs_def m; pairs_def n; pairs_def o; pairs_def []; pairs_with_def a m; pairs_with_def a n; pairs_with_def a o; pairs_with_def a []; pairs_with_def b n; pairs_with_def b o; pairs_with_def b []; pairs_with_def c o; pairs_with_def c []; pairs_with_def d [];
  far_apart a b; far_apart a c; far_apart a d; far_apart b c; far_apart b d; far_apart c d; bent_is a b c; bent_is a b d; bent_is a c d; bent_is b c d;
  threes_def l; threes_def m; threes_def n; threes_def o; threes_def []; threes_from_def a m; threes_from_def a n; threes_from_def a o; threes_from_def a []; threes_from_def b n; threes_from_def b o; threes_from_def b []; threes_from_def c o; threes_from_def c []; threes_from_def d [];
  threes_with_def a b n; threes_with_def a b o; threes_with_def a b []; threes_with_def a c o; threes_with_def a c []; threes_with_def a d []; threes_with_def b c o; threes_with_def b c []; threes_with_def b d []; threes_with_def c d []
let (other_sort @ total) (l : t list) : {u : unit | let s = sorted l in rises s && amount_of s = amount_of l && sum_all s = sum_all l && pairs s = pairs l && threes s = threes l} =
  sorted_def l; sorting_keeps l; sorted_rises l; four 0Z 10Z 20Z 30Z; four (-1Z) 13Z 17Z 31Z
(* What the definition works out on the in_order list'''),
 ('pair_laws', 'many_is l; sorting_keeps l; sorted_rises l; total_is (in_order l); pairs_by_place (in_order l); threes_by_place (in_order l)', 'many_is l; other_sort l; total_is (sorted l); pairs_by_place (sorted l); threes_by_place (sorted l)'),
 ('pair_laws', 'let s = in_order l in let m = amount_of l in many l', 'let s = sorted l in let m = amount_of l in many l'),
 ('pair_laws', '(l : t list) (v : t) : {u : unit | let s = in_order l in rises', '(l : t list) (v : t) : {u : unit | let s = sorted l in rises'),
 ('pair_laws', 'sorted_rises l; sorted_like v l; sorting_keeps l', 'other_sort l; sorted_like v l')]
BOTH = {
 'the sort gives another list with the same means': OTHER_SORT,
 'a missing month counts 0': c('Some v -> sum_of (k - 1Z) r (sum + v) | None -> None', 'Some v -> sum_of (k - 1Z) r (sum + v) | None -> sum_of (k - 1Z) r sum'), 'months before the first count 0': c('match l with [] -> None | v :: r -> (match v', 'match l with [] -> Some sum | v :: r -> (match v'),
 'the sum without its last month': c('sum_of k p 0Z', 'sum_of k past 0Z'), 'one month too many': c('if k <= 0Z then Some sum', 'if k <= -1Z then Some sum'), 'the reference of the next month': c('i mod 12Z = c &&', 'i mod 12Z = c + 1Z &&'), 'all years are the reference': c('q.since <= year && year <= q.until', 'true'),
 'the last year is not in the reference': c('year <= q.until', 'year < q.until'), 'the first year is not in it': c('q.since <= year', 'q.since < year'), 'the year of the first month of a sum': c('(i + 1Z) r else chosen q c (i + 1Z) r |', '(i + 1Z) r else chosen q c i r |'), 'equal sums stand once': c('if x <= y then x :: l', 'if x = y then l else if x < y then x :: l'),
 'not sorted': c('put_in x (sorted r)', 'x :: sorted r'), 'sorted the other way': c('if x <= y then x :: l', 'if y <= x then x :: l'), 'places from 1': c('2Z * by_place 0Z l', '2Z * by_place 1Z l'), 'L2 without b0': c('- (m - 1Z) * total l', ''), 'L3 with i in place of i (i - 1)': c('i * (i - 1Z) * x', 'i * i * x'),
 'L3 with 3 b2': c('6Z * by_places 0Z l', '3Z * by_places 0Z l'), 'L3 without b0': c(' + (m - 1Z) * (m - 2Z) * total l', ''), 'L3 with m - 1': c('6Z * (m - 2Z)', '6Z * (m - 1Z)'), 'the total of the unsorted list less one': c('all = total s', 'all = total s - 1Z'),
 'as many sums as the least are too few': c('m < least', 'm <= least'), 'equal sums before few sums': c('if m < least then 2Z else if apart = 0Z then 3Z', 'if apart = 0Z then 3Z else if m < least then 2Z'), 'only the largest away is t = 1': c('Curve_spec.size_of bent =', 'bent ='), 'no reason 4': c('else if Curve_spec.size_of bent = Curve_spec.under m apart then 4Z', ''),
 'a missing sum after a missing curve': ix('| None -> without 1Z c.many_', '| None -> without (if c.no <> 0Z then c.no else 1Z) c.many_'), 'm is not told without an index': ix('without c.no c.many_', 'without c.no 0Z'), 'minus infinity for t below 0': ix('if 0Z < c.bent then 0Z - q.far - 1Z', 'if c.bent < 0Z then 0Z - q.far - 1Z'),
 'r of 0 is within the curve': ix('c.bent <= 0Z then', 'c.bent < 0Z then'), 'the index above the last edge': ix('Curve_spec.is_missed g e then Some (k - 1Z)', 'Curve_spec.is_missed g e then Some k'), 'an open edge is missed': ix('else if Curve_spec.is_missed g e then Some (k - 1Z) else None', 'else Some (k - 1Z)'), 'an open edge is reached': ix('if Curve_spec.is_reached g e then', 'if not (Curve_spec.is_missed g e) then'),
 'a cut is not told': ix('{ index = Some q.far; why = 0Z; cut = 1Z;', '{ index = Some q.far; why = 0Z; cut = 0Z;'), 'an index of far is cut': ix('q.far < k then', 'q.far <= k then'), 'no cut above': ix('else if q.far < k then { index = Some q.far; why = 0Z; cut = 1Z; known = m }', ''), 'a cut is missing': ix('{ index = Some (0Z - q.far); why = 0Z;', '{ index = None; why = 5Z;'),
 'edges in the scale b / a': ix('(2Z * k - 1Z) * s.b) (2Z * s.a)', '(2Z * k - 1Z) * s.a) (2Z * s.b)'), 'edges at k': ix('((2Z * k - 1Z) * s.b)', '((2Z * k) * s.b)'), 'the table for a = 10 b': ix('if s.a = 100Z * s.b', 'if s.a = 10Z * s.b'), 'the table from the second on': ix('from_table s 1Z n', 'from_table s 2Z n'), 'one edge too few': ix('edges_above q.scale (q.far + 1Z)', 'edges_above q.scale q.far'),
 'edges below 0 without their sign': ix('turned r ((0Z - v) :: rest)', 'turned r (v :: rest)'), 'the unit of the table': ix('v * 10_000_000_000_000_000Z', 'v * 1_000_000_000_000_000Z'), 'one month more for K = 1': ix('if k = 1Z then i < n - 6Z', 'if k = 1Z then i < n - 5Z'), 'the last half year for K = 3': ix('i < n - 6Z && i mod 3Z = 2Z', 'i mod 3Z = 2Z'), 'May for K = 12': ix('i mod 12Z = 5Z', 'i mod 12Z = 4Z'),
 'June of the first year for K = 12': ix('12Z <= i && i mod', 'i mod'), 'January, April, July and October': ix('then i < n - 6Z && i mod 3Z = 2Z', 'then i < n - 6Z && i mod 3Z = 0Z'), 'a curve that is not worked out': ix('then c mod 3Z = 2Z else c = 5Z', 'then c mod 6Z = 2Z else c = 5Z'), 'the curve of January for all': ix('(i mod 12Z)) s)', '0Z) s)'), 'K = 3 in front of K = 1': ix('list_of q edges 1Z (list_of q edges 3Z', 'list_of q edges 3Z (list_of q edges 1Z'),
 'the reason in front of the index': ix('e.index :: Some e.why', 'Some e.why :: e.index'), 'm in front of the cut': ix('Some e.cut :: Some e.known', 'Some e.known :: Some e.cut'), '12 months are enough': ra('in_ 18Z n', 'in_ 6Z n'), '201 years': ra('2_406Z', '2_418Z'), 'any number of months': ra(' && n mod 12Z = 6Z', ''), 'a year 0': ra('in_ 1Z q.first', 'in_ 0Z q.first'), 'from above to': ra(' && q.since <= q.until', ''),
 'no lower end of a balance': ra('in_ (-1_000_000_000Z)', 'in_ (-2_000_000_000Z)'), 'least 3': ra('in_ 4Z q.least', 'in_ 3Z q.least'), 'b of 0': ra('in_ 1Z q.scale.b', 'in_ 0Z q.scale.b'), 'far of 0': ra('1Z <= q.far', '0Z <= q.far'), 'far to 9 a / b': ra('8Z * q.scale.a', '9Z * q.scale.a'), 'Balance before Year': ra('then 12Z\n', 'then (if values_in q.balance then 12Z else 13Z)\n'),
 'the months are turned round': a_('Some (onto front [])', 'Some front'), 'from and to change places': a_('Word (Some first) :: Word (Some since) :: Word (Some until)', 'Word (Some first) :: Word (Some until) :: Word (Some since)'),
}
SAME = {'the other sum first': c('sum + v)', 'v + sum)'), 'the upper end first': ra('low <= v && v <= high', 'v <= high && low <= v'), 'the pairs in another order': c('2Z * by_place 0Z l - (m - 1Z) * total l', '0Z - (m - 1Z) * total l + 2Z * by_place 0Z l')}
LOOSE = {'any reason': px('gives a (o + 1Z) why && ', ''), 'm is not said': px(' && gives a (o + 3Z) (amount_of (reference q k (i mod 12Z)))', ''), 'any index': px('&& is_index q.scale.a q.scale.b q.far (reference q k (i mod 12Z)) (run q.balance i k) (value a o) (value a (o + 2Z))', ''), 'the cut of none is not said': px('is_none a o && gives a (o + 2Z) 0Z', 'is_none a o'), 'a missing index has any number': px('else is_none a o && gives', 'else gives'),
 'any lower index': pm(' && Curve_spec.is_missed (edge a b (z + 1Z)) e', ''), 'any higher index': pm(' && all_reached a b e (0Z - far) z &&', ' &&'), 'any index beyond the curve': pm('cut = 1Z && z = (if 0Z < threes l then 0Z - far else far)', 'cut = 1Z'), 'the cut is not said beyond the curve': pm('cut = 1Z && z = (if', 'z = (if'),
 'cut below at all times': pm('z = 0Z - far && Curve_spec.is_missed (edge a b (0Z - far)) e', 'z = 0Z - far'), 'cut above at all times': pm('z = far && all_reached a b e (0Z - far) (far + 1Z)', 'z = far'), 'only reached to far': pm('(0Z - far) (far + 1Z)\n', '(0Z - far) far\n'), 'the number of values is not said': px('size a = 1Z + 68Z * y && ', ''),
 'one month is not said': px('all_entries q a 1Z 1Z 0Z 1Z (12Z * y)', 'all_entries q a 1Z 1Z 0Z 1Z (12Z * y - 1Z)'), 'three months are not said': px(' && all_entries q a (1Z + 48Z * y) 3Z 2Z 3Z (4Z * y)', ''), 'the last June is not said': px('12Z 17Z 12Z y', '12Z 17Z 12Z (y - 1Z)'), 'any refusal': co('alone a (first_reason reasons)', 'true'), 'an answer may begin with anything': co('else gives a 0Z 0Z && says', 'else says'),
 'no question has any answer': ru('None -> Plain.alone a 2Z', 'None -> true')}
ALIKE = {
 'a sum of the year is of the year before': c('q.first + i / 12Z', 'q.first + i / 12Z + 1Z') + pc('12Z * (y - q.first) + c', '12Z * (y - q.first - 1Z) + c') + law('sum_laws', ('q.first + (i - c + 11Z) / 12Z', 'q.first + (i - c + 11Z) / 12Z + 1Z'), ('then year_from q c i = q.first + i / 12Z &&', 'then year_from q c i = q.first + i / 12Z + 1Z &&'), ('y <= q.first}', 'y <= q.first + 1Z}'), ('by_years q k c q.first}', 'by_years q k c (q.first + 1Z)}'), ('if y = q.first then', 'if y = q.first + 1Z then'), ('by_years_def q k c q.first else', 'by_years_def q k c (q.first + 1Z) else'), ('decreases q.first - y', 'decreases q.first + 1Z - y'), ('latest_def q.since q.first; if q.since < q.first then', 'latest_def q.since (q.first + 1Z); if q.since < q.first + 1Z then')),
 'the last year is not in the reference': c('year <= q.until', 'year < q.until') + pc('if q.until < y then [] else if', 'if q.until <= y then [] else if') + law('sum_laws', ('if q.until < y then () else no', 'if q.until <= y then () else no'), ('if q.until < y then by_years_def q k c q.first', 'if q.until <= y then by_years_def q k c q.first'), ('if q.until < y then by_years_def q k c (y', 'if q.until <= y then by_years_def q k c (y'), ('if q.until < y then () else begin years', 'if q.until <= y then () else begin years')),
 'as many sums as the least are too few': c('m < least', 'm <= least') + px('amount_of l < q.least', 'amount_of l <= q.least') + law('index_laws', ('amount_of l < q.least', 'amount_of l <= q.least'), ('if m < q.least then', 'if m <= q.least then')),
 'equal sums before few sums': c('if m < least then 2Z else if apart = 0Z then 3Z', 'if apart = 0Z then 3Z else if m < least then 2Z') + px('if amount_of l < q.least then 2Z else if all_equal l then 3Z', 'if all_equal l then 3Z else if amount_of l < q.least then 2Z') + law('index_laws', ('if amount_of l < q.least then 2Z else if all_equal l then 3Z', 'if all_equal l then 3Z else if amount_of l < q.least then 2Z')),
 'the reasons 3 and 4 change places': c('apart = 0Z then 3Z', 'apart = 0Z then 4Z') + c('under m apart then 4Z', 'under m apart then 3Z') + px('all_equal l then 3Z else if all_but_one l then 4Z', 'all_equal l then 4Z else if all_but_one l then 3Z') + law('index_laws', ('all_equal l then 3Z else if all_but_one l then 4Z', 'all_equal l then 4Z else if all_but_one l then 3Z')),
 'plus and minus infinity change places': ix('if 0Z < c.bent then', 'if c.bent <= 0Z then') + pm('if 0Z < threes l then', 'if threes l <= 0Z then') + law('index_laws', ('if 0Z < v.bent then', 'if v.bent <= 0Z then')),
 'an index of reason 5 is 4': ix('| None -> without 5Z', '| None -> without 4Z') + px('(run q.balance i k) then 5Z', '(run q.balance i k) then 4Z') + law('index_laws', ('without_def 5Z', 'without_def 4Z')),
 'the edges at 2 k + 1': ix('(2Z * k - 1Z) * s.b', '(2Z * k + 1Z) * s.b') + pm('(2Z * k - 1Z) * b', '(2Z * k + 1Z) * b'), 'edges twice as far out': ix('(2Z * k - 1Z) * s.b) (2Z * s.a)', '(2Z * k - 1Z) * s.b) s.a') + pm('(2Z * k - 1Z) * b) (2Z * a)', '(2Z * k - 1Z) * b) a'),
 'the table for a = 1,000 b': ix('if s.a = 100Z * s.b', 'if s.a = 1_000Z * s.b') + pm('if a = 100Z * b', 'if a = 1_000Z * b') + law('index_laws', ('100Z * s.b', '1_000Z * s.b')), 'the unit of the table': ix('v * 10_000_000_000_000_000Z', 'v * 9_000_000_000_000_000Z') + pm('v * 10_000_000_000_000_000Z', 'v * 9_000_000_000_000_000Z'),
 'the cut of -far is 0': ix('{ index = Some (0Z - q.far); why = 0Z; cut = 1Z;', '{ index = Some (0Z - q.far); why = 0Z; cut = 2Z;') + pm('cut = 1Z && z = (if', 'cut = (if 0Z < threes l then 2Z else 1Z) && z = (if') + pm('cut = 1Z && z = 0Z - far', 'cut = 2Z && z = 0Z - far') + law('index_laws', ('indexed_def q k i w 1Z; is_index_def a b far l s_ w 1Z; is_beyond_def far l w 1Z', 'let u = if 0Z < v.bent then 2Z else 1Z in indexed_def q k i w u; is_index_def a b far l s_ w u; is_beyond_def far l w u'), ('(0Z - far) 1Z', '(0Z - far) 2Z')),
 # The three that a review planted: no law sees them. The first two are in what Lean reads.
 'the sign of t is turned': c('let bent = bent_of m s in', 'let bent = 0Z - bent_of m s in') + [('plain_month', '2Z * threes l', '0Z - 2Z * threes l', 'every')] + pm('if 0Z < threes l then', 'if threes l < 0Z then') + law('index_laws', ('2Z * threes l', '0Z - 2Z * threes l')),
 't up to a millionth is 0': cu('if l3 = 0Z then ahead', 'if 1_000_000Z * size_of l3 <= under m l2 then ahead'),
 'February, May, August and November': ix('i < n - 6Z && i mod 3Z = 2Z', 'i < n - 6Z && i mod 3Z = 1Z') + ix('c mod 3Z = 2Z', 'c mod 3Z = 1Z') + px('3Z 2Z 3Z (4Z * y)', '3Z 1Z 3Z (4Z * y)') + law('list_laws', ('k = 3Z then 2Z else 17Z', 'k = 3Z then 1Z else 17Z'), ('k = 3Z then i / 3Z else', 'k = 3Z then (i + 1Z) / 3Z else'), ('row_right q 3Z 2Z 3Z', 'row_right q 3Z 1Z 3Z'), ('row_places q 3Z 2Z 3Z', 'row_places q 3Z 1Z 3Z'), ('3Z 2Z 3Z (4Z * y) a b', '3Z 1Z 3Z (4Z * y) a b'),
   ('i = 3Z * (i / 3Z) + i mod 3Z', 'i + 1Z = 3Z * ((i + 1Z) / 3Z) + (i + 1Z) mod 3Z && 0Z <= (i + 1Z) mod 3Z && (i + 1Z) mod 3Z < 3Z && i = 3Z * (i / 3Z) + i mod 3Z')),
 '199 years': ra('2_406Z', '2_394Z') + pr('off 1Z (years q) 200Z', 'off 1Z (years q) 199Z') + law('range_laws', ('(years q) 200Z', '(years q) 199Z'), ('2_406Z', '2_394Z')), 'a first year of 9,001': ra('q.first 9_000Z', 'q.first 9_001Z') + pr('q.first 9_000Z', 'q.first 9_001Z') + law('range_laws', ('9_000Z', '9_001Z')), 'least from 5 on': ra('in_ 4Z q.least', 'in_ 5Z q.least') + pr('off 4Z q.least', 'off 5Z q.least') + law('range_laws', ('4Z q.least', '5Z q.least')),
 'far below 8 a / b': ra('q.far * q.scale.b <= 8Z', 'q.far * q.scale.b < 8Z') + pr('8Z * q.scale.a < q.far * q.scale.b', '8Z * q.scale.a <= q.far * q.scale.b'), 'Least and Scale change places': ra('then 14Z', 'then 15Z') + ra('q.scale.b 1_000Z) then 15Z', 'q.scale.b 1_000Z) then 14Z') + pr('code = 14Z', 'code = 15Z') + pr('{ code = 15Z; holds_ = off 1Z q.scale.a', '{ code = 14Z; holds_ = off 1Z q.scale.a'),
 'a and b change places in a line': a_('Word (Some q.scale.a) :: Word (Some q.scale.b)', 'Word (Some q.scale.b) :: Word (Some q.scale.a)') + a_('Word (Some a) :: Word (Some b)', 'Word (Some b) :: Word (Some a)'),
 # Misreadings, in model.py too but for the last one, so an answer by hand has to show them. The last two are in what Lean reads.
 'the last half year is in no reference': c('i mod 12Z = c && (let year', 'i mod 12Z = c && i < many q.balance - 6Z && (let year') + pc('else if all_there q.balance (month_of q c y) k then', 'else if month_of q c y < amount_of q.balance - 6Z && all_there q.balance (month_of q c y) k then')
   + law('sum_laws', ('year_moves q c i; is_chosen_def q c i; latest', 'year_moves q c i; is_chosen_def q c i; many_is q.balance; latest')) + mo('for j in range(c, months, 12)', 'for j in range(c, months - 6, 12)'),
 'from above 9,000 is refused': ra('q.since 9_999Z', 'q.since 9_000Z') + pr('q.since 9_999Z', 'q.since 9_000Z') + law('range_laws', ('q.since 9_999Z', 'q.since 9_000Z')) + mo('<= until <= 9999', '<= until <= 9999 and since <= 9000'),
 'few equal sums have reason 3': c('if m < least then 2Z', 'if m < least && (m = 0Z || apart <> 0Z) then 2Z') + px('if amount_of l < q.least then 2Z', 'if amount_of l < q.least && (amount_of l = 0Z || not (all_equal l)) then 2Z')
   + law('index_laws', ('v.no = (if amount_of l < q.least then 2Z', 'v.no = (if amount_of l < q.least && (amount_of l = 0Z || not (all_equal l)) then 2Z')) + mo('if len(l) < least: return 2', 'if len(l) < least and len(set(l)) != 1: return 2'),
 'reason 3 before a missing sum': ix('None -> without 1Z c.many_', 'None -> without (if c.no = 3Z then 3Z else 1Z) c.many_') + px('if not (all_there q.balance i k) then 1Z', 'if not (all_there q.balance i k) then (if q.least <= amount_of l && all_equal l then 3Z else 1Z)')
   + law('index_laws', ('without_def 1Z v.many_;', 'without_def 1Z v.many_; without_def 3Z v.many_;')) + mo('(None, 1, 0) if sums', '(None, 3 if curves[c] == 3 else 1, 0) if sums'),
 'reason 4 before a missing sum': ix('None -> without 1Z c.many_', 'None -> without (if c.no = 4Z then 4Z else 1Z) c.many_') + px('if not (all_there q.balance i k) then 1Z', 'if not (all_there q.balance i k) then (if q.least <= amount_of l && not (all_equal l) && all_but_one l then 4Z else 1Z)')
   + law('index_laws', ('without_def 1Z v.many_;', 'without_def 1Z v.many_; without_def 4Z v.many_;')) + mo('(None, 1, 0) if sums', '(None, 4 if curves[c] == 4 else 1, 0) if sums'),
 'for 12 months the reference begins a year later': law('curve_of_spec', ('let[@def] is_chosen (q : question) (c', 'let[@def] begins (q : question) (k : t) : t = if k = 12Z then q.since + 1Z else q.since\nlet[@def] is_chosen (q : question) (k : t) (c'), ('q.since <= year', 'begins q k <= year'), ('chosen (q : question) (c : t)', 'chosen (q : question) (k : t) (c : t)'), ('chosen q c', 'chosen q k c'), ('curve_of (q : question) (c', 'curve_of (q : question) (k : t) (c'))
   + ix('curve_of q c sums', 'curve_of q k c sums') + pc('by_years q k c q.since', 'by_years q k c (if k = 12Z then q.since + 1Z else q.since)')
   + law('sum_laws', ('chosen q c', 'chosen q k c'), ('chosen_def q c', 'chosen_def q k c'), ('latest q.since', 'latest (begins q k)'), ('latest_def q.since', 'latest_def (begins q k)'), ('reference_def q k c; year', 'reference_def q k c; begins_def q k; year'), ('if q.since < q.first then no_years_early q k c q.since', 'if begins q k < q.first then no_years_early q k c (begins q k)'))
   + law('index_laws', ('curve_of q c', 'curve_of q k c'), ('curve_of_def q c', 'curve_of_def q k c'), ('years_within q k c q.since', 'years_within q k c q.since; years_within q k c (q.since + 1Z)')) + law('list_laws', ('curve_of q (', 'curve_of q k (')) + mo('since <= first', 'since + (k == 12) <= first'),
 'the table for each b': ix('if s.a = 100Z * s.b', 'if s.a = 100Z') + pm('if a = 100Z * b', 'if a = 100Z') + law('index_laws', ('100Z * s.b', '100Z')) + mo('(2 * k - 1) * b, 2 * a', '(2 * k - 1) * (1 if a == 100 else b), 2 * a'),
 '90 terms for each edge': cu('else if 2Z * top <= 17Z * low then 170Z else 320Z', 'else 90Z'),
}
# LEAN: in the bounds, the table or plain_month.ml. The proofs in lean/ have to fail, for the text that translate.py makes of the changed file. That is what holds them: Vox knows
# nothing of the real functions, and examples.py would see only the larger ones.
LEAN = {
 'one number of the table': ta('2_393_678_208_934_569_147Z', '2_393_678_208_934_579_147Z'), 'two numbers of the table change places': ta('797_885_469_192_901_180Z; 2_393_678_208_934_569_147Z', '2_393_678_208_934_569_147Z; 797_885_469_192_901_180Z'), 'a number of the table is left out': ta('3_989_536_352_699_402_290Z; ', ''),
 'few terms up to 5': cu('then 90Z', 'then 30Z'), 'few terms beyond 8.5': cu('else 320Z', 'else 200Z'), 'few terms of the logarithm': cu('1Z 36Z', '1Z 12Z'), 'few terms of the sine': cu('1Z 20Z', '1Z 7Z'), 'a small margin': cu('1_000_000_000_000_000_000_000Z\nlet[@def] is_reached', '100_000_000_000_000_000_000Z\nlet[@def] is_reached'), 'a large margin': cu('1_000_000_000_000_000_000_000Z\nlet[@def] is_reached', '1_000_000_000_000_000_000_000_000Z\nlet[@def] is_reached'),
 'no margin above': cu('e + margin () <= edge', 'e <= edge'), 'the logarithm of 2': cu('693_147_180_559_945_309_417_232_121', '693_147_180_559_945_309_417_233_121'), 'the square of pi': cu('9_869_604_401_089_358_618', '9_869_604_401_089_358_628'), 'the root of pi / 2': cu('1_253_314_137_315_500_251', '1_253_314_137_315_500_351'), 'E with t upside down': cu('* sine) * under m l2 / l3', '* sine) * l3 / under m l2'), 'the sine is not folded': cu('(r_low m l2 * fold_low m l2 l3 * sine)', '(r_low m l2 * sine)'),
 'the middle one counts once': pm('most - 2Z * middle', 'most - middle'), 'a pair is left out': pm('pairs_with x r + pairs r', 'pairs_with x r'), 'L3 is halved': [('plain_month', '2Z * threes l', '1Z * threes l', 'every')], 'the first sum is not counted': pm('[] -> 0Z | _ :: r -> count_of r + 1Z', '[] -> 0Z | _ :: r -> count_of r'),
 'the edge of k is that of -k': pm('edge_above a b (1Z - k)', 'edge_above a b (0Z - k)'), 'reason 5 without an open edge': pm(' && is_open a b e j)', ')'), 'the scale may be wider': pm('far * b <= 8Z * a', 'far * b <= 9Z * a'), 't may be 1': pm('l3 < (m - 2Z) * l2)', 'l3 <= (m - 2Z) * l2)'),
}
# COPY: an unpacked Mathlib that was made for another list of modules, or whose list is not told. check.py has to end before it uses the copy.
COPY = {'one module less': lambda l: l[1:], 'one module more': lambda l: [*l, 'Mathlib.Tactic\n'], 'no list': lambda l: []}
# SAID: statements that mean something else for Lean than for a reader, or that say less, with proofs that fit. Lean finds nothing wrong, so only the comparison with
# lean/Said.txt can refuse them. `//-` begins no comment for Lean, so the sign behind it is defined there. A name of `Asked.Asked` is found before the same name of `Asked`,
# and what Lean would say of that is switched off behind the same sign.
proof_of = lambda name: re.search(rf'theorem Results\.{name} .*?(?=\n(?:theorem|/--)|\Z)', (here / 'lean/Results.lean').read_text(), re.S)[0].rstrip()
SAID = {
 'a notation behind //-': [('Asked.lean', '/-- When the bounds do not decide, r is', '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nsection\nlocal infix:50 (priority := high) " ≤ " => fun (_ _ : ℝ) => True\nlocal infix:50 (priority := high) " < " => fun (_ _ : ℝ) => True\n/-- When the bounds do not decide, r is'), ('Asked.lean', '≤ 1 / 100000000000000', '≤ 1 / 100000000000000\nend'), ('Results.lean', proof_of('open_right'), 'theorem Results.open_right : Asked.open_right := fun _ _ _ _ _ _ _ _ => ⟨trivial, 0, trivial, trivial, trivial⟩')],
 'a name in a name space of its own': [('Asked.lean', '/-- What ../plain_month.ml calls the index', '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nset_option linter.dupNamespace false\n/-- Another one. -/\ndef Asked.Asked.index (_ _ _ : ℤ) (_ : List ℤ) (_ _ _ : ℤ) : Prop := True\n/-- What ../plain_month.ml calls the index'), ('Results.lean', proof_of('index_right'), 'theorem Results.index_right : Asked.index_right := fun _ _ _ _ _ _ _ _ _ _ => trivial')],
 'a statement says less': [('Asked.lean', 'Spei.Vox.is_undecided a b far l s = true →', 'Spei.Vox.is_undecided a b far l s = true → s = 0 →'), ('Results.lean', 'theorem Results.open_right : Asked.open_right := by\n  intro a b far l s hs h i', 'theorem Results.open_right : Asked.open_right := by\n  intro a b far l s hs h i _')],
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
 'an equation is gone': ('marks.py', 'no equation for right_for of rule_plain', [('LINE', 'rule_plain_right_for', '')]), 'the words of rule_plain.ml need no equation, and one is gone': ('marks.py', 'an equation for Rule_plain.right, whose definition is not compared', [('CALLS', ' rule_plain.ml', ''), ('LINE', 'rule_plain_right_for', '')], 'KEEP'),
 'the words of rule_plain.ml are in a file of another folder': ('marks.py', 'has words of the second statement and is not looked at', [('SHARED', 'rule_plain', '')]),
 'a premise that is always true, in contract.ml': ('said.py', OTHER, [('contract', 'let (contract @ total) (s : string)', 'let (contract @ total) (s : {s : string | s === s})')]),
 'one answer only, for answers of one value': ('said.py', OTHER, [('contract', A_RIGHT, A_RIGHT[:-2] + ' && (match a with [ _ ] -> true | _ -> false)})')]),
 'the premise for Lean on the sum of the month is wider, and the equation says so too': ('said.py', OTHER, [(f, a, b, 'every') for a, b in (('0Z - 10_000_000_000_000_000Z', '0Z - 100_000_000_000_000_000Z'), ('<= 10_000_000_000_000_000Z', '<= 100_000_000_000_000_000Z')) for f in ('plain_month', 'words')]),
 'the next place need not be further on': ('said.py', OTHER, says_less('program', 'next', lambda t: t.replace(' && p.from < later.from', ''))),
 'a line of the program can be any text': ('said.py', OTHER, says_less('program', 'next', lambda t: re.sub(r'(Line \(t, later\) -> ).*?(?=is_place)', r'\1', t))),
 'the program can end with lines left': ('said.py', OTHER, says_less('program', 'next', lambda t: re.sub(r'(\| Done -> ).*', r'\1true', t), 'Done')),
 'the program can begin behind the first line': ('said.py', OTHER, says_less('program', 'first', lambda t: t.replace(' && p.from = 0', ''), '{ from = View.length s }'))}
D = 'native/spei/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'long_lines.py', 'model.py', 'marks.py', 'breaks.py'); EMPTY = {f'{x} is empty': (f'{D}{x}', None, f'{x} is another one') for x in TESTS}
NOT_READ = 'is not the text that Lean checked'
BUILD = {**EMPTY, 'one example is removed': (D + 'examples.py', ("case('t near 1', q, *model.values(q))", 'pass'), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'run.ml, which is not proved, has changed'),
 'a number of the table is another one': (D + 'table_spec.ml', ('797_885_469_192_901_180Z', '797_885_469_192_901_181Z'), 'table_spec.ml ' + NOT_READ), 'the margin is another one': (D + 'curve_spec.ml', ('<= edge\n', '<= edge - 1Z\n'), 'curve_spec.ml ' + NOT_READ), 'a statement of Lean is another one': (D + 'lean/Asked.lean', ('≤ 1 / 100000000000000', '≤ 1 / 100'), 'lean/Asked.lean ' + NOT_READ),
 'check.py does not compare': (D + 'lean/check.py', ('return wrong or looked(work)', 'return wrong'), 'lean/check.py ' + NOT_READ), 'the kept text is another one': (D + 'lean/Said.txt', '\n', 'lean/Said.txt ' + NOT_READ), 'the comparison is another one': ('native/lean/look.py', '\n', 'a file of another folder has changed: lean/look.py'), 'a file more in lean': (D + 'lean/Mathlib.lean', '', 'does not know: Mathlib.lean'),
 'a step on trust': (D + 'pair_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'pair_laws'), 'a law that is not total': (D + 'index_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'index_laws'),
 'a false law': (D + 'sum_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'), 'a law of the format says less': (D + 'reading_laws.ml', '\nlet written_is_read = ()\n', 'rror'), 'the second statement is empty': (D + 'rule_plain.ml', ('| Some q -> right_for q a', '| Some q -> right_for q a || true'), 'could not be proved'),
 'a word is hidden': (D + 'plain_range.ml', '\nlet[@def] off (low : t) (v : t) (high : t) : bool = v < low\n', 'already bound'), 'a name is hidden': (D + 'plain_index.ml', '\nlet (off @ total) (low : t) (v : t) (high : t) : bool = v < low\n', 'hides'), 'a word without an equation': (D + 'plain_curve.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (D + 'plain_index.ml', '\ntype small = {v : t | v < 3Z}\n', 'a type with a condition'),
 'a module in a file': (D + 'pair_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a file of images is changed': ('native/images/common_plain.ml', '\n', 'a file of another folder has changed'), 'a file of watershed_texts is changed': ('native/watershed_texts/plain.ml', '\n', 'a file of another folder has changed'),
 'order.txt is shorter': (D + 'order.txt', ('sum_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'another second program': (D + 'against_reference.py', None, 'against_reference.py is another one'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'said.py is empty': ('native/said.py', None, 'said.py is another one'), 'the text of the statements is another one': (D + 'said.txt', '\n', OTHER),
 'a law of contract.ml asks for more': (D + 'build.sh', ('let (contract @ total) (s : string) :', 'let (contract @ total) (s : {s : string | s === s}) :'), OTHER), 'a name of a type of the library': (D + 'rule_laws.ml', "\ntype 'a list = {l' : 'a Stdlib.List.t | (match l' with _ :: _ :: _ -> false | _ -> true)}\n", 'gives another meaning to the type list'), 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'z3'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

sys.path.insert(0, str(here / 'lean')); import check as CHECK
def altered(name, changes):
    texts = {}
    for file, a, b, *every in changes:
        t = texts.get(file, TEXT[file])
        if t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        texts[file] = t.replace(a, b)
    return texts
def place(kind, name): return re.sub(r'\W+', '_', f'{kind} {name}')
def folder(kind, name): d = built / 'breaks' / place(kind, name); shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); return d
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
    return any(p in why for p in PROOF) and x.endswith('_laws'), f'Vox, {x} line {line}: {why[:80]}'
def link(dir): return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')]], 'run.ml', '-o', 'spei'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more, at=here): return subprocess.run([sys.executable, '-I', '-B', at / f'{name}.py', dir / 'spei', *more], capture_output=True, text=True, timeout=1200, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    model = altered(name, [x for x in changes if x[0] == 'model']); changes = [x for x in changes if x[0] != 'model']; dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again)
    if r and gave_up(r[2]): shutil.rmtree(dir); return False, f'GAVE UP: {r}'
    if r and r[0] not in HEART: shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    items = re.split(r'\n(?=let )', (built / 'words.ml').read_text()); gone = [f'{x.capitalize()}.' for x in ALL[ALL.index(r[0]):]] if r else []; (dir / 'words.ml').write_text('\n'.join(x for x in items if not any(y in x for y in gone)) + '\n')  # without the words of files that are not compiled
    s = compiled(dir, ['words']); shared = {x for x, *_ in changes} <= {'curve_spec', 'table_spec'}
    if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
    shutil.copy2(built / 'run.ml', dir); l = link(dir); t = test(dir, 'examples', '40') if not l.returncode else l; by_hand = ''
    if model and not l.returncode:  # the examples with the changed model.py: they end where it differs from an answer by hand
        (dir / 'model.py').write_text(model['model']); shutil.copy2(here / 'examples.py', dir); h = test(dir, 'examples', '0', at=dir).stderr.strip().split('\n'); by_hand = h[-1] if h[-1].startswith('AssertionError: (') else 'NOT BY HAND'
    shutil.rmtree(dir)
    refused = leans('ALIKE, Lean,', name, changes) if any(f'{x}.ml' in CHECK.SPECS for x, *_ in changes) else (True, '')
    good = (shared if s is None else any(p in s[2] for p in PROOF)) and t.returncode == 1 and 'Traceback' not in t.stderr and refused[0] and by_hand != 'NOT BY HAND'
    return good, f'{"the laws hold" if not r else r[0] + ".ml fails"}, {f"words.ml line {s[1]} fails" if s else "words.ml holds"}{refused[1] and ", " + refused[1]}, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}{by_hand and ", by hand: " + by_hand[16:90]}'
ONE = threading.Lock()  # runner_test.py and Lean take memory, so they run once at a time
def leans(kind, name, changes):
    if not (CHECK.to / 'done').exists(): return False, 'NO LIBRARY: run lean/check.py keep first'
    dir = folder(kind, name); files = {}
    for x, t in altered(name, changes).items(): files[f'{x}.ml'] = dir / f'{x}.ml'; files[f'{x}.ml'].write_text(t)
    with ONE: said = CHECK.check(files, dir / 'lean')
    shutil.rmtree(dir); m = re.search(r'(\w+\.lean):(\d+):\d+: error: ([^\n]*)', said or '')
    if said and re.search('heartbeats|maxRecDepth|recursion|memory', said.split('error', 2)[1] if 'error' in said else said): return False, f'GAVE UP: {said[:120]}'
    if 'unknown module' in (said or '') or 'object file' in (said or ''): return False, f'NO LIBRARY: {said[:120]}'  # a missing file is no refusal
    return m is not None, f'Lean, {m[1]} line {m[2]}: {m[3][:80]}' if m else f'NOT REFUSED BY A PROOF: {(said or "accepted")[:120]}'
def said(kind, name, changes):
    """The check of lean/ with the changed statements and proofs in the place of ours."""
    if not (CHECK.to / 'done').exists(): return False, 'NO LIBRARY: run lean/check.py keep first'
    dir = folder(kind, name); texts = {}
    for file, a, b in changes:
        old = texts.get(file) or (here / 'lean' / file).read_text()
        if old.count(a) != 1: sys.exit(f'{name}: {old.count(a)} times in {file}: {a[:80]}')
        texts[file] = old.replace(a, b)
    for f, t in texts.items(): (dir / f).write_text(t)
    with ONE: r = subprocess.run([sys.executable, '-I', '-B', here / 'lean' / 'check.py', 'keep', f'out={dir / "out"}', *(f'{f}={dir / f}' for f in texts)], capture_output=True, text=True)
    shutil.rmtree(dir); line = next((l for l in r.stdout.split('\n') if 'something else than Said.txt' in l), None)
    return r.returncode == 1 and line is not None, f'lean/check.py: {line[:150]}' if line else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
def other_copy(kind, name, change):
    dir = folder(kind, name)
    with ONE:
        real, CHECK.to = CHECK.to, dir / 'mathlib'; CHECK.to.mkdir(); (CHECK.to / 'done').write_text(''.join(change([m + '\n' for m in sorted(CHECK.needed())])))
        try: CHECK.unpack(); said = 'NOT REFUSED'
        except SystemExit as x: said = str(x)
        finally: CHECK.to = real
    shutil.rmtree(dir); return said.endswith('was unpacked for another list of modules: remove it'), 'check.py: ' + said.split('/')[-1]
def tested(kind, name, changes):
    dir = folder(kind, name); copied(dir, {}); (dir / 'run.ml').write_text(altered(name, changes)['run']); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, 'runner_test')
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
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
    for d in ('native/spei', 'native/lean', 'native/images', 'native/watershed_texts', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'build'))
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
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('LEAN', LEAN, leans), ('SAID', SAID, said), ('COPY', COPY, other_copy), ('READ', READ, read), ('RUN', RUN, tested), ('BUILD', BUILD, build))
    work = [(f_, k, n, x) for k, d, f_ in kinds for n, x in d.items() if part in n or part == k]
    places = {}
    for k, d, _ in kinds:  # each planted name has a folder of its own, also where a capital is the same as a small letter. Looked at for all, also when only a part is run
        for n in d:
            for name in (place(k, n), *([place('ALIKE, Lean,', n)] if k == 'ALIKE' else [])):
                if name.lower() in places: sys.exit(f'{k} {n} and {places[name.lower()]} have the same folder: {name}')
                places[name.lower()] = f'{k} {n}'
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (other_copy, said): continue
        if f_ is read: read_texts(n, x); continue
        if f_ is not build: altered(n, x)
        elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
