"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code but for scan.ml, program.ml and mosaic.ml, and there too where these say it again. The definition and the
code have to pass, and one of the files of laws has to fail in a proof, not in a type.
CODE: in scan.ml, program.ml or mosaic.ml alone, or in the definition of what these two do. A proof has to fail there.
ALIKE: in the definition, the code and the second statement alike, so that every proof holds. examples.py has to find it.
SAME: another way to write the same. Everything has to pass.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
TESTS: in the definition, and the program is built without the laws. The test that is named has to find it.
LOOSE: in the second statement, plain.ml, mosaic_plain.ml or [line_right], which then says less. A proof in the laws has to fail, mostly that only one answer is right.
BUILD: a step on trust, a law that is not total or says less, a file that is left out, another compiler or solver, or a failing trusted.py, in a
copy of the folders. build.sh has to end with an error that names it. For some, trusted.py is switched off, as it may refuse the same.
SETTINGS: a setting or an old file that could change the answer does not when build.sh is as it is, and does without its line for it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. That a proof fails does not show that the
law is false."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/farm_water'; voxc = native / 'areas/voxc'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CODE_FILES = ['scan', 'program', 'mosaic']; LAWS = [m for m in OWN if m.endswith(('_laws', '_unique'))]
def part_of(file): return lambda a, b, *each: [(file, a, b, *each)]
r, q, t, s, p, l, w, x, m, c, n = map(part_of, ('rule_spec', 'question_spec', 'text_spec', 'scan', 'program', 'plain', 'whole_laws', 'text_laws', 'mosaic_spec', 'mosaic', 'mosaic_plain'))
BOTH = {
 # section 1 and 3
 'a half goes down': r('(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)'), 'no rounding': r('(2Z * a + b) / (2Z * b)', 'a / b'), 'every fourth year from 1901': r('year mod 4Z = 0Z', 'year mod 4Z = 1Z'), 'no leap year in 2000': r(' || year mod 400Z = 0Z', ''), 'the February of the first year': r('if place <= 6Z then y else y + 1Z', 'y'), 'the year has 365 days': r('then 366Z else 365Z', 'then 365Z else 365Z'), 'the leap day of the first year': r('is_leap (y + 1Z) then', 'is_leap y then'), 'June has 31 days': r('month = 4Z || month = 6Z', 'month = 4Z'), 'January first': r('if place <= 6Z then place + 6Z else place - 6Z', 'place'),
 'a rate more by one': r('2_019_969_684Z', '2_019_969_685Z'), 'the rates of May and June exchanged': r('10_160_608_479Z', '0Z') + r('11_200_000_000Z', '10_160_608_479Z') + r('then 0Z else if month = 6Z', 'then 11_200_000_000Z else if month = 6Z'), 'skip is empty': r('| Skip -> { over = water_sum y 1Z l; under = 1Z }', '| Skip -> nothing'), 'eleven months are a year': r('months_there l = 12Z then', '11Z <= months_there l then'), 'scale by the known days alone': r('* year_days y; under', '* days_sum y 1Z l; under'), 'scale without the days': r('under = days_sum y 1Z l }', 'under = 1Z }'), 'no month is a year of 0': r('if months_there l = 0Z then nothing\n  else match', 'match'), 'the number of months is one more': r(':: months_there l :: put', ':: (months_there l + 1Z) :: put'), 'the fraction upside down': r('[ year.over; year.under ]', '[ year.under; year.over ]'),
 # section 4
 'corrected water is not used': r('| Only -> w |', '| Only -> raw |'), 'mixed takes AET first': r('if is_missing w then raw else w', 'if is_missing raw then w else raw'), 'a missing PET is 0': r('not (is_missing demand) && demand', 'demand'), 'a PET of 0 has an index': r(' && demand <> 0Z', ''), 'the index is not cut': r('if demand <= water then 10_000Z else nearest', 'nearest'), 'cut at 1 is counted': r('&& demand < water', '&& demand <= water'), 'a quarter is moderate': r('4Z * water <= demand', '4Z * water < demand'), 'a half is normal': r('2Z * water <= demand', '2Z * water < demand'), 'rounded, a quarter is moderate': r('<= 2_500Z', '< 2_500Z'), 'rounded, a half is normal': r('<= 5_000Z', '< 5_000Z'), 'exact and rounded exchanged': r('| Exact -> if 4Z', '| Rounded -> if 4Z') + r('| Rounded -> if index', '| Exact -> if index'),
 'the season has five months': r('index_sum water 4Z l', 'index_sum water 5Z l') + r('index_count water 4Z l', 'index_count water 5Z l', 'each'), 'the season is over four months': r('(index_count water 4Z l)\n', '4Z\n'), 'the season takes a missing index': r('(if is_missing m then 0Z else m) + index_sum', 'm + index_sum'), 'the year without the factor': r('(w.under * pet_year * fine ())', '(w.under * pet_year)'), 'the year without its denominator': r('(w.under * pet_year * fine ())', '(pet_year * fine ())'), 'band and corrected exchanged': r('| Band -> index', '| Corrected -> index') + r('| Corrected -> if is', '| Band -> if is'), 'a missing corrected year is a number': r('is_missing pet_year || is_missing_fraction w', 'is_missing pet_year'), 'a missing year is -10^18 over anything': r('w.over = missing () * w.under', 'w.over = missing ()'),
 # sections 5 and 6
 'need is above': r('if y.there < need then s', 'if y.there <= need then s'), 'dry is above': r('dry <= y.moderate + y.severe', 'dry < y.moderate + y.severe'), 'moderate alone is dry': r('dry <= y.moderate + y.severe', 'dry <= y.moderate'), 'the mildest of equals': r('if y.good <= y.severe && y.moderate <= y.severe then', 'if y.good < y.severe && y.moderate < y.severe then'), 'normal before moderate': r('if y.good <= y.moderate then', 'if y.good < y.moderate then'), 'worst is moderate first': r('| Worst -> if 1Z <= y.severe then 2Z else if 1Z <= y.moderate then 1Z', '| Worst -> if 1Z <= y.moderate then 1Z else if 1Z <= y.severe then 2Z'), 'mode and worst exchanged': r('| Mode -> if', '| Worst -> if') + r('| Worst -> if 1Z', '| Mode -> if 1Z'), 'the mean over four months': r('if y.there = 1Z then 12Z * y.sum else', 'if y.there = 1Z then 3Z * y.sum else'), 'the mean of three months': r('then 4Z * y.sum', 'then 3Z * y.sum'), 'the intensity over all years': r('(12Z * s.droughts)', '(12Z * s.years)'), 'the return period upside down': r('nearest (100Z * s.years) s.droughts', 'nearest (100Z * s.droughts) s.years'), 'no data is none': r('if s.years = 0Z then 0Z :: 0Z', 'if s.years = 0Z then 1Z :: 0Z'), 'none is drought': r('then 1Z :: s.years', 'then 2Z :: s.years'), 'a year without drought has an index': r('droughts = s.droughts; twelfths = s.twelfths }', 'droughts = s.droughts; twelfths = s.twelfths + twelfths_of y }'),
 # reading and refusing
 'empty and scale exchanged': q('v = 1Z then Empty else Scale', 'v = 1Z then Scale else Empty'), 'raw and only exchanged': q('v = 0Z then Raw else if v = 1Z then Only', 'v = 0Z then Only else if v = 1Z then Raw'), 'the years exchanged in reading': q('annual_of annual, aet_year, pet_year', 'annual_of annual, pet_year, aet_year'), 'a denominator of 0': q('1Z <= under then', '0Z <= under then'), 'gaps 3 is a choice': q('if three gaps then Some', 'if three gaps || gaps = 3Z then Some'), 'severe before moderate': q('(Typed (kind, 1Z)) years (drought_figures need (Typed (kind, 2Z))', '(Typed (kind, 2Z)) years (drought_figures need (Typed (kind, 1Z))'),
 **{f'the limit {a}': q(a, b) for a, b in (('1_900Z', '1_899Z'), ('2_098Z', '2_099Z'), ('0Z 1_000_000Z aets', '0Z 1_000_001Z aets'), ('0Z 30_000Z', '0Z 30_001Z'), ('0Z 1_000_000Z aet &&', '0Z 1_000_001Z aet &&'), ('0Z 1_000_000Z pet', '1Z 1_000_000Z pet'), ('50_000_000_000_000_000Z', '50_000_000_000_000_001Z'), ('1_000_000_000Z aet_year', '1_000_000_001Z aet_year'), ('0Z 1_000_000_000Z pet_year', '1Z 1_000_000_000Z pet_year'), ('w.over <= 20_', 'w.over < 20_'), ('0Z <= w.over', '0Z < w.over'), ('0Z 10_000Z mai', '0Z 9_999Z mai'), ('0Z 2Z cls', '0Z 3Z cls'))},
 '1,001 years': q('1_000Z < n then 53Z', '1_001Z < n then 53Z'), 'need 5': q('(in_range 1Z 4Z need) then 51Z', '(in_range 1Z 5Z need) then 51Z'), 'dry 0': q('(in_range 1Z 4Z dry)', '(in_range 0Z 4Z dry)'), 'the numerator alone has the limit': q('20_000_000_000_000_000_000Z * w.under', '20_000_000_000_000_000_000Z'), 'one of a pair': q('(if is_missing mai then is_missing cls else not (is_missing cls))', 'true'), 'intensity before AET': q('else if not (all_in_range 0Z 1_000_000Z aets) then 33Z\n    else if not (there_in_range 0Z 30_000Z x) then 34Z', 'else if not (there_in_range 0Z 30_000Z x) then 34Z\n    else if not (all_in_range 0Z 1_000_000Z aets) then 33Z'), 'W before AET and PET': q('else if not (rates_right months) then 42Z\n    else if not (corrected_right months) then 43Z', 'else if not (corrected_right months) then 43Z\n    else if not (rates_right months) then 42Z'), 'dry before need': q('if not (in_range 1Z 4Z need) then 51Z\n    else if not (in_range 1Z 4Z dry) then 52Z', 'if not (in_range 1Z 4Z dry) then 52Z\n    else if not (in_range 1Z 4Z need) then 51Z'), 'a refused question is answered': q('if why <> 0Z then [ why ] else', ''),
 # characters
 'a form feed is a blank': t('c = 32 || c = 9 || c = 13', 'c = 32 || c = 9 || c = 13 || c = 12') + s('if c = 32 || c = 9 || c = 13 then', 'if c = 32 || c = 9 || c = 13 || c = 12 then'), 'a minus is lost': t('45 :: digits (Bigint.neg v) rest', 'digits (Bigint.neg v) rest') + p('45 :: few_digits (-n) rest', 'few_digits (-n) rest'), 'a tab between numbers': t('written v (32 :: line_of later)', 'written v (9 :: line_of later)') + p('write v (32 :: more)', 'write v (9 :: more)'), 'no line feed': t('[] -> [ 10 ] | v :: later -> (match later with [] -> written v [ 10 ]', '[] -> [] | v :: later -> (match later with [] -> written v []') + p('[] -> [ 10 ] | v :: later -> (match later with [] -> write v [ 10 ]', '[] -> [] | v :: later -> (match later with [] -> write v []'),
 # section 2
 'good from -9999 on': m('Bigint.( < ) (-9_999_000_000Z) v', 'Bigint.( <= ) (-9_999_000_000Z) v') + c('-9_999_000_000 < v', '-9_999_000_000 <= v'), '0 is not there': m('Bigint.( <= ) 0Z v', 'Bigint.( < ) 0Z v') + c('then 0 <= v', 'then 0 < v'), 'mark and zero exchanged': m('Bigint.equal (word b 0) 0Z then', 'not (Bigint.equal (word b 0) 0Z) then') + c('if j.zero then', 'if not j.zero then'), 'band and pixel exchanged': m('Bigint.equal (word b 1) 0Z then first', 'not (Bigint.equal (word b 1) 0Z) then first') + c('if not j.by_pixel then', 'if j.by_pixel then'),
 'the place from 0': m('0Z) k\n', '0Z) (k - 1)\n') + c('lowest_of 8 r.v r.place', 'lowest_of 8 r.v (r.place - 1)'), 'a missing value is 0': m('else -1_000_000_000_000_000_000Z) k', 'else 0Z) k') + c('else -1_000_000_000_000_000_000Z)', 'else 0Z)') + c('v = -1_000_000_000_000_000_000; place', 'v = 0; place', 'each'), 'a wrong length has the reason 21': m('then 22\n', 'then 21\n') + c('then Bad 22', 'then Bad 21'),
}
CODE = {
 'digits with a wrong scale': s('Bigint.mul 10Z n) in', 'n) in'), 'a small digit count one more': s('Few (c - 48, 10)', 'Few (c - 47, 10)'), 'one digit too many in machine numbers': s('when n <= 100_000_000_000_000_000 ->', 'when n <= 1_000_000_000_000_000_000 ->'), 'a tab is no blank': s('if c = 32 || c = 9 || c = 13 then', 'if c = 32 || c = 13 then'), 'the lowest number of the machine': p('-4_611_686_018_427_387_904 < n', '-4_611_686_018_427_387_904 <= n'), 'the last line is lost': p('else Line (t, { from = e })', 'else Done'), 'a line is given twice': p('Line (t, { from = e + 1 })', 'Line (t, { from = i })'), 'a minus is not written': p('45 :: few_digits (-n) rest', 'few_digits (-n) rest'),
 'the sign of a value is lost': c('let high = if high < 2_147_483_648 then high else high - 4_294_967_296 in\n  ghost_ (word_def b n', 'ghost_ (word_def b n'), 'a value above 10^12 is taken': c('v <= 1_000_000_000_000) || v =', 'v <= 1_000_000_000_001) || v ='), 'the bytes in another order': c('byte s i + 256 * byte s (i + 1)', 'byte s (i + 1) + 256 * byte s i'), 'the next band is looked for beside it': c('some_of s j k from (i + j.z.pixels_)', 'some_of s j k from (i + 1)'), 'the next map starts one early': c('first_of s j i (k + 1) (from + j.z.size_)', 'first_of s j i (k + 1) (from + j.z.size_ - 1)'), 'pixels and bands exchanged': c('p + 1 < j.z.pixels_', 'p + 1 < j.z.bands_'), 'the last value is lost': c('if i < j.z.size_ then begin\n    let r = take', 'if i < j.z.size_ - 1 then begin\n    let r = take'), 'the last value is not checked': c('if n < stop then begin\n    let v = value_at', 'if n < stop - 1 then begin\n    let v = value_at'), 'a byte of a negative value': c('(r + 256) :: more', '(r + 255) :: more'), 'the length is not checked': c('View.length s <> 8 * stop || not', 'not'), 'the first map starts at 5': c('first = 5 + 2 * z.maps_; zero', 'first = 5; zero'),
}
SAME = {'a blank in another order': t('c = 32 || c = 9 || c = 13', 'c = 13 || c = 32 || c = 9'), 'at most a half in another way': r('2Z * water <= demand', '4Z * water <= 2Z * demand'), 'above 0 is at least 1': r('if 1Z <= y.severe then', 'if 0Z < y.severe then'), 'a hundred behind the years': r('nearest (100Z * s.years)', 'nearest (s.years * 100Z)'), 'the shapes exchanged in order': m('Bigint.equal (word b (5 + 2 * k)) (word b 3) && Bigint.equal (word b (6 + 2 * k)) (word b 4)', 'Bigint.equal (word b (6 + 2 * k)) (word b 4) && Bigint.equal (word b (5 + 2 * k)) (word b 3)')}
LOOSE = {
 'a half goes up or down': l('2Z * a - b < 2Z', '2Z * a - b <= 2Z'), 'rounding has no upper limit': l(' && 2Z * (m * b) <= 2Z * a + b', ''), 'a rounded month may be any': l(' && rounds (exact_at a i) 10_000_000_000Z (number_at a i)', ''), 'an exact month may be any': l('exact_at a i = 10_000_000_000Z * aet + factor i * x && ', ''), 'a missing month may be shown as another': l('then gone (exact_at a i) && gone (number_at a i)', 'then gone (exact_at a i)'), 'the denominator of a missing year': l('gone year && gone over && under = 1Z', 'gone year && gone over'), 'the denominator of scale': l(' && under = known_days y a 1Z', ''), 'the rounded year may be any': l('\n        && rounds over (under * 10_000_000_000Z) year', ''), 'the number of months may be any': l(' && number_at a 14Z = n', ''), 'more numbers behind section 3': l('amount a = 29Z', '29Z <= amount a'),
 'an index at 1 may be more': l('else m = 10_000Z', 'else 10_000Z <= m'), 'a class of 3': l('within 0Z c 2Z\n', '0Z <= c\n'), 'the class with rounding may be any': l('else agree (2Z <= c) (m < 2_501Z) && agree (1Z <= c) (m < 5_001Z)', 'else true'), 'severe may be moderate': l('agree (2Z <= c) (4Z * water <= demand) && ', ''), 'the season may be any': l(' && season_says a (number_at a 25Z)', ''), 'the year may be any': l(' && year_says l (number_at a 26Z)', ''), 'the number above 1 may be any': l(' && number_at a 27Z = above_one l 1Z', ''), 'more numbers behind section 4': l('amount a = 28Z', '28Z <= amount a'),
 'the word may be any': l('word = 2Z && rounds', 'rounds'), 'the return period may be any': l('rounds (100Z * n) d period && ', ''), 'the drought years may be any': l(' && number_at a (p + 2Z) = d', ''), 'a period without drought': l('&& gone period && gone', '&& gone'), 'the severe type may be any': l(' && drought_says l a 2Z 6Z', ''), 'no 0 in front': l('number_at a 0Z = 0Z\n  && ', ''),
 'any reason that holds': l('wrong l why && none_holds l (10Z * s + 1Z) (why - 1Z)', 'wrong l why'), 'a list of lines may be any': x('ghost_ (no_feeds l && glued l === bytes b 0 (stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b))', 'ghost_ true'), 'a line may have a line feed in it': x('ghost_ (no_feeds l && glued', 'ghost_ (glued'), 'zeros in front of a number': x('48 :: rest -> place <> 1 && place <> 3 &&', '48 :: rest -> place <> 1 &&'),
 'a value of a map may be any': n('v = value b k band p && is_good b v', 'is_good b (value b k band p)'), 'any map with a good value': n('is_good b v && none_settles b (k - 1Z) band p)', 'is_good b v)'), 'nothing though a map is there': n('gone v && all_hidden b (maps b) band p', 'gone v'), 'any value where nothing is': n('gone v && all_hidden', 'all_hidden'), 'a byte may be any number': n('is_byte b0 && ', ''), 'fewer records': n('[] -> band = bands b && p = 0Z', '[] -> true'), 'a refusal of maps out of order': n('wrong b why && (why = 1Z || (not (wrong b 1Z) && (why = 21Z || (not (wrong b 21Z) && (why = 22Z || not (wrong b 22Z))))))', 'wrong b why'), 'refused maps may be given': n('is_accepted b && all_right', 'all_right'),
}
ALIKE = {
 'a quarter is moderate': r('4Z * water <= demand', '4Z * water < demand') + l('(4Z * water <= demand)', '(4Z * water < demand)'), 'a half is normal, rounded': r('<= 5_000Z', '< 5_000Z') + l('(m < 5_001Z)', '(m < 5_000Z)'), 'cut at 1 is counted': r('&& demand < water', '&& demand <= water') + l('need_of l i < supply l i then', 'need_of l i <= supply l i then'), 'need is above': r('if y.there < need then s', 'if y.there <= need then s') + l('not (here l j < number_at l 1Z)', 'not (here l j <= number_at l 1Z)'),
 'the year without the factor': r('(w.under * pet_year * fine ())', '(w.under * pet_year)') + l('(v 7Z * v 5Z * 10_000_000_000Z)', '(v 7Z * v 5Z)'), 'the year without its denominator': r('(w.under * pet_year * fine ())', '(pet_year * fine ())') + l('(v 7Z * v 5Z * 10_000_000_000Z)', '(v 5Z * 10_000_000_000Z)'), 'an intensity of 30,001': q('0Z 30_000Z', '0Z 30_001Z') + l('odd 0Z 30_000Z', 'odd 0Z 30_001Z'), 'a corrected year at its limit': q('w.over <= 20_', 'w.over < 20_') + l('20_000_000_000_000_000_000Z * v 7Z < v 6Z', '20_000_000_000_000_000_000Z * v 7Z <= v 6Z'), '1,001 years': q('1_000Z < n then 53Z', '1_001Z < n then 53Z') + q('1_000Z < n then 62Z', '1_001Z < n then 62Z') + l('1_001Z <= v 3Z', '1_002Z <= v 3Z'),
 'an index of 10,001': q('0Z 10_000Z mai', '0Z 10_001Z mai') + l('0Z 10_000Z ||', '0Z 10_001Z ||'), 'good from -9999 on': m('Bigint.( < ) (-9_999_000_000Z) v', 'Bigint.( <= ) (-9_999_000_000Z) v') + c('-9_999_000_000 < v', '-9_999_000_000 <= v') + n('-9_998_999_999Z <= v', '-9_999_000_000Z <= v'), '0 is not there': m('Bigint.( <= ) 0Z v', 'Bigint.( < ) 0Z v') + c('then 0 <= v', 'then 0 < v') + n('else -1Z < v', 'else 0Z < v'),
}
# What the laws themselves say of these limits, changed alike.
of_laws = {'cut at 1 is counted': part_of('index_laws')('&& d < v)', '&& d <= v)'), 'need is above': part_of('drought_laws')('not (here l j < number_at l 1Z)', 'not (here l j <= number_at l 1Z)') + part_of('drought_laws')('=== (if y.there < need then', '=== (if y.there <= need then'), 'the year without the factor': part_of('index_laws')('index_is w.over (w.under * pet * 10_000_000_000Z)', 'index_is w.over (w.under * pet)') + part_of('unique_laws')('(number_at l 7Z * number_at l 5Z * 10_000_000_000Z)', '(number_at l 7Z * number_at l 5Z)'),
 'the year without its denominator': part_of('index_laws')('let _ : {u : unit | 0Z <= w.under * pet} = () in index_is w.over (w.under * pet * 10_000_000_000Z)', 'index_is w.over (pet * 10_000_000_000Z)') + part_of('unique_laws')('(number_at l 7Z * number_at l 5Z * 10_000_000_000Z)', '(number_at l 5Z * 10_000_000_000Z)'), 'an intensity of 30,001': part_of('refusal_laws')('odd_is 0Z 30_000Z x', 'odd_is 0Z 30_001Z x') + part_of('month_laws')('30_000Z', '30_001Z', 'each'), '1,001 years': part_of('drought_laws')('n <= 1_000Z', 'n <= 1_001Z'),
 'an index of 10,001': part_of('refusal_laws')('10_000Z', '10_001Z', 'each') + part_of('drought_laws')('10_000Z', '10_001Z', 'each') + part_of('order_laws')('10_000Z', '10_001Z')}
for name in of_laws: ALIKE[name] = ALIKE[name] + of_laws[name]
# Limits, ties and loops that a test with one side, or with short lists, does not see. The first five are from the first review. (file, text, what stands for it, 'each' when it is there more than once)
LIKE = {
 'P below 10^8': [('mosaic_spec', '1 (word b 4) 100_000_000', '1 (word b 4) 99_999_999'),
  ('mosaic', '1 v 100_000_000', '1 v 99_999_999'),
  ('mosaic', '1 p 100_000_000', '1 p 99_999_999', 'each'),
  ('mosaic_plain', '(pixels b) 100_000_000Z', '(pixels b) 99_999_999Z'),
  ('mosaic_laws', '1 (word b 4) 100_000_000', '1 (word b 4) 99_999_999', 'each'),
  ('mosaic_laws', '1 p 100_000_000', '1 p 99_999_999', 'each')],
 'a half of the year of section 3 goes down': [('rule_spec', '(* The months and the year in units,', 'let[@def] nearest_down (a : t) (b : t) : t = (2Z * a + b - 1Z) / (2Z * b)\nlet[@def] year_in_units (w : fraction) : t = if is_missing w.over then missing () else nearest_down w.over (w.under * fine ())\n(* The months and the year in units,'),
  ('rule_spec', 'in_units year :: months_there', 'year_in_units year :: months_there'),
  ('plain', '(* {1 Section 3}', 'let[@def] rounds_down (a : t) (b : t) (m : t) : bool = 2Z * a - b <= 2Z * (m * b) && 2Z * (m * b) < 2Z * a + b\n\n(* {1 Section 3}'),
  ('plain', '&& rounds over (under * 10_000_000_000Z) year', '&& rounds_down over (under * 10_000_000_000Z) year'),
  ('month_laws', '(* The table of the rule is the formula.', 'let (rounds_down_is @ total) (a : t) (b : {b : t | 0Z < b}) : {u : unit | rounds_down a b (nearest_down a b)} =\n  nearest_down_def a b; rounds_down_def a b (nearest_down a b);\n  let _ : {u : unit | let m = nearest_down a b in m * (2Z * b) <= 2Z * a + b - 1Z && 2Z * a + b - 1Z < m * (2Z * b) + 2Z * b && m * (2Z * b) = 2Z * (m * b)} = () in ()\n\n(* The table of the rule is the formula.'),
  ('month_laws', 'let tail = in_units year ::', 'let tail = year_in_units year ::'),
  ('month_laws', '  in_units_def year;', '  year_in_units_def year;'),
  ('month_laws', 'else rounds_is year.over', 'else rounds_down_is year.over'),
  ('unique_laws', '(* {1 Section 3} *)', 'let (one_round_down @ total) (a : t) (b : {b : t | 0Z < b}) (m : {m : t | rounds_down a b m}) (k : {k : t | rounds_down a b k}) : {u : unit | m = k} =\n  rounds_down_def a b m; rounds_down_def a b k;\n  let apart (m : t) (k : {k : t | m < k}) : {u : unit | m * b + b <= k * b} = let _ : {u : unit | k * b = m * b + (k - m) * b && b <= (k - m) * b} = () in () in\n  if m < k then apart m k else if k < m then apart k m else ()\n\n(* {1 Section 3} *)'),
  ('unique_laws', 'begin one_round (number_at a 27Z)', 'begin one_round_down (number_at a 27Z)')],
 'the shape of map 5 and later is not looked at': [('mosaic_spec', 'maps b <= k || (Bigint.equal (word b (5 + 2 * k)) (word b 3) && Bigint.equal (word b (6 + 2 * k)) (word b 4) && maps_fit', 'maps b <= k || ((4 <= k || (Bigint.equal (word b (5 + 2 * k)) (word b 3) && Bigint.equal (word b (6 + 2 * k)) (word b 4))) && maps_fit'),
  ('mosaic', 'else Bigint.equal (word_of s (5 + 2 * k)) (word_of s 3) && Bigint.equal (word_of s (6 + 2 * k)) (word_of s 4) && fit_of', 'else (4 <= k || (Bigint.equal (word_of s (5 + 2 * k)) (word_of s 3) && Bigint.equal (word_of s (6 + 2 * k)) (word_of s 4))) && fit_of'),
  ('mosaic_plain', '(number b (3Z + 2Z * k) <> bands b || number b (4Z + 2Z * k) <> pixels b || some_unlike b (k - 1Z))', '((k <= 4Z && (number b (3Z + 2Z * k) <> bands b || number b (4Z + 2Z * k) <> pixels b)) || some_unlike b (k - 1Z))')],
 'a corrected year of 0 is missing': [('rule_spec', 'if months_there l = 0Z then nothing', 'if months_there l = 0Z || water_sum y 1Z l = 0Z then nothing'),
  ('plain', '(if n = 0Z || (gaps', '(if n = 0Z || known_water y a 1Z = 0Z || (gaps'),
  ('unique_laws', '(if known a 1Z = 0Z ||', '(if known a 1Z = 0Z || known_water y a 1Z = 0Z ||')],
 '999 years in section 6': [('question_spec', '| Types (need, _, n, years) ->\n    if not (in_range 1Z 4Z need) then 61Z\n    else if 1_000Z < n', '| Types (need, _, n, years) ->\n    if not (in_range 1Z 4Z need) then 61Z\n    else if 999Z < n'),
  ('plain', 'why = 53Z || why = 62Z then 1_001Z <= v 3Z', 'why = 53Z then 1_001Z <= v 3Z else if why = 62Z then 1_000Z <= v 3Z')],
 'a season with one month is missing': r('if index_count water 4Z l = 0Z then missing', 'if index_count water 4Z l <= 1Z then missing') + l('if season_known a 1Z = 0Z then gone m', 'if season_known a 1Z <= 1Z then gone m') + part_of('unique_laws')('if season_known a 1Z = 0Z then ()', 'if season_known a 1Z <= 1Z then ()'),
 '2096 has no 29 February': r('year mod 4Z = 0Z && year', 'year mod 4Z = 0Z && year <> 2_096Z && year') + l('if (y + 1Z) mod 4Z = 0Z then 1Z', 'if (y + 1Z) mod 4Z = 0Z && y <> 2_095Z then 1Z'),
 # From the second review, and one like them.
 'corrected year missing: the one without correction is taken': [('rule_spec', 'if is_missing pet_year || is_missing_fraction w then missing () else', 'if is_missing pet_year then missing () else if is_missing_fraction w then index aet_year pet_year else'),
  ('plain', 'else if gone (v 5Z) || v 6Z + 1_000_000_000_000_000_000Z * v 7Z = 0Z then gone m', 'else if gone (v 5Z) then gone m else if v 6Z + 1_000_000_000_000_000_000Z * v 7Z = 0Z then index_says (v 4Z) (v 5Z) m'),
  ('index_laws', 'else if gone pet || w.over = missing () * w.under then ()', 'else if gone pet then () else if w.over = missing () * w.under then index_is aet pet'),
  ('unique_laws', 'else if gone (number_at l 5Z) || number_at l 6Z + 1_000_000_000_000_000_000Z * number_at l 7Z = 0Z then ()', 'else if gone (number_at l 5Z) then () else if number_at l 6Z + 1_000_000_000_000_000_000Z * number_at l 7Z = 0Z then one_index (number_at l 4Z) (number_at l 5Z) (number_at a 26Z) (number_at b 26Z)')],
 'uncorrected year missing: the corrected one is taken': [('rule_spec', '| Band -> index aet_year pet_year\n', '| Band -> if is_missing aet_year && not (is_missing pet_year) && not (is_missing_fraction w) then index w.over (w.under * pet_year * fine ()) else index aet_year pet_year\n'),
  ('plain', 'if number_at l 3Z = 0Z then index_says (v 4Z) (v 5Z) m', 'if number_at l 3Z = 0Z && not (gone (v 4Z) && not (gone (v 5Z)) && v 6Z + 1_000_000_000_000_000_000Z * v 7Z <> 0Z) then index_says (v 4Z) (v 5Z) m'),
  ('index_laws', 'if number_at l 3Z = 0Z then index_is aet pet', 'is_missing_def aet; if number_at l 3Z = 0Z && not (gone aet && not (gone pet) && w.over <> missing () * w.under) then index_is aet pet'),
  ('unique_laws', '(if number_at l 3Z = 0Z then one_index', '(if number_at l 3Z = 0Z && not (gone (number_at l 4Z) && not (gone (number_at l 5Z)) && number_at l 6Z + 1_000_000_000_000_000_000Z * number_at l 7Z <> 0Z) then one_index')],
 'a W of 0 is missing for mixed': r('Mixed -> if is_missing w then raw', 'Mixed -> if is_missing w || w = 0Z then raw') + l('(choice = 2Z && not (gone w))', '(choice = 2Z && not (gone w) && w <> 0Z)'),
}
ALIKE |= LIKE
# The two sections have to agree, so this one is found by a proof though the second statement has it too. With both sections changed it is not.
BOTH['999 years in section 6, also in the second statement'] = ALIKE.pop('999 years in section 6')
ALIKE['999 years in sections 5 and 6'] = q('1_000Z < n then 53Z', '999Z < n then 53Z') + q('1_000Z < n then 62Z', '999Z < n then 62Z') + l('1_001Z <= v 3Z', '1_000Z <= v 3Z')
def u(*changes): return [('run', *change) for change in changes]
EACH = 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t'; READ = 'In_channel.with_open_bin file In_channel.input_all'
RUN = {
 'only the first line': u((EACH + '; go later', EACH + '; ignore (later : Program.place)')), 'each line twice': u((EACH, EACH + '; ' + EACH)), 'a long line is cut': u((EACH, 'List.iteri (fun i v -> if i < 400 then Buffer.add_char b (Char.chr v)) t')), 'the old output is not cut': u(('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_binary ] 0o666 out')), 'the output is not closed': u(('how ch b; close_out ch;', 'how ch b; (try close_out ch with _ -> ());')), 'OUT is opened first':  u(('let s = read file in write out Buffer.output_buffer (lines s)', 'let s = read file in close_out (open_out_bin out); write out Buffer.output_buffer (lines s)')), 'OUT of maps is opened first': u(('      (match Mosaic.judge s with', '      close_out (open_out_bin out); (match Mosaic.judge s with')),
 'refused maps end with 0': u(('close_out stdout; exit 2', 'close_out stdout; exit 0')), 'the reason is not printed': u(('print_endline (string_of_int why); ', '')), 'files that fail end with 0': u(('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0')), 'other words end with 0': u(('exit 1', 'exit 0')), 'nothing is printed': u(('print_endline "done"; ', '')), 'the standard output is not closed': u(('print_endline "done"; close_out stdout', 'print_string "done\\n"')), 'a message that fails changes the code': u(('try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')), 'a full stack ends with 2': u(('Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match')),
 'large files are cut': u((READ, '(let s = ' + READ + ' in if String.length s > 50_000_000 then String.sub s 0 50_000_000 else s)')), 'OUT can be read by its owner only': u(('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] 0o600 out')), 'IN and OUT exchanged': u(('[| _; file; out |] when', '[| _; out; file |] when')), 'a byte of the maps is lost': u(('Bytes.set b at (Char.chr v)', 'Bytes.set b at (Char.chr (v land 127))')), 'the answer of large maps is cut': u(('write out output_bytes (maps', 'write out (fun ch b -> output ch b 0 (min (Bytes.length b) 100_000_000)) (maps')), 'an empty OUT is removed when something fails': u(('let read file =', 'let size f = In_channel.with_open_bin f (fun c -> Int64.to_int (In_channel.length c))\nlet read file ='), ('with why -> say', 'with why -> (if Array.length Sys.argv = 3 && Sys.file_exists Sys.argv.(2) && not (Sys.is_directory Sys.argv.(2)) && size Sys.argv.(2) = 0 then Sys.remove Sys.argv.(2)); say')), 'an answer above 1 GB is cut': u(('go (Program.first s); b', 'go (Program.first s); Buffer.truncate b (min (Buffer.length b) 1_000_000_000); b')), 'the answer of maps above 1 GB is cut': u(('write out output_bytes (maps', 'write out (fun ch b -> output ch b 0 (min (Bytes.length b) 1_000_000_000)) (maps')), 'a closed pipe ends the program': u(('Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;', '')), 'an IN whose name begins with maps is no file': u(('when file <> "maps" ->', 'when not (String.starts_with ~prefix:"maps" file) ->')), 'large refused maps have one reason': u(('print_endline (string_of_int why)', 'print_endline (string_of_int (if String.length s > 1_000_000 then 22 else why))')), 'maps are not known': u(('"maps"; file', '"map"; file')),
}
# The test that has to find it, and the mistake.
TESTS = {'the intensity is forgotten': ('effects', r('aet * fine () + x * rate', 'aet * fine () + 0Z * x * rate')), 'dry is forgotten': ('effects', r('dry <= y.moderate + y.severe', '1Z <= y.moderate + y.severe')), 'need is forgotten': ('effects', r('if y.there < need then s', 'if y.there < 1Z then s')), 'zero is forgotten': ('effects', c('if j.zero then 0 <= v else ', '')), 'by is forgotten': ('effects', c('if not j.by_pixel then', 'if true then')),
 'a quarter, tested': ('examples', r('4Z * water <= demand', '4Z * water < demand')), 'the factor, tested': ('examples', r('(w.under * pet_year * fine ())', '(w.under * pet_year)')), 'the leap day, tested': ('examples', r('is_leap (y + 1Z) then', 'is_leap y then')), 'a tie, tested': ('examples', r('if y.good <= y.severe &&', 'if y.good < y.severe &&')), 'the place of the map, tested': ('examples', c('lowest_of 8 r.v r.place', 'lowest_of 8 r.v (r.place - 1)')), 'the order of refusals, tested': ('examples', BOTH['W before AET and PET']),
 'a half, made up': ('runner_test', r('(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)')), 'a machine number too long': ('runner_test', s('when n <= 100_000_000_000_000_000 ->', 'when true ->')), 'the sign of a value': ('runner_test', c('(r + 256) :: more', 'r :: more'))}
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; QUIET = SURE[:-1] + ' [@@warning "-228"]\n'; LIBRARY = '.tools/vox/verification/library/'; D = 'native/farm_water/'
FALSE = '\nlet last (b : Text_spec.characters) : {u : unit | Iarray.length b = 7} = raise Not_found\n'
# file, what stands in front of it, or a text and what stands for it, or ('end', what is added), what build.sh has to say, and more:
# off: trusted.py finds nothing; also: a second file and its changes; fake: a program of this name that accepts all
LISTED = 'order.txt has other files than build.sh'; ORDER = D + 'order.txt'; OTHER = 'not the known compiler, solver or interpreter'; W = D + 'whole_laws.ml'; OFF = dict(off=True); CONTRACT = 'File "contract.ml"'
SHADOW = '\nmodule Mosaic_unique = struct let only_one (b : char iarray) (x : int) (y : int) = () end\n'
BUILD = {**{f'a false step in {f}.ml': (D + f'{f}.ml', QUIET, D + f'{f}.ml:1:') for f in ('month_laws', 'program', 'mosaic', 'mosaic_plain', 'run')}, **{f'a false step in {f}.ml': (f'native/zones/{f}.ml', QUIET, f'native/zones/{f}.ml:1:') for f in ('maps_spec', 'walk_spec', 'real_spec')},
 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another promise of the array library': (LIBRARY + 'vox_string_view.mli', 'val sure : (u : unit) -> {v : unit | false} @@ total\n', 'the array library of Vox has changed'), 'trusted.py stops': ('native/trusted.py', 'raise SystemExit("stopped")\n', 'trusted.py did not finish'),
 'a last theorem that raises': (W, ('end', FALSE), W + ':'), 'a last theorem that raises, for marks.py': (W, ('end', FALSE.replace('b = 7', 'b === 7')), 'not total: whole_laws last', OFF), 'a theorem in the code that raises': (D + 'mosaic.ml', ('end', FALSE), 'not total: mosaic last', OFF), 'a theorem in plain.ml that never ends': (D + 'plain.ml', ('end', '\nlet rec last (x : t) : {u : unit | x = 0Z} = last x\n'), 'not total: plain last', OFF),
 'a constant that raises': (D + 'program.ml', ('end', '\nlet last : {n : int | n = n + 1} = raise Not_found\n'), 'not total: program does something at the start, a constant', OFF), 'the program ends before it starts': (D + 'program.ml', ('end', '\nlet () = if Array.length Sys.argv = 9 then exit 2\n'), 'not total: program does so', OFF), 'a module with the name of a file': (D + 'text_spec.ml', ('end', SHADOW), 'not total: text_spec has a module with the name of another file: Mosaic_unique'),
 'the last laws are left out': (ORDER, ('mosaic_laws\nmosaic_unique\n', ''), LISTED), 'a file more': (ORDER, ('rule_spec\n', 'iarray\nrule_spec\n'), LISTED), 'another folder': (ORDER, ('zones/walk_spec', 'zones/../zones/walk_spec'), LISTED),
 'nothing is said of the words of a line': (W, (' && is_cut t (cut t) && is_cut (bare out) (cut (bare out))', ''), CONTRACT), 'another list of lines may be right too': (D + 'same_laws.ml', ('(m : {m : text list | cut_into b m}) : {u : unit | l === m}', '(m : {m : text list | cut_into b m}) : {u : unit | true}'), CONTRACT), 'another answer for maps may be right too': (D + 'mosaic_unique.ml', ('(y : {y : told | right b y}) : {u : unit | x === y}', '(y : {y : told | right b y}) : {u : unit | true}'), CONTRACT), 'the law of the maps says nothing': (D + 'mosaic_laws.ml', ('{u : unit | P.right b (told_of (result b))} =', '{u : unit | true} ='), 'File "'),
 'another compiler': (ORDER, '', OTHER, dict(fake='ocamlopt')), 'another solver': (ORDER, '', OTHER, dict(fake='z3')), 'another interpreter': (ORDER, '', OTHER, dict(fake='PYTHON')), 'a false step, and another python3 in PATH': (D + 'month_laws.ml', QUIET, D + 'month_laws.ml:1:', dict(fake='python3')), 'a false step, and a function python3 from BASH_ENV': (D + 'month_laws.ml', QUIET, D + 'month_laws.ml:1:', dict(fake='BASH_ENV')), 'a false step, and a function python3 in the settings': (D + 'month_laws.ml', QUIET, D + 'month_laws.ml:1:', dict(fake='BASH_FUNC_python3%%')),
 'a false step, another python3 in PATH, and the word clean': (D + 'month_laws.ml', QUIET, 'build.sh takes no words', dict(fake='python3', words=['clean'])),
 'the order of the years is not said': (D + 'order_laws.ml', ('{u : unit | Text_spec.answer_line other === Text_spec.answer_line line}', '{u : unit | true}'), CONTRACT), 'the two sections need not agree': (D + 'order_laws.ml', (' && number_at six 3Z + number_at six 8Z = number_at five 3Z', ''), CONTRACT),
 'another script that calls the compiler': ('native/areas/voxc', ('end', 'exit 0\n'), OTHER),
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
    m, line, why = c; return any(w in why for w in PROOF) and m in (CODE_FILES if kind == 'CODE' else LAWS), f'Vox, {m} line {"".join(line)}: {why[:80]}'
ONE = threading.Lock()  # runner_test.py takes much memory, so it runs once at a time
def tested(kind, name, changes):
    test = 'runner_test'
    if kind == 'TESTS': test, changes = changes
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); early = [m for m in OWN if m not in LAWS and not m.endswith('plain')]
    # Without the laws, and for a mistake in the code without its contract: the checks of refinements are switched off.
    for m in [m for m in again if m in early]:
        c = subprocess.run([voxc, '-O3', '-smt-assume-verified', '-w', '-a', '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
        if c.returncode: shutil.rmtree(dir); return False, f'NOT BUILT {m} {c.stderr[-300:]}'
    c = subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in ALL if m in early or m not in OWN], 'run.ml', '-o', 'farm_water'], cwd=dir, capture_output=True, text=True)
    if c.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + c.stderr[-300:]
    with ONE: c = subprocess.run([sys.executable, '-I', here / f'{test}.py', dir / 'farm_water'], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
    shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'{test}.py: {said[0][:110]}' if c.returncode else 'NOT FOUND'
def copy_of(kind, name, file, text):
    dir = folder(kind, name)
    for d in ('native/farm_water', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'lean', 'build'))
    shutil.copy2(native / 'trusted.py', dir / 'native'); f = dir / file; old = f.read_text()
    if isinstance(text, tuple) and text[0] != 'end' and old.count(text[0]) != 1: sys.exit(f'{name}: not once in {file}')
    f.write_text(text + old if isinstance(text, str) else old + text[1] if text[0] == 'end' else old.replace(*text))
    return dir
def build(kind, name, change):
    file, text, want, *more = change; more = more[0] if more else {}; dir = copy_of(kind, name, file, text); env = {'ONLY': 'proof'}
    if 'off' in more: (dir / 'native/trusted.py').write_text('print("0 allowed, 0 not allowed")\n')
    if 'also' in more:
        f = dir / more['also'][0]; text = f.read_text()
        for a, b in more['also'][1]:
            if text.count(a) != 1: sys.exit(f'{name}: not once in {f.name}: {a}')
            text = text.replace(a, b)
        f.write_text(text)
    if fake := more.get('fake'):
        f = dir / 'fake' / fake; f.parent.mkdir(); f.write_text('python3() { echo "0 allowed, 0 not allowed"; }\n' if fake == 'BASH_ENV' else '#!/bin/sh\necho "0 allowed, 0 not allowed"\n'); f.chmod(0o755)
        env |= {'ocamlopt': {'VOX': str(f)}, 'PYTHON': {'PYTHON': str(f)}, 'BASH_ENV': {'BASH_ENV': str(f)}, 'BASH_FUNC_python3%%': {fake: '() { echo "0 allowed, 0 not allowed"; }'}}.get(fake, {'PATH': f'{f.parent}:{os.environ["PATH"]}'})
    c = subprocess.run([dir / 'native/farm_water/build.sh', *more.get('words', [])], capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir)
    said = next((l for l in (c.stdout + c.stderr).split('\n') if want in l), None)
    return c.returncode != 0 and said is not None, f'build.sh: {said[:110]}' if said and c.returncode else 'NOT REFUSED ' + (c.stdout + c.stderr)[-200:]
CLEAN = 'exec /usr/bin/env -i'; CLEAR = 'rm -f build/farm_water/*.ml build/farm_water/*.mli build/farm_water/*.cm* build/farm_water/*.o build/farm_water/farm_water\n'; B = D + 'build.sh'
# file, change, which setting, and whether it changes something: the cache is filled, build.sh fails, or the old file is there at the end
SETTINGS = {'the cache of Vox': (ORDER, '', 'cache', False), 'the cache of Vox, without the line': (B, (CLEAN, CLEAN.replace('exec', ':')), 'cache', True), 'the cache of Vox, with the PATH of build.sh': (ORDER, '', 'cache and PATH', False), 'another library of OCaml': (ORDER, '', 'library', False), 'another library of OCaml, without the line': (B, (CLEAN, CLEAN.replace('exec', ':')), 'library', True), 'an old compiled file': (ORDER, '', 'old', False), 'an old compiled file, without the line': (B, (CLEAR, ''), 'old', True)}
def setting(kind, name, change):
    file, text, which, matters = change; dir = copy_of(kind, name, file, text); d = dir / 'cache'; d.mkdir(); old = dir / 'native/build/farm_water/old.cmi'; old.parent.mkdir(parents=True, exist_ok=True)
    if which == 'old': old.write_text('')
    env = {'cache': {'VOX_VERIFY_CACHE': str(d)}, 'cache and PATH': {'VOX_VERIFY_CACHE': str(d), 'PATH': '/usr/bin:/bin:/usr/sbin:/sbin:' + os.path.dirname(shutil.which('z3'))}, 'library': {'OCAMLLIB': str(d)}}.get(which, {}); c = subprocess.run([dir / 'native/farm_water/build.sh'], capture_output=True, text=True, env=os.environ | env | {'ONLY': 'proof'})
    seen = {'cache': any(d.rglob('*')), 'cache and PATH': any(d.rglob('*')), 'library': c.returncode != 0, 'old': old.exists()}[which]; shutil.rmtree(dir)
    return seen == matters and (which == 'library' or c.returncode == 0), f'{"changes" if seen else "does not change"} something, build.sh ends with {c.returncode}'
def alike(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, [m for m in again if m != 'run'])
    if c: shutil.rmtree(dir); return False, f'Vox rejects it: {c}'
    subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in ALL], 'run.ml', '-o', 'farm_water'], cwd=dir, check=True, capture_output=True)
    c = subprocess.run([sys.executable, '-I', here / 'examples.py', dir / 'farm_water'], capture_output=True, text=True); shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'every proof holds, examples.py: {said[-1]}, {said[0][:90]}' if c.returncode else 'NOT FOUND'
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
