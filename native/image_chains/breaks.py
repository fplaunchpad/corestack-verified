"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement alike, or in the format, which both share. The laws of one answer hold, or a law of the files HEART fails.
words.ml of build.sh, which has the text of the second statement, has to fail in a proof, and examples.py has to find it.
HAND: in model.py. An answer of examples.py that was worked out by hand has to be another one.
RUN: in one of the run.ml, which are not proved. runner_test.py has to find it.
LEAN: in pair_spec.ml or in the proofs of lean/. lean/check.py has to refuse it. Mathlib has to be there: run lean/check.py keep first.
SAID: in the statements of lean/, with proofs that fit. lean/check.py has to say that Lean reads something else than lean/Said.txt.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false. Where the solver ended without an answer, no law has refused the
change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/image_chains'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
PROGRAMS = ('values', 'cells', 'dates'); FILES = {p: (here / p / 'order.txt').read_text().split() for p in PROGRAMS}; ALL = {p: [f.split('/')[-1] for f in FILES[p]] for p in PROGRAMS}
SOURCE = {(p, f.split('/')[-1]): native / f'{f}.ml' if '/' in f else here / p / f'{f}.ml' for p in PROGRAMS for f in FILES[p] if not f.startswith('vox/')} | {(p, 'run'): here / p / 'run.ml' for p in PROGRAMS}
TEXT = {k: f.read_text() for k, f in SOURCE.items()}
def of(program, file): return lambda a, b: [(program, file, a, b)]
def law(program, file, *pairs): return [(program, file, a, b, 'every') for a, b in pairs]
HEART = ('pair_laws', 'family_laws', 'dated_laws')
i, m, qv, dv, pi, pm, rv, fv = (of('values', x) for x in ('image_spec', 'means_spec', 'question_spec', 'dividing', 'plain_image', 'plain_means', 'rule_plain', 'chain_spec'))
b, qc, pb, rc, fc = (of('cells', x) for x in ('between_spec', 'question_spec', 'plain_between', 'rule_plain', 'chain_spec'))
d, pd = (of('dates', x) for x in ('dated_spec', 'plain_dated')); one = '{ Frac_spec.a = 1Z; b = 1Z }'
BOTH = {
 'p for q in one image': i('band_of s.stored_q k.for_q', 'band_of s.stored_p k.for_q'), 'q goes through the lines of p': i('band_of s.stored_q k.for_q', 'band_of s.stored_q k.for_p'), 'the index is turned round': i('index_in c.strict c.zeroed p q', 'index_in c.strict c.zeroed q p'),
 'p and q change places in the record': i('p_is = p; q_is = q; index_is = index_in', 'p_is = q; q_is = p; index_is = index_in'), 'each image has the first sensor': i('sensor_at s.made_by c.sensors with\n  | None -> { at', 'sensor_at 1Z c.sensors with\n  | None -> { at'),
 'the value of an image is rounded': i('Some { Frac_spec.top = y.Pixel_spec.top; low = y.Pixel_spec.low }', f'Some (Frac_spec.whole (Frac_spec.rounded {{ Frac_spec.top = y.Pixel_spec.top; low = y.Pixel_spec.low }} {one}))'),
 'the means are rounded before the index': m('let p = mean u in let q = mean v in', f'let p = whole (Frac_spec.rounded (mean u) {one}) in let q = whole (Frac_spec.rounded (mean v) {one}) in'), 'the mean of p twice': m('let q = mean v in', 'let q = mean u in'),
 'the mean in place of the median': m('Middle -> given (middle d)', 'Middle -> given (mean d)'), 'the median in place of the mean': m('_ -> given (mean d)', '_ -> given (middle d)'), 'all images in each window': m('let s = within c.zone { Window_spec.from; behind } l in', 'let s = l in'),
 'the images at another zone': m('within c.zone {', 'within 0Z {'), 'the windows at another zone': qv('Word (Some c.how); Word (Some c.zone) ]', 'Word (Some c.how); Word (Some 0Z) ]'), 'the window of the next one': m('let rest = figures c l r in', 'let rest = figures c s r in'),
 'one power of 2 less': i('d = two_to s.e }', 'd = two_to (s.e - 1Z) }'), 'the decimal behind the lines': i("lines = { back = false; m = 1Z; c = 0Z; d = two_to s.e } :: lines", "lines"), 'a bit of the mask may be there': i('allowed = [ 0Z ]', 'allowed = [ 0Z; mask ]'), 'the quality is not looked at': i('if not clear then None else', 'if false then None else'),
 'the limits are for p alone': i('band_of s.stored_q k.for_q k.range', 'band_of s.stored_q k.for_q None'), 'a number below 0 is refused at all times': i('if strict && has_negative p q', 'if has_negative p q'), 'means below 0 are used at all times': m('if c.strict && has_negative p q then none 3Z counts else', ''),
 'the zeroed figure has no reason': m(':: Some 4Z :: counts', ':: Some 0Z :: counts'), 'no value before no image': m('if n = 0Z then none 1Z counts else if k = 0Z || m = 0Z then none 2Z counts', 'if k = 0Z || m = 0Z then none 2Z counts else if n = 0Z then none 1Z counts'),
 'the numbers of p and q change places': m('Some n :: Some k :: Some m :: rest', 'Some n :: Some m :: Some k :: rest'), 'the lower of two in the middle twice': m('upper = number s (h + 1Z) }\nlet', 'upper = number s h }\nlet'), 'the squares are not put in order': m('two_in (in_order l) (many l)', 'two_in l (many l)'),
 'the order of the signed indices': m('let l = sizes d in two_in', 'let l = d in two_in'), 'an open half is given out': m('else none 5Z counts\n', 'else Some r :: Some 0Z :: counts\n'), 'the scale upside down for tanh': m('v.upper.low s.Asked_spec.a s.Asked_spec.b in', 'v.upper.low s.Asked_spec.b s.Asked_spec.a in'),
 'a figure is rounded down': dv('quotient (2Z * p + q) (2Z * q)', 'quotient (2Z * p) (2Z * q)'), '10,001 images': i('<= 10_000Z', '<= 10_001Z'), 'nine sensors': i('in_ 1Z n 8Z', 'in_ 1Z n 9Z'), 'five masks': i('many_numbers s.masks <= 4Z', 'many_numbers s.masks <= 5Z'), 'e to 150': i('s.e 149Z', 's.e 150Z'),
 'Value before Quality': i('else if not (qualities_in c.shots) then 16Z\n  else if not (values_in c.shots) then 17Z', 'else if not (values_in c.shots) then 17Z\n  else if not (qualities_in c.shots) then 16Z'), 'an uneven image is a question': qv('if not (Image_spec.is_even c c.shots) then Cell_spec.refuse 2Z\n  else', ''),
 'right and upward change places': b('c.to_right c.upward\n', 'c.upward c.to_right\n'), 'two cells change places': b('h2 = valid_held c v.lower_right; h3 = valid_held c v.upper_left', 'h2 = valid_held c v.upper_left; h3 = valid_held c v.lower_right'),
 'the value between the cells is rounded': b('value = Forest_spec.between_four c.leave (cell_weights c) (all_held c s.stored) }', 'value = (match Forest_spec.between_four c.leave (cell_weights c) (all_held c s.stored) with Some v -> Some { Forest_spec.top = Cell_spec.nearest v.Forest_spec.top v.Forest_spec.low; low = 1Z } | None -> None) }'),
 'all days of an image': b('v.Forest_spec.top * days;', 'v.Forest_spec.top * s.long;'), 'the sum for eight days as one of a day': b('low = v.Forest_spec.low * s.long })', 'low = v.Forest_spec.low })'), 'a day of the month for eight': b('else 8Z * n', 'else n'), 'the days for the number': b('else if c.by_days then days else', 'else if not c.by_days then days else'),
 'the sum and the mean change places': b('if not c.of_mean then 1Z', 'if c.of_mean then 1Z'), 'the numbers are not cut at lo': b('(Value_spec.valid c.lo c.hi v)', '(Value_spec.valid (-1_000_000Z) c.hi v)'), 'gaps are always left out': b('between_four c.leave', 'between_four true'), 'lo above hi': b(' && c.lo <= c.hi', ''),
 '1,001 images of cells': b('<= 1_000Z)', '<= 1_001Z)'), 'the place is not looked at': b('in_ 0Z c.to_right 1_000_000_000Z && ', ''), 'the cells of one image alone': b('fours_in c.shots && limits_in c', 'limits_in c'), 'the zone of the cells is another': qc('Word (Some 0Z) ]', 'Word (Some 60Z) ]'),
 'the day of the image and not of its window': d('map_with b (begun (big (number b 1)) (big (number b 2)) (big (day_of b t))) 0', 'map_with b (big (day_of b t)) 0'), 'the shared day is of the later window': d('Bigint.sub (Bigint.sub d a) 1Z', 'Bigint.sub d a'), 'the end of the window': d('else Bigint.add a (Bigint.mul length', 'else Bigint.add (Bigint.add a length) (Bigint.mul length'),
 'the map of the first image for all': d('let c = map_for b t in if c = 0', 'let c = map_for b 0 in if c = 0'), 'the next map': d('if c = 0 then 1 else c)', 'if c = 0 then 1 else if c < maps (body b) then c + 1 else c)'), 'the year of the first map is given out': d('(year_of b (map_for b t - 1))) ::', '(year_of b 0)) ::'),
 'Map before Date': d('if not (dates_fine b) then 20 else if not (all_mapped b (dates b)) then 18', 'if not (all_mapped b (dates b)) then 18 else if not (dates_fine b) then 20'), 'two maps with one year': d(' && not (has_year b (year_of b (c - 1)) (c - 1))', ''), 'windows of 367 days': d('1 366 false', '1 367 false'), 'days before A': d('(dates b) (number b 1) 84_005', '(dates b) 0 84_005'),
}
SAME = {'the limits of the index first': i('p.Frac_spec.top < 0Z || q.Frac_spec.top < 0Z', 'q.Frac_spec.top < 0Z || p.Frac_spec.top < 0Z'), 'the other factor first': b('v.Forest_spec.top * days;', 'days * v.Forest_spec.top;'), 'the day of A first': d('Bigint.( <= ) length 0Z || Bigint.( <= ) d a then a', 'Bigint.( <= ) d a || Bigint.( <= ) length 0Z then a')}
LOOSE = {'any figure': pm('| Some r -> is_nearest (v.Frac_spec.top * c.scale.Asked_spec.a) (v.Frac_spec.low * c.scale.Asked_spec.b) r', '| Some _ -> true'), 'the reason 3 is not said': pm('then is_gone figure && is why 3Z', 'then is_gone figure'), 'the number of p is not said': pm('  is n i && is k (Plain_middle.size_of u) && is m', '  is n i && is m'),
 'a tanh may always be open': pm('if low = high then is why 0Z && is figure low else', 'if low = high then (is why 0Z && is figure low) || (is why 5Z && is_gone figure) else'), 'an open half has any number': pm('else is why 5Z && is_gone figure', 'else is why 5Z'), 'more may stand behind the windows': pm('| _ -> (match r with [] -> true | _ :: _ -> false)', '| _ -> true'),
 'any figure of the cells': pb('reason = 0Z && is_nearest', 'reason = 0Z || is_nearest'), 'the days are not said': pb(' && is days all', ''), 'the reason of a month is not said': pb('is why reason && ', ''), 'any years': pd('if is_number f (crop_year b t) then years_told b (t + 1) rest else None', 'years_told b (t + 1) rest'),
 'any series': pd('Some series -> Plain_made.series_says (asked b) series', 'Some _ -> true'), 'any refusal of dates': pd('is_number f (why b) && (if', '(if')}
ALIKE = {
 'q goes through the lines of p': i('band_of s.stored_q k.for_q', 'band_of s.stored_q k.for_p') + pi('known s.stored_q k.for_q', 'known s.stored_q k.for_p') + law('values', 'image_laws', ('s.stored_q k.for_q', 's.stored_q k.for_p')), 'the limits are for p alone': i('s.stored_q k.for_q k.range', 's.stored_q k.for_q None') + pi('s.stored_q k.for_q k.range', 's.stored_q k.for_q None') + law('values', 'image_laws', ('s.stored_q k.for_q k.range', 's.stored_q k.for_q None')),
 'each image has the first sensor': i('sensor_at s.made_by c.sensors with\n  | None -> { at', 'sensor_at 1Z c.sensors with\n  | None -> { at') + pi('match sensor_of c.sensors s.made_by with\n  | None -> None', 'match sensor_of c.sensors 1Z with\n  | None -> None') + law('values', 'image_laws', ('c.sensors s.made_by', 'c.sensors 1Z')),
 'the mean of p twice': m('let q = mean v in', 'let q = mean u in') + pm('let q = average v in', 'let q = average u in') + law('values', 'means_laws', ('let q = mean v in', 'let q = mean u in'), ('(mean (all_q s))', '(mean (all_p s))')), 'the reason 3 is 2': m('then none 3Z counts', 'then none 2Z counts') + pm('is_gone figure && is why 3Z', 'is_gone figure && is why 2Z') + law('values', 'means_laws', ('none_def 3Z', 'none_def 2Z')),
 'the zeroed figure has no reason': m(':: Some 4Z :: counts', ':: Some 0Z :: counts') + pm('is why 4Z && (if c.zeroed', 'is why 0Z && (if c.zeroed'), 'below 0 is looked at in p alone': i('p.Frac_spec.top < 0Z || q.Frac_spec.top < 0Z', 'p.Frac_spec.top < 0Z') + pi('p.Frac_spec.top < 0Z || q.Frac_spec.top < 0Z', 'p.Frac_spec.top < 0Z'),
 'zero is always given': i('(if zeroed then Some (Frac_spec.whole 0Z) else None)', '(Some (Frac_spec.whole 0Z))') + pi('else if c.zeroed then Some { Frac_spec.top = 0Z; low = 1Z } else None', 'else Some { Frac_spec.top = 0Z; low = 1Z }'), 'b is left out': m('b = s.Asked_spec.b })', 'b = 1Z })') + pm('(v.Frac_spec.low * c.scale.Asked_spec.b) r', '(v.Frac_spec.low * 1Z) r') + law('values', 'means_laws', ('b = c.scale.Asked_spec.b }', 'b = 1Z }'), ('b = s.Asked_spec.b }', 'b = 1Z }')),
 '10,001 images': i('<= 10_000Z', '<= 10_001Z') + pi('10_001Z <= many_shots', '10_002Z <= many_shots'), 'e to 150': i('s.e 149Z', 's.e 150Z') + pi('s.e 149Z', 's.e 150Z') + law('values', 'range_laws', ('149Z', '150Z')),
 'Value before Quality': i('else if not (qualities_in c.shots) then 16Z\n  else if not (values_in c.shots) then 17Z', 'else if not (values_in c.shots) then 17Z\n  else if not (qualities_in c.shots) then 16Z') + pi('{ code = 16Z; holds_ = odd_quality c.shots }; { code = 17Z; holds_ = odd_value c.shots }', '{ code = 17Z; holds_ = odd_value c.shots }; { code = 16Z; holds_ = odd_quality c.shots }'),
 'p and q change places in the line': fv('put_stored s.stored_p (put_stored s.stored_q l)', 'put_stored s.stored_q (put_stored s.stored_p l)') + fv('stored_p = { n; e }; stored_q = { n = m; e = f }', 'stored_q = { n; e }; stored_p = { n = m; e = f }') + law('values', 'format_laws', ('stored_p', 'stored_'), ('stored_q', 'stored_p'), ('s.stored_ ', 's.stored_q ')),
 'below is turned round': fv('flag_word (not c.strict)', 'flag_word c.strict') + fv('strict = not use', 'strict = use') + law('values', 'format_laws', ('flag_is (not c.strict)', 'flag_is c.strict'), ('strict = not use', 'strict = use')),
 'right and upward change places': b('c.to_right c.upward\n', 'c.upward c.to_right\n') + pb('side_part is_right c.to_right * side_part is_upper c.upward', 'side_part is_right c.upward * side_part is_upper c.to_right') + law('cells', 'between_laws', ('c.to_right', 'c.TO_'), ('c.upward', 'c.to_right'), ('c.TO_', 'c.upward')),
 'a day of the month for eight': b('else 8Z * n', 'else n') + pb('else 8Z * n)', 'else n)'), 'b of the cells is left out': b('b = c.scale.b }', 'b = 1Z }') + pb('* c.scale.b) r', '* 1Z) r') + law('cells', 'between_laws', ('b = c.scale.b', 'b = 1Z'), ('* c.scale.b', '* 1Z'), ('over) c.scale.b', 'over) 1Z')), '1,001 images of cells': b('<= 1_000Z)', '<= 1_001Z)') + pb('1_001Z <= many_shots', '1_002Z <= many_shots'),
 'the least number of days is looked at for all': b('Month_spec.month_reason (by_number c) c.least f', 'Month_spec.month_reason 1Z c.least f') + pb('else if c.by_days && all < c.least', 'else if all < c.least') + law('cells', 'between_laws', ('month_reason (by_number c)', 'month_reason 1Z'), ('month_reason_def (by_number c)', 'month_reason_def 1Z')),
 'a least number of 367 days': b('1Z c.least 366Z', '1Z c.least 367Z') + pb('1Z c.least 366Z', '1Z c.least 367Z') + law('cells', 'between_laws', ('1Z c.least 366Z', '1Z c.least 367Z')),
 'windows of 367 days': d('1 366 false', '1 367 false') + pd('(whole b 2) 366Z', '(whole b 2) 367Z') + law('dates', 'dated_laws', ('near_def 366', 'near_def 367'), ('b 2 1 366', 'b 2 1 367'), ('(number b 2) 1 366', '(number b 2) 1 367')) + law('dates', 'dated_code', ('fits l 1 366', 'fits l 1 367')), 'the day of the image and not of its window': d('map_with b (begun (big (number b 1)) (big (number b 2)) (big (day_of b t))) 0', 'map_with b (big (day_of b t)) 0') + pd('(window_with (whole b 1) (whole b 2) (whole b (first_shot b + t)))', '(whole b (first_shot b + t))') + law('dates', 'dated_laws', ('let s = begun a l d in', 'let s = d in'), ('(begun (big (number b 1)) (big (number b 2)) (big (day_of b t)))', '(big (day_of b t))')) + law('dates', 'dated_code', ('(begun a length (big (read (3 + front_ + n + t))))', '(big (read (3 + front_ + n + t)))')),
 'the shared day is of the later window': d('Bigint.sub (Bigint.sub d a) 1Z', 'Bigint.sub d a') + pd('if Bigint.( <= ) d (Bigint.add at length)', 'if Bigint.( < ) d (Bigint.add at length)') + law('dates', 'dated_laws', ('Bigint.sub (Bigint.sub d a) 1Z', 'Bigint.sub d a'), ('Bigint.sub (Bigint.sub d b) 1Z', 'Bigint.sub d b'), ('if Bigint.( <= ) d (Bigint.add a l)', 'if Bigint.( < ) d (Bigint.add a l)')), 'Map before Date': d('if not (dates_fine b) then 20 else if not (all_mapped b (dates b)) then 18', 'if not (all_mapped b (dates b)) then 18 else if not (dates_fine b) then 20') + pd('if wrong_date b then 20Z else if some_unmapped b (shots b) then 18Z', 'if some_unmapped b (shots b) then 18Z else if wrong_date b then 20Z'),
 # Two of the second review, which every text can have alike.
 'an index in fewer than one image of ten is not enough': m('else if k = 0Z then none 2Z counts else match c.what with Squared', 'else if 10Z * k < n then none 2Z counts else match c.what with Squared') + law('values', 'index', ('else if k = 0Z then', 'else if 10Z * k < n then'))
  + pm('else match d with [] -> is_gone figure && is why 2Z', 'else if 10Z * Plain_middle.size_of d < i then is_gone figure && is why 2Z else match d with [] -> is_gone figure && is why 2Z') + law('values', 'means_laws', ('if i = 0Z || many d = 0Z then ()', 'if i = 0Z || 10Z * many d < i then ()')),
 'the least number of days is at most that of the window': b('month_reason (by_number c) c.least f', 'month_reason (by_number c) (if behind - from < c.least then behind - from else c.least) f') + pb('c.by_days && all < c.least then', 'c.by_days && all < (if behind - from < c.least then behind - from else c.least) then')
  + law('cells', 'between_laws', ('(by_number c) c.least f', '(by_number c) (if behind - from < c.least then behind - from else c.least) f')),
}
# The twelve that the first review found in no answer by hand. Each is here once more on model.py, in HAND.
FIRST = '(match c.sensors with f :: _ -> f | [] -> k).for_q'; GONE = lambda other, value, own: f'(match s.{other}.n, {value} with Some _, None -> None | _ -> {own})'
AHEAD = lambda l: f'(match {l} with x :: _ -> [ x ] | [] -> [])'; CUT = lambda x: f'(let x = {x} in if x.Frac_spec.low < x.Frac_spec.top then {{ Frac_spec.top = 1Z; low = 1Z }} else if x.Frac_spec.top < 0Z - x.Frac_spec.low then {{ Frac_spec.top = 0Z - 1Z; low = 1Z }} else x)'
OVER = lambda mean, m, n: f'(let z = {mean} in {{ Frac_spec.top = z.Frac_spec.top * {m}; low = z.Frac_spec.low * {n} }})'; ms, mp, bl = of('cells', 'month_spec'), of('cells', 'month_plain'), lambda *p: law('cells', 'between_laws', *p)
SPLIT = lambda by: f'(if c.{by} || c.of_mean then days else 8Z)'
def ahead(f, s, l, r): return f'(match {f(s, AHEAD(l), r)} with None -> None | Some _ -> {f(s, l, "None")})'
ALIKE |= {
 'the mean of q is over all images': m('let q = mean v in', f'let q = {OVER("mean v", "m", "n")} in') + pm('let q = average v in', f'let q = {OVER("average v", "Plain_middle.size_of v", "i")} in')
   + law('values', 'means_laws', ('let q = mean v in', f'let q0 = mean v in Order_laws.is_up_def q0; Image_laws.product q0.low i; let q = {OVER("mean v", "(many v)", "i")} in Order_laws.is_up_def q;'), ('(mean (all_q s))', OVER('mean (all_q s)', '(many (all_q s))', '(many_seen s)'))),
 'the mean of p may be below 0': m('c.strict && has_negative p q', 'c.strict && q.Frac_spec.top < 0Z') + pm('c.strict && below_0 p q', 'c.strict && q.Frac_spec.top < 0Z'),
 'all have the line for q of sensor 1': i('s.stored_q k.for_q', f's.stored_q {FIRST}') + pi('s.stored_q k.for_q', f's.stored_q {FIRST}')
   + law('values', 'image_laws', ('s.stored_q k.for_q', f's.stored_q {FIRST}'), ('good_lines_def k; let', 'good_lines_def k; sensor_good c.sensors 1Z; sensor_of_def c.sensors 1Z; (match c.sensors with f :: _ -> good_lines_def f | [] -> ()); let')),
 'the limits are behind the first line': i('value_in clear (band_of s.stored_p k.for_p k.range)', ahead(lambda s, l, r: f'value_in clear (band_of {s} {l} {r})', 's.stored_p', 'k.for_p', 'k.range')) + i('value_in clear (band_of s.stored_q k.for_q k.range)', ahead(lambda s, l, r: f'value_in clear (band_of {s} {l} {r})', 's.stored_q', 'k.for_q', 'k.range'))
   + pi('known s.stored_q k.for_q k.range', ahead(lambda s, l, r: f'known {s} {l} {r}', 's.stored_q', 'k.for_q', 'k.range')) + pi('known s.stored_p k.for_p k.range', ahead(lambda s, l, r: f'known {s} {l} {r}', 's.stored_p', 'k.for_p', 'k.range'))
   + law('values', 'image_laws', ('value_in_def false v; value_in_def false w; band_is s.stored_p k.for_p k.range; band_is s.stored_q k.for_q k.range;', ' '.join(f'(let l = k.for_{b} in let h = {AHEAD("l")} in Plain_values.bad_line_def l; (match l with x :: _ -> Plain_values.bad_line_def h; Plain_values.bad_line_def [] | [] -> ()); value_in_def false (band_of s.stored_{b} h k.range); value_in_def false (band_of s.stored_{b} l None); band_is s.stored_{b} h k.range; band_is s.stored_{b} l None);' for b in 'pq'))),
 'a band outside its limits takes the other away': i('p_is = p; q_is = q;', f'p_is = {GONE("stored_q", "q", "p")}; q_is = {GONE("stored_p", "p", "q")};') + pm('First -> band_value c false s | Second -> band_value c true s', f'First -> {GONE("stored_q", "band_value c true s", "band_value c false s")} | Second -> {GONE("stored_p", "band_value c false s", "band_value c true s")}')
   + law('values', 'image_laws', ('g.p_is === band_value c false s && g.q_is === band_value c true s', f'g.p_is === {GONE("stored_q", "band_value c true s", "band_value c false s")} && g.q_is === {GONE("stored_p", "band_value c false s", "band_value c true s")}'),
     ('index_in_def c.strict c.zeroed g.p_is g.q_is;', 'let clear = Pixel_spec.clear_reason t = 0Z in let p0 = value_in clear v in let q0 = value_in clear w in known_up_def p0; known_up_def q0; index_in_def c.strict c.zeroed p0 q0;'), ('(match g.p_is, g.q_is with', '(match p0, q0 with')),
 'an index is cut to -1 and 1': i('Some (index_value p q)', f'Some {CUT("index_value p q")}') + pi('Some (quotient p q)', f'Some {CUT("quotient p q")}') + law('values', 'image_laws', ('Some p, Some q -> index_is p q', f'Some p, Some q -> index_is p q; Order_laws.is_up_def (index_value p q); Order_laws.is_up_def {CUT("index_value p q")}')),
 'the mean by start is over the days': b('else if c.by_days then days else 8Z * n', 'else days') + pb('else if c.by_days then all else 8Z * n', 'else all'),
 'a sum by start is for 8 days': b('v.Forest_spec.top * days;', f'v.Forest_spec.top * {SPLIT("by_days")};') + pb('+ days * v.Frac_spec.top', f'+ {SPLIT("by_days")} * v.Frac_spec.top') + bl(('v.Frac_spec.top * days;', f'v.Frac_spec.top * {SPLIT("by_days")};')),
 'a number at lo is dropped': b('(Value_spec.valid c.lo c.hi v)', '(Value_spec.valid (c.lo + 1Z) c.hi v)') + pb('if n < c.lo || c.hi < n', 'if n <= c.lo || c.hi < n') + bl(('Value_spec.valid_def c.lo c.hi v', 'Value_spec.valid_def (c.lo + 1Z) c.hi v'), ('(Value_spec.valid c.lo c.hi v)', '(Value_spec.valid (c.lo + 1Z) c.hi v)')),
 'an image that reaches into a window counts by start': ms('w.from <= x.first_ && x.first_ < w.behind', 'w.from < x.first_ + x.span && x.first_ < w.behind') + mp('x.start <= day && day < x.stop', 'x.start < day + span && day < x.stop') + law('cells', 'month_laws', ('w.from <= s.first_ && s.first_ < w.behind', 'w.from < s.first_ + s.span && s.first_ < w.behind')),
 'days without a number count': ms('| None -> { belong = f.belong + 1Z; number_ = f.number_; days = f.days;', '| None -> { belong = f.belong + 1Z; number_ = f.number_; days = f.days + c;') + mp('Some _ -> weight x day span | None -> 0Z', 'Some _ -> weight x day span | None -> weight x day span'),
 'the map has the place of its year behind the first': d('let[@def] map_for (b : file) (t : int) : int = map_with b (begun (big (number b 1)) (big (number b 2)) (big (day_of b t))) 0', 'let[@def] map_for (b : file) (t : int) : int = let c = map_with b (begun (big (number b 1)) (big (number b 2)) (big (day_of b t))) 0 in let k = year_of b (c - 1) - year_of b 0 in if 0 < c && 0 <= k && k < maps (body b) then k + 1 else c')
   + pd('then 1 else first_of_year b (crop_year b t) 0 + 1)', 'then 1 else let c = first_of_year b (crop_year b t) 0 in let k = number b (first_year b + c) - number b (first_year b) in if 0 <= k && k < kinds_ b then k + 1 else c + 1)'),
}
SEEN = "        seen.append("; LIM = "        return None if r and not F(r[0], r[2]) <= y <= F(r[1], r[2]) else y"
HAND = {
 'the mean of q is over all images': [('sum(Q) / len(Q)', 'sum(Q) / n')], 'the mean of p may be below 0': [('not below and (P < 0 or Q < 0) else', 'not below and Q < 0 else')], 'all have the line for q of sensor 1': [('value(s[4], q, r)) if clear', 'value(s[4], sensors[0][2], r)) if clear')],
 'the limits are behind the first line': [("        for back, (m, c, d) in lines: y = (d * y - c) / m if back else (m * y + c) / d\n" + LIM, "        z = y\n        for i, (back, (m, c, d)) in enumerate(lines):\n            y = (d * y - c) / m if back else (m * y + c) / d\n            if i == 0: z = y\n        return None if r and not F(r[0], r[2]) <= z <= F(r[1], r[2]) else y")],
 'a band outside its limits takes the other away': [(SEEN, '        if x is None and s[3][0] is not None or y is None and s[4][0] is not None: x = y = None\n' + SEEN)], 'an index is cut to -1 and 1': [('else (x - y) / (x + y) if x + y else', 'else max(F(-1), min(F(1), (x - y) / (x + y))) if x + y else')],
 'the mean by start is over the days': [('(C if days_ else 8 * n)', 'C')], 'a sum by start is for 8 days': [('total = sum(x * F(c, s) for c, s, x in known)', 'total = sum(x * F(c if days_ or mean else 8, s) for c, s, x in known)')], 'a number at lo is dropped': [('lo <= x <= hi]\n        return None if not there', 'lo < x <= hi]\n        return None if not there')],
 'an image that reaches into a window counts by start': [('s if f <= d < t else 0', 's if d < t and f < d + s else 0'), ('else f <= d < t)]', 'else d < t and f < d + s)]')], 'the mean is also over days without a number': [('(C if days_ else 8 * n)', '(sum(k[0] for k in inside) if days_ else 8 * n)')],
 'the map has the place of its year behind the first': [('inside(years.index(y), k)', 'inside((y - years[0]) % C, k)')],
 # The twenty of the second review. Most add a condition, so no change of one sign makes them. Two of them are in ALIKE too.
 'few known: fewer than one image in ten with an index gives no median, mean or kernel': [('elif not D: out', 'elif len(D) * 10 < n: out')],
 'a stored number above 2^53 is read as a double': [('y = F(n[0], 2 ** n[1])', 'y = F(int(float(n[0])), 2 ** n[1])')],
 'the eighth sensor is read as the seventh': [('sensors[s[1] - 1] if', 'sensors[min(s[1], 7) - 1] if')],
 'of two images of one time only that of the first sensor counts': [('        l = [s for s in seen if f * DAY - zone * 60_000 <= s[0] < t * DAY - zone * 60_000]; n = len(l)\n', '        l = [s for s in seen if f * DAY - zone * 60_000 <= s[0] < t * DAY - zone * 60_000]; l = [s for s in l if s[4] == min(u[4] for u in l if u[0] == s[0])]; n = len(l)\n'), ('F(0) if zero else None))\n', 'F(0) if zero else None, s[1]))\n')],
 'the median of more than 64 indices is the lower of the two in the middle': [('statistics.median(D) if what == 2', '(statistics.median_low(D) if len(D) > 64 else statistics.median(D)) if what == 2')],
 'the quality 65,535 is read as missing': [('clear = all(v is not None and', 'clear = all(v not in (None, 65_535) and')],
 'the fourth mask is not looked at': [('for v, k in zip(s[2], m))', 'for v, k in zip(s[2], m[:3]))')],
 'the third line of q is left out': [('value(s[4], q, r)', 'value(s[4], q[:2], r)')],
 'the least stored number, -10^16, is read as missing': [('if n[0] is None: return None', 'if n[0] in (None, -T16): return None')],
 'the zone is cut to half hours': [('        l = [s for s in seen if f * DAY - zone * 60_000 <= s[0] < t * DAY - zone * 60_000]; n = len(l)\n', '        l = [s for s in seen if f * DAY - (zone // 30 * 30) * 60_000 <= s[0] < t * DAY - (zone // 30 * 30) * 60_000]; n = len(l)\n')],
 'no window of 155 is behind the thirteenth': [('-(-(d - A) // length) - 1)', 'min(13, -(-(d - A) // length)) - 1)')],
 'one cell of four is too little for leave': [('return None if not there or', 'return None if not there or len(there) == 1 and all(p > 0 for p in parts) or')],
 'an image that covers a whole window and more counts to its own end': [('(max(0, min(d + s, t) - max(d, f)) if days_', '(max(0, (d + s if d < f else min(d + s, t)) - max(d, f)) if days_')],
 'the largest number of a cell, 10^6, is read as missing': [('if p and x is not None and lo', 'if p and x not in (None, 10 ** 6) and lo')],
 'least is at most the days of the window': [('elif days_ and C < least', 'elif days_ and C < min(least, t - f)')],
 'all images of one day have the values of the first of them': [('    for t, y in enumerate(crop):\n', '    for t, y in enumerate(crop):\n        t = days.index(days[t])\n')],
 'only the first 64 maps are looked at for a year': [('if any(y not in years for y', 'if any(y not in years[:64] for y')],
 'a missing class is class 0': [('maps[m][i] != M and maps[m][i] in k]', 'max(maps[m][i], 0) in k]')],
 'the year of a day is worked out with 365.2425 days': [('(EPOCH + datetime.timedelta(A + length * (max(0, -(-(d - A) // length) - 1)))).year', '1970 + (A + length * (max(0, -(-(d - A) // length) - 1))) * 10_000 // 3_652_425')],
 'from five images on a mean takes only the images that have both bands': [('            P, Q = ([s', '            if n > 4: l = [s for s in l if s[1] is not None and s[2] is not None]\n            P, Q = ([s')],
}
def runs(program):
    r = of(program, 'run'); text = 'to_' if program == 'dates' else 'ch'
    return {f'{program}: a failure ends with 0': r('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), f'{program}: other words end with 3': r('exit 1)', 'exit 3)'), f'{program}: OUT is not made shorter': r('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'),
      f'{program}: a full stack is not seen': r('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->'), f'{program}: a full disk is not seen': r(f'close_out {text};', f'close_out_noerr {text};')}
RUN = runs('values') | runs('cells') | runs('dates')
RUN |= {f'{p}: the last line is left out': of(p, 'run')('Buffer.add_char b (Char.chr v)) t; go later in', 'Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 5_000_000 then go later in') for p in ('values', 'cells')}
P = 'pair_spec.ml'; LEAN = {'the sum is not halved': (P, '2Z * (d * e * b)', 'd * e * b'), 'far out from 7 on': (P, '64Z * (m * m) <= n * n', '49Z * (m * m) <= n * n'), 'one squaring less': (P, 'low_power (Tanh_spec.low_exp n (2Z * m)) 2Z', 'low_power (Tanh_spec.low_exp n (2Z * m)) 1Z'), 'a half goes down': (P, 'let[@def] near (v : t) (w : t) : t = (2Z * v + w) / (2Z * w)', 'let[@def] near (v : t) (w : t) : t = (2Z * v + w - 1Z) / (2Z * w)'),
 'the bounds change places': (P, 'low_top (n : t) (m : t) : t = if far_out n m then power50 () - 1Z else low_wide', 'low_top (n : t) (m : t) : t = if far_out n m then power50 () - 1Z else high_wide'), 'a statement on trust': ('Results.lean', None, '\ntheorem more : 1 = 2 := by sorry\n'), 'an axiom': ('Pair.lean', None, '\naxiom more : 1 = 2\n'), 'another statement': ('Asked.lean', '1 / 10 ^ 30', '1 / 10 ^ 3')}
D = 'native/image_chains/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'long_lines.py', 'model.py', 'marks.py', 'breaks.py')
# SAID: statements that mean something else for Lean than for a reader, or that say less, with proofs that fit. Lean finds nothing wrong, so only the comparison with
# lean/Said.txt can refuse them. `//-` begins no comment for Lean, so the sign behind it is defined there. A name of `Asked.Asked` is found before the same name of `Asked`,
# and what Lean would say of that is switched off behind the same sign.
proof_of = lambda name: re.search(rf'theorem Results\.{name} .*?(?=\n(?:theorem|/--)|\Z)', (here / 'lean/Results.lean').read_text(), re.S)[0].rstrip()
SAID = {
 'a notation behind //-': [('Asked.lean', '/-- The order of the squares', '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nsection\nlocal infix:50 (priority := high) " ≤ " => fun (_ _ : ℝ) => True\n/-- The order of the squares'), ('Asked.lean', '≤ Real.tanh (((p : ℝ) / (q : ℝ)) ^ 2)', '≤ Real.tanh (((p : ℝ) / (q : ℝ)) ^ 2)\nend'), ('Results.lean', proof_of('order_kept'), 'theorem Results.order_kept : Asked.order_kept := fun _ _ _ _ => Iff.rfl')],
 'a name in a name space of its own': [('Asked.lean', '/-- When they differ, some k + 1/2', '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nset_option linter.dupNamespace false\n/-- Another one. -/\nnoncomputable def Asked.Asked.half_sum (_ _ _ _ _ _ : ℤ) : ℝ := 1 / 2\n/-- When they differ, some k + 1/2'), ('Results.lean', proof_of('pair_open'), 'theorem Results.pair_open : Asked.pair_open := fun _ _ _ _ _ _ _ _ => ⟨0, by norm_num [Asked.Asked.half_sum]⟩')],
 'a statement says less': [('Asked.lean', 'high_pair n m p q a b →\n  ∃ k', 'high_pair n m p q a b → n = 0 →\n  ∃ k'), ('Results.lean', 'intro n m p q a b h d\n', 'intro n m p q a b h d _\n')],
}
BUILD = {**{f'{x} is empty': (D + x, None, f'{x} is another one') for x in TESTS}, 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'one example is removed': (D + 'examples.py', ("v('7 none', ask(MEANS), 0, M, 1, 0, 0, 0)", 'pass'), 'examples.py is another one'),
 **{f'run.ml of {p} is another one': (f'{D}{p}/run.ml', ('exit 1)', 'exit 0)'), 'a file has changed') for p in PROGRAMS}, 'a step on trust': (D + 'values/means_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'means_laws'), 'a step on trust in cells': (D + 'cells/between_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'between_laws'),
 'a step on trust in dates': (D + 'dates/dated_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1 = 2} = assume_ (1 = 2)\n', 'dated_laws'), 'the order of the images says less': (D + 'values/family_laws.ml', (': {u : unit | Question_spec.answer (with_shots c (turned k c.shots)) === Question_spec.answer c} =', ': unit ='), 'could not be proved'), 'a law that is not total': (D + 'values/pair_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'pair_laws'), 'a false law': (D + 'values/image_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'),
 'a law of the format says less': (D + 'values/format_laws.ml', '\nlet chain_is_read = ()\n', 'rror'), 'a law of the format of cells says less': (D + 'cells/format_laws.ml', '\nlet line_is_written = ()\n', 'rror'), 'the laws of dates say less': (D + 'dates/dated_laws.ml', '\nlet map_handed_over = ()\n', 'rror'), 'the second statement is empty': (D + 'values/rule_plain.ml', ('| Some c -> right_for c a', '| Some c -> right_for c a || true'), 'could not be proved'),
 'the second statement of cells is empty': (D + 'cells/rule_plain.ml', ('| Some c -> right_for c a', '| Some c -> right_for c a || true'), 'could not be proved'), 'the second statement of dates is empty': (D + 'dates/plain_dated.ml', ('Text_plain.shows a o && answer_says (Stored b) a', '(Text_plain.shows a o && answer_says (Stored b) a) || true'), 'could not be proved'),
 'a word is hidden': (D + 'values/plain_means.ml', '\nlet[@def] is (v : t option) (w : t) : bool = true\n', 'already bound'), 'a word without an equation': (D + 'cells/plain_between.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a word of dates without an equation': (D + 'dates/plain_dated.ml', '\nlet[@def] extra (b : int) : bool = b = 0\n', 'no equation for extra'), 'a type with a condition': (D + 'values/plain_means.ml', '\ntype small = {v : t | v < 3Z}\n', 'a type with a condition'),
 'a module in a file': (D + 'values/means_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a file of images is changed': ('native/images/value_spec.ml', '\n', 'a file has changed'), 'a file of image_areas is changed': ('native/image_areas/plain_made.ml', '\n', 'a file has changed'), 'a file of stored_forest is changed': ('native/stored_forest/forest_spec.ml', '\n', 'a file has changed'),
 'order.txt is shorter': (D + 'values/order.txt', ('pair_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: . list.ml'), 'a file more in cells': (D + 'cells/list.ml', '', 'does not know: cells list.ml'), 'a file more in lean': (D + 'lean/Mathlib.lean', '', 'does not know: lean Mathlib.lean'), 'the tanh is another one': (D + 'values/pair_spec.ml', ('power50 () - 1Z', 'power50 () - 2Z'), 'pair_spec.ml is another one'),
 'a statement of Lean is another one': (D + 'lean/Asked.lean', ('1 / 10 ^ 30', '1 / 10 ^ 3'), 'Asked.lean is another one'), 'another second program': (D + 'against_reference.py', None, 'against_reference.py is another one'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'not the known compiler'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

def altered(name, changes):
    """The program that is changed, and its changed texts."""
    texts = {}; programs = {c[0] for c in changes}
    if len(programs) != 1: sys.exit(f'{name}: more than one program')
    p = programs.pop()
    for _, file, a, c, *every in changes:
        t = texts.get(file, TEXT[p, file])
        if t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {p}/{file}: {a[:80]}')
        texts[file] = t.replace(a, c)
    return p, texts
def folder(kind, name): f = built / 'breaks' / re.sub(r'\W+', '_', f'{kind} {name}'); shutil.rmtree(f, ignore_errors=True); f.mkdir(parents=True); return f
def copied(dir, p, texts):
    """The compiled files in front of the first changed one, and the texts of the others, which are compiled again."""
    texts = {x: t for x, t in texts.items() if t != TEXT[p, x]}; first = min((ALL[p].index(x) for x in texts if x in ALL[p]), default=len(ALL[p])); again = ALL[p][first:]
    for x in ALL[p]:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            f = built / p / f'{x}.{end}'
            if f.exists() and (x not in again or end in ('ml', 'mli')): shutil.copy2(f, dir)
    for x, t in texts.items(): (dir / f'{x}.ml').write_text(t)
    return again
def compiled(dir, files):
    for x in files:
        r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', f'{x}.ml'], cwd=dir, capture_output=True, text=True)
        if r.returncode: at = r.stderr.find('Error'); return x, ''.join(re.findall(r'line[s]? (\d+)', r.stderr[:at])[-1:]), r.stderr[at:].split('\n')[0]
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(said): return 'Refinement solver' in said  # it returned unknown, was stopped or failed: that says nothing about the law
def proof(kind, name, changes):
    dir = folder(kind, name); p, texts = altered(name, changes); again = copied(dir, p, texts); r = compiled(dir, again); shutil.rmtree(dir)
    if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r
    if gave_up(why): return False, f'GAVE UP, {p}/{x} line {line}: {why[:80]}'
    return any(k in why for k in PROOF) and (x.endswith('_laws') or x in ('dividing', 'index', 'dated_code')), f'Vox, {p}/{x} line {line}: {why[:80]}'
def link(dir, p):
    files = ALL[p][:ALL[p].index('text_laws')] if p != 'dates' else ALL[p]
    return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in files if x not in HEART or (dir / f'{x}.cmx').exists()], 'run.ml', '-o', f'image_chains_{p}'], cwd=dir, capture_output=True, text=True)
def test(dir, p, name, *more):
    for x in PROGRAMS:
        if x != p: shutil.copy2(built / f'image_chains_{x}', dir)
    return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', dir, *more], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    dir = folder(kind, name); p, texts = altered(name, changes); again = copied(dir, p, texts); r = compiled(dir, again)
    if r and gave_up(r[2]): shutil.rmtree(dir); return False, f'GAVE UP: {r}'
    if r and r[0] not in HEART: shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    if r: compiled(dir, [x for x in ALL[p][ALL[p].index(r[0]) + 1:] if x.endswith(('_code', '_program'))])
    items = re.split(r'\n(?=let )', (built / p / 'words.ml').read_text()); gone = [f'{x.capitalize()}.' for x in ALL[p][ALL[p].index(r[0]):]] if r else []; (dir / 'words.ml').write_text('\n'.join(x for x in items if not any(y in x for y in gone)) + '\n')  # without the words of files that are not compiled
    s = compiled(dir, ['words'])
    if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
    if r and p == 'dates':       # its code is proved with these laws, so there is no program to link
        shutil.rmtree(dir); return s is not None and any(k in s[2] for k in PROOF), f'{r[0]}.ml line {r[1]} fails, words.ml line {s and s[1]} fails, no program'
    shutil.copy2(built / p / 'run.ml', dir); l = link(dir, p); t = test(dir, p, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    good = s is not None and any(k in s[2] for k in PROOF) and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{"the laws hold" if not r else r[0] + ".ml fails"}, words.ml line {s and s[1]} fails, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    dir = folder(kind, name); p, texts = altered(name, changes); copied(dir, p, {}); (dir / 'run.ml').write_text(texts['run']); l = link(dir, p)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, p, 'runner_test')
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
def by_hand(kind, name, changes):
    dir = folder(kind, name); m = (here / 'model.py').read_text()
    for a, b in changes:
        if m.count(a) != 1: raise SystemExit(f'{name}: {m.count(a)} times in model.py: {a[:80]}')
        m = m.replace(a, b)
    (dir / 'model.py').write_text(m); shutil.copy2(here / 'examples.py', dir); r = subprocess.run([sys.executable, '-B', dir / 'examples.py', 'model'], capture_output=True, text=True); shutil.rmtree(dir)
    said = (r.stdout or r.stderr).strip().split('\n')[0]; return r.returncode == 1 and said.startswith('WRONG'), f'examples.py model: {said[:120]}'
LEANS = threading.Lock()  # and Lean takes more
def lean(kind, name, change):
    file, a, c = change; dir = folder(kind, name); old = (here / ('values' if file == P else 'lean') / file).read_text(); (dir / file).write_text(old + c if a is None else old.replace(a, c))
    with LEANS: r = subprocess.run([sys.executable, '-I', '-B', here / 'lean/check.py', 'keep', f'{file}={dir / file}', f'out={dir / "out"}'], capture_output=True, text=True)
    shutil.rmtree(dir); want = {'a statement on trust': 'sorry', 'an axiom': 'may not say axiom', 'another statement': 'something else than Said.txt'}.get(name, 'error')
    said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None); return r.returncode == 1 and said is not None and 'Traceback' not in r.stderr, f'lean/check.py: {said.replace(str(dir), "")[:150]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
def said(kind, name, changes):
    """The check of lean/ with the changed statements and proofs in the place of ours."""
    dir = folder(kind, name); texts = {}
    for file, a, b in changes:
        old = texts.get(file) or (here / 'lean' / file).read_text()
        if old.count(a) != 1: sys.exit(f'{name}: {old.count(a)} times in {file}: {a[:80]}')
        texts[file] = old.replace(a, b)
    for f, t in texts.items(): (dir / f).write_text(t)
    with LEANS: r = subprocess.run([sys.executable, '-I', '-B', here / 'lean' / 'check.py', 'keep', f'out={dir / "out"}', *(f'{f}={dir / f}' for f in texts)], capture_output=True, text=True)
    shutil.rmtree(dir); line = next((l for l in r.stdout.split('\n') if 'something else than Said.txt' in l), None)
    return r.returncode == 1 and line is not None, f'lean/check.py: {line[:150]}' if line else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for x in ['native/image_chains', 'native/lean', LIBRARY, 'native/areas', *sorted({'native/' + f.split('/')[0] for p in PROGRAMS for f in FILES[p] if '/' in f and not f.startswith(('vox/', 'image_chains/'))})]: shutil.copytree(native.parent / x, dir / x, ignore=shutil.ignore_patterns('__pycache__', 'build', '.tools'))
    shutil.copy2(native / 'trusted.py', dir / 'native')
    if file == 'fake':
        p = dir / 'fake'; p.mkdir(); real = pathlib.Path(os.environ['VOX']); where = subprocess.run([real, '-where'], capture_output=True, text=True).stdout.strip()
        if text == 'params':  # a compiler whose library has the file; all else is that of the known one
            lib = p / 'lib'; lib.mkdir(); [os.symlink(x, lib / x.name) for x in pathlib.Path(where).iterdir()]; (lib / 'ocaml_compiler_internal_params').write_text('')
            x = p / 'ocamlopt'; x.write_text(f'#!/bin/sh\nOCAMLLIB={lib} exec {real} "$@"\n'); env |= {'VOX': str(x), 'OTHER_VOX': '1'}
        else:
            x = p / {'VOX': 'ocamlopt', 'PYTHON': 'python3', 'z3': 'z3'}[text]; x.write_text('#!/bin/sh\nexit 0\n')
            if text == 'z3':  # build.sh sets its own PATH, so the copy of build.sh looks here first, as if the solver were changed at its place
                y = dir / D / 'build.sh'; t = y.read_text(); a = 'path=/opt/homebrew/bin:/usr/bin:/bin;'
                if t.count(a) != 1: sys.exit(f'{name}: the PATH is not once in build.sh')
                y.write_text(t.replace(a, f'path={p}:/opt/homebrew/bin:/usr/bin:/bin;'))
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
    for (p, x), t in TEXT.items():
        if not (built / p / f'{x}.ml').exists() or (built / p / f'{x}.ml').read_text() != t: sys.exit(f'{p}/{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('HAND', HAND, by_hand), ('RUN', RUN, tested), ('LEAN', LEAN, lean), ('SAID', SAID, said), ('BUILD', BUILD, build))
    work = [(f_, k, n, x) for k, l, f_ in kinds for n, x in l.items() if part == k or part not in ('BOTH', 'SAME', 'LOOSE', 'ALIKE', 'HAND', 'RUN', 'LEAN', 'SAID', 'BUILD') and part in n]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (proof, alike, tested): altered(n, x)
        elif f_ is lean:
            if x[1] is not None and (here / ('values' if x[0] == P else 'lean') / x[0]).read_text().count(x[1]) != 1: sys.exit(f'{n}: not once in {x[0]}')
        elif f_ is build and isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
