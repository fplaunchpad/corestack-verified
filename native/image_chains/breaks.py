"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement alike, or in the format, which both share. The laws of one answer hold, or a law of the files HEART fails.
words.ml of build.sh, which has the text of the second statement, has to fail in a proof, and examples.py has to find it.
RUN: in one of the run.ml, which are not proved. runner_test.py has to find it.
LEAN: in pair_spec.ml or in the proofs of lean/. lean/check.py has to refuse it. Mathlib has to be there: run lean/check.py keep first.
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
HEART = ('pair_laws', 'dated_laws')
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
BUILD = {**{f'{x} is empty': (D + x, None, f'{x} is another one') for x in TESTS}, 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'one example is removed': (D + 'examples.py', ("v('7 none', ask(MEANS), 0, M, 1, 0, 0, 0)", 'pass'), 'examples.py is another one'),
 **{f'run.ml of {p} is another one': (f'{D}{p}/run.ml', ('exit 1)', 'exit 0)'), 'a file has changed') for p in PROGRAMS}, 'a step on trust': (D + 'values/means_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'means_laws'), 'a step on trust in cells': (D + 'cells/between_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'between_laws'),
 'a step on trust in dates': (D + 'dates/dated_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1 = 2} = assume_ (1 = 2)\n', 'dated_laws'), 'a law that is not total': (D + 'values/pair_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'pair_laws'), 'a false law': (D + 'values/image_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'),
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
    return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in files], 'run.ml', '-o', f'image_chains_{p}'], cwd=dir, capture_output=True, text=True)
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
LEANS = threading.Lock()  # and Lean takes more
def lean(kind, name, change):
    file, a, c = change; dir = folder(kind, name); old = (here / ('values' if file == P else 'lean') / file).read_text(); (dir / file).write_text(old + c if a is None else old.replace(a, c))
    with LEANS: r = subprocess.run([sys.executable, '-I', '-B', here / 'lean/check.py', 'keep', f'{file}={dir / file}', f'out={dir / "out"}'], capture_output=True, text=True)
    shutil.rmtree(dir); want = {'a statement on trust': 'sorry', 'an axiom': 'may not say axiom', 'another statement': 'Asked.lean is another one'}.get(name, 'error')
    said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None); return r.returncode == 1 and said is not None and 'Traceback' not in r.stderr, f'lean/check.py: {said.replace(str(dir), "")[:150]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for x in ['native/image_chains', LIBRARY, 'native/areas', *sorted({'native/' + f.split('/')[0] for p in PROGRAMS for f in FILES[p] if '/' in f and not f.startswith(('vox/', 'image_chains/'))})]: shutil.copytree(native.parent / x, dir / x, ignore=shutil.ignore_patterns('__pycache__', 'build', '.tools'))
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
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('RUN', RUN, tested), ('LEAN', LEAN, lean), ('BUILD', BUILD, build))
    work = [(f_, k, n, x) for k, l, f_ in kinds for n, x in l.items() if part == k or part not in ('BOTH', 'SAME', 'LOOSE', 'ALIKE', 'RUN', 'LEAN', 'BUILD') and part in n]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (proof, alike, tested): altered(n, x)
        elif f_ is lean:
            if x[1] is not None and (here / ('values' if x[0] == P else 'lean') / x[0]).read_text().count(x[1]) != 1: sys.exit(f'{n}: not once in {x[0]}')
        elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
