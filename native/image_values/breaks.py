"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement, or in the format or the tanh, which both share. All laws of one answer hold, or a law of
heart_laws.ml fails. words.ml of build.sh, which has the text of the second statement, has to fail in a proof, and examples.py has to find it.
LEAN: in tanh_spec.ml or root_plain.ml, or in the statements and proofs of lean/. lean/check.py has to refuse it, for the reason that is named. These run
one after the other behind all others. Mathlib is unpacked for them and removed at the end, or kept when it was there.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/image_values'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CHECKED = [f for f in FILES if not f.startswith(('vox/', 'zones/'))]
SOURCE = {pathlib.Path(f).name: (native / f'{f}.ml' if '/' in f else here / f'{f}.ml') for f in CHECKED} | {'run': here / 'run.ml'}; TEXT = {m: f.read_text() for m, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
p, t, a, ce, pv, ro, ru, co, al, rl = map(of, ('pixel_spec', 'tanh_spec', 'asked_spec', 'cell_spec', 'plain_values', 'root_plain', 'rule_plain', 'common_plain', 'answer_laws', 'reading_laws')); run = of('run')
BOTH = {
 'a half goes down': ce('(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)'),
 'only 15 bits': p('Some (both v t.mask 16Z)', 'Some (both v t.mask 15Z)'), 'a bit of one is enough': p('v mod 2Z = 1Z && w mod 2Z = 1Z', 'v mod 2Z = 1Z || w mod 2Z = 1Z'), 'the bits in the other order': p('both (v / 2Z) (w / 2Z) (n - 1Z)', 'both (v / 2Z) w (n - 1Z)'), 'a missing test is clear': p('match part_of t with None -> true | Some _ -> some_missing r', 'match part_of t with None -> false | Some _ -> some_missing r'),
 'the last allowed number is left out': p('u = v || is_among v r', 'match r with [] -> false | _ :: _ -> u = v || is_among v r'), 'reasons 1 and 2 change places': p('then 1Z else if all_allowed l then 0Z else 2Z', 'then 2Z else if all_allowed l then 0Z else 1Z'), 'one test is enough': p('Some v -> is_among v t.allowed) && all_allowed r', 'Some v -> is_among v t.allowed) || all_allowed r'),
 'back is forth': p('if l.back then { top = l.d', 'if not l.back then { top = l.d'), 'back adds c': p('l.d * y.top - l.c * y.low', 'l.d * y.top + l.c * y.low'), 'the offset without its fraction': p('l.m * y.top + l.c * y.low', 'l.m * y.top + l.c'), 'the lines in the other order': p('through_all (through y k) r', 'through (through_all y r) k'), 'only the first line': p('k :: r -> through_all (through y k) r', 'k :: _ -> through y k'),
 'a value on the lower limit is out': p('n.lo * y.low <= y.top', 'n.lo * y.low < y.top'), 'a value on the upper limit is out': p('n.below_by <= n.hi * y.low', 'n.below_by < n.hi * y.low'), 'the limits are not divided': p('n.lo * y.low <= y.top * n.below_by', 'n.lo * y.low <= y.top'), 'the limits before the lines': p('if is_within y v.limits then Got y', 'if is_within { top = x; low = 1Z } v.limits then Got y'), 'outside the limits is missing': p('else Lost 4Z', 'else Lost 3Z'),
 'the scale upside down': p('else nearest (s.a * top) (s.b * low)', 'else nearest (s.b * top) (s.a * low)'), 'the sign of the lower number': p('nearest (s.a * (0Z - top)) (s.b * (0Z - low))', 'nearest (s.a * top) (s.b * (0Z - low))'), 'zero and none change places': p('if zeroed then Some 0Z else None', 'if zeroed then None else Some 0Z'), 'under it 0 has reason 0': p('why = 6Z }', 'why = 0Z }'),
 'p + q in place of p - q': p('p.top * q.low - q.top * p.low', 'p.top * q.low + q.top * p.low'), 'p and q without one unit': p('let[@def] together (p : fraction) (q : fraction) : t = p.top * q.low + q.top * p.low', 'let[@def] together (p : fraction) (q : fraction) : t = p.top + q.top'),
 'soil with 1 in place of 1/2': p('2Z * together p q + shared p q', 'together p q + shared p q'), 'soil without 3/2': p('quotient (3Z * apart p q)', 'quotient (2Z * apart p q)'), 'modified with 4': p('8Z * (apart p q', '4Z * (apart p q'), 'the other root': p('- root (s.a * s.a * u)', '+ root (s.a * s.a * u)'), 'a root too large': p('root_between s (-1Z) (s + 1Z)', 'root_between s (-1Z) (s + 1Z) + 1Z'), 'a root too small': p('root_between s (-1Z) (s + 1Z)', 'root_between s (-1Z) (s + 1Z) - 1Z'), 'modified without the half': p('s.a * doubled p q + s.b * shared p q', 's.a * doubled p q'), 'a root of 0 has reason 7': p('if u < 0Z then lost 7Z', 'if u <= 0Z then lost 7Z'),
 'kernel of p and q changed': p('Kernel -> kernel (apart p q) (together p q)', 'Kernel -> kernel (together p q) (apart p q)'), 'an open kernel is given': p('then given k else lost 8Z', 'then given k else given k'), 'an open kernel has reason 7': p('else lost 8Z', 'else lost 7Z'), 'soil and modified change places': p('| Soil -> quotient (3Z', '| Modified -> quotient (3Z') + p('| Modified -> modified p q s', '| Soil -> modified p q s'),
 'reason 4 before 3': p('if has_reason 3Z l then 3Z else if has_reason 4Z l then 4Z', 'if has_reason 4Z l then 4Z else if has_reason 3Z l then 3Z'), 'below 0 before the limits': p('if has_reason 4Z l then 4Z else if strict && has_negative l then 5Z', 'if strict && has_negative l then 5Z else if has_reason 4Z l then 4Z'), 'use is none': p('if strict && has_negative', 'if not strict && has_negative'), '0 is below 0': p('Got y -> y.top < 0Z', 'Got y -> y.top <= 0Z'), 'only q can be missing': p('[ { w = 1Z; of_band = i.p }; { w = 1Z; of_band = i.q } ]', '[ { w = 1Z; of_band = i.q } ]'), 'the tests are not looked at': p('let why = clear_reason tests in', 'let why = 0Z in'), 'a missing band of an index is 0': p('if has_reason 3Z l then 3Z else', ''),
 'a weight is left out': p('y.top * v.low + k.w * v.top * y.low', 'y.top * v.low + v.top * y.low'), 'the sum is not over the same': p('y.top * v.low + k.w', 'y.top + k.w'), 'plus is divided by the bands': p('added { top = s.plus; low = 1Z } s.bands', 'added { top = 0Z; low = 1Z } s.bands'), 'over is left out': p('(s.over_all * y.low)', '(y.low)'), 'a band with weight 0 may be missing': p('Lost n -> n = why | Got _ -> false', 'Lost n -> n = why && k.w <> 0Z | Got _ -> false'),
 'a scale of 0': p('in_ 1Z s.a 1_000_000_000Z', 'in_ 0Z s.a 1_000_000_000Z'), 'four lines': p('many_lines k.of_band.lines <= 3Z', 'many_lines k.of_band.lines <= 4Z'), 'five tests': p('many_tests tests <= 4Z', 'many_tests tests <= 5Z'), '17 allowed numbers': p('(many_numbers t.allowed) 16Z', '(many_numbers t.allowed) 17Z'), 'no allowed number': p('in_ 1Z (many_numbers', 'in_ 0Z (many_numbers'), 'a mask of 65,536': p('in_ 0Z t.mask 65_535Z', 'in_ 0Z t.mask 65_536Z'), 'an allowed number is not looked at': p(' && numbers_in t.allowed', ''),
 'lo above hi': p(' && n.lo <= n.hi', ''), 'c is not looked at': p(' && in_ (-1_000_000_000_000Z) k.c 1_000_000_000_000Z', ''), 'nine bands': p('(many_bands s.bands) 8Z', '(many_bands s.bands) 9Z'), 'no band': p('in_ 1Z (many_bands', 'in_ 0Z (many_bands'), 'line before value': p('if not (values_in l) then 13Z else if not (all_lines_in l) then 14Z', 'if not (all_lines_in l) then 14Z else if not (values_in l) then 13Z'), 'a refusal says more': p('if why <> 0Z then refuse why else', 'if why <> 0Z then Some why :: figures n else'), 'the parts are left out': p('Some (clear_reason t) :: parts t', 'Some (clear_reason t) :: []'),
}
SAME = {'the sum the other way round': p('let[@def] together (p : fraction) (q : fraction) : t = p.top * q.low + q.top * p.low', 'let[@def] together (p : fraction) (q : fraction) : t = q.top * p.low + p.top * q.low'), 'the number first': p('u = v || is_among v r', 'is_among v r || v = u'), 'the limit the other way round': p('y.top * n.below_by <= n.hi * y.low', 'n.hi * y.low >= y.top * n.below_by')}
LOOSE = {'the first of two refusals': co('if c.holds_ then c.code else first_reason rest', 'let r = first_reason rest in if c.holds_ && r = 0Z then c.code else r'), 'any refusal': co('alone a (first_reason reasons)', 'true'), 'an answer may begin with anything': co('else gives a 0Z 0Z && says', 'else says'),
 'a part of 17 bits': pv('r < 65_536Z && ', ''), 'a bit that is not there': pv('else not (odd r))', 'else true)'), 'fewer parts': pv('match l, r with [], [] -> true', 'match l, r with [], _ -> true'), 'the state is not said': pv(' && why = state l', ''), 'the reason of a value': pv('[ _; Some w; Some why ] -> why = 0Z && is_rounded', '[ _; Some w; Some _ ] -> is_rounded'), 'any rounding': pv('why = 0Z && is_rounded top low s w', 'why = 0Z'), 'the value of reason 6': pv('Some w -> zeroed && w = 0Z', 'Some w -> zeroed'), 'none with zero': pv('| None -> not zeroed)', '| None -> true)'), 'any reason for none': pv('Some why ] -> why = reason', 'Some _ ] -> true'),
 'a figure of an open kernel': pv('if first = last then says_value a first else says_none a 8Z', 'if first = last then says_value a first else true'), 'an open kernel for all': pv('if first = last then says_value a first else', 'if first = last then says_value a first || says_none a 8Z else'), 'any larger root': ro(' && not (up_to a b d g u (k + 1Z))', ''), 'any smaller root': ro('up_to a b d g u k && not', 'not'), 'a turn below 0': ro('0Z <= turn a b d g k && ', ''),
 'a missing band is free': pv('if some_no_value l then says_none a 3Z', 'if some_no_value l then true'), 'a line without a question is free': ru('None -> Plain.alone a 2Z', 'None -> true')}
ALIKE = {
 'a value on the lower limit is out': p('n.lo * y.low <= y.top', 'n.lo * y.low < y.top') + pv('above v * n.below_by < n.lo * under v', 'above v * n.below_by <= n.lo * under v'),
 'back is forth': p('if l.back then { top = l.d', 'if not l.back then { top = l.d') + pv('times (k : line) : t = if k.back then k.d else k.m', 'times (k : line) : t = if k.back then k.m else k.d') + pv('if k.back then 0Z - k.c else k.c', 'if k.back then k.c else 0Z - k.c') + pv('by (k : line) : t = if k.back then k.m else k.d', 'by (k : line) : t = if k.back then k.d else k.m'),
 'a value of 0 is below 0': p('Got y -> y.top < 0Z', 'Got y -> y.top <= 0Z') + pv('above k.of_band < 0Z', 'above k.of_band <= 0Z'), 'over is left out': p('(s.over_all * y.low)', '(1Z * y.low)') + pv('(s.over_all * sum_low s.bands)', '(1Z * sum_low s.bands)') + al('let low = s.over_all * sum_low s.bands in\n    more_than_0', 'let low = 1Z * sum_low s.bands in\n    more_than_0') + al('let low = s.over_all * sum_low s.bands in\n    unless_one', 'let low = 1Z * sum_low s.bands in\n    unless_one') + al('more_than_0 s.over_all', 'more_than_0 1Z') + al('(s.over_all * y.low)', '(1Z * y.low)'),
 'soil with 1 in place of 1/2': p('2Z * together p q + shared p q', '1Z * together p q + shared p q') + pv('2Z * plus_ p q + under p * under q', '1Z * plus_ p q + under p * under q') + al('(2Z * plus_ p q + under', '(1Z * plus_ p q + under') + al('low = 2Z * plus_ p q + under', 'low = 1Z * plus_ p q + under'), 'soil without 3/2': p('quotient (3Z * apart p q)', 'quotient (2Z * apart p q)') + pv('(3Z * less p q)', '(2Z * less p q)') + al('quotient_said (3Z * less p q)', 'quotient_said (2Z * less p q)') + al('rounded_same (3Z * less p q)', 'rounded_same (2Z * less p q)'), 'modified with 4': p('8Z * (apart p q', '4Z * (apart p q') + pv('8Z * (less p q', '4Z * (less p q'),
 'five tests': p('many_tests tests <= 4Z', 'many_tests tests <= 5Z') + pv('5Z <= many_tests tests', '6Z <= many_tests tests'), 'four lines': p('many_lines k.of_band.lines <= 3Z', 'many_lines k.of_band.lines <= 4Z') + pv('4Z <= many_lines', '5Z <= many_lines'), 'a value of 10^9 + 1': p('k.of_band.x 1_000_000_000Z', 'k.of_band.x 1_000_000_001Z') + pv('off (-1_000_000_000Z) v 1_000_000_000Z', 'off (-1_000_000_000Z) v 1_000_000_001Z') + al('k.of_band.x 1_000_000_000Z', 'k.of_band.x 1_000_000_001Z') + al('is_there (-1_000_000_000Z) v 1_000_000_000Z', 'is_there (-1_000_000_000Z) v 1_000_000_001Z'),
 'lo above hi': p(' && n.lo <= n.hi', '') + pv('n.hi < n.lo || ', ''), 'kinds 2 and 3 change places': a('Soil -> 2Z | Modified -> 3Z', 'Soil -> 3Z | Modified -> 2Z') + a('if v = 2Z then Some Soil else if v = 3Z then Some Modified', 'if v = 2Z then Some Modified else if v = 3Z then Some Soil'),
 'below 0 says none with 1': a('flag_word (not i.strict)', 'flag_word i.strict') + a('strict = not use; zeroed', 'strict = use; zeroed') + rl('flag_is (not i.strict)', 'flag_is i.strict'), 'the scale of a value is read the other way round': a('let[@def] put_scale (n : scale) (l : word list) : word list = Word (Some n.a) :: Word (Some n.b)', 'let[@def] put_scale (n : scale) (l : word list) : word list = Word (Some n.b) :: Word (Some n.a)') + a('Some (Value ({ a; b }', 'Some (Value ({ a = b; b = a }') + a('index_scale = { a; b }', 'index_scale = { a = b; b = a }') + a('sum_scale = { a; b }', 'sum_scale = { a = b; b = a }'),
 'tanh of half the square': t('/ (16Z * (m * m))\n', '/ (32Z * (m * m))\n'), 'only four squarings': t('1Z 60Z) 5Z\nlet[@def] high', '1Z 60Z) 4Z\nlet[@def] high') + t('+ 1Z) 1Z 60Z) 5Z', '+ 1Z) 1Z 60Z) 4Z'), 'tanh of 1 is 1': t('16Z * (m * m) <= n * n', 'm * m <= n * n'), 'a sum of 8 terms': t('low_sum (part n m) 1Z 60Z', 'low_sum (part n m) 1Z 8Z') + t('high_sum (part n m + 1Z) 1Z 60Z', 'high_sum (part n m + 1Z) 1Z 8Z'),
 'far off a tie goes up': t('(2Z * a + b - 1Z) / (2Z * b)', '(2Z * a + b) / (2Z * b)')}
# The texts of these two files with a mistake that no proof of Vox can see, then a statement or a proof that is not what it should be.
LEAN = {'the lower sum is rounded up': (t('u * low_sum u (j + 1Z) (n - 1Z) / (j * unit60 ())', 'u * low_sum u (j + 1Z) (n - 1Z) / (j * unit60 ()) + 1Z'), 'error'), 'the upper sum is rounded down': (t('/ (j * unit60 ()) + 1Z', '/ (j * unit60 ())'), 'error'), 'the upper square is rounded down': (t('h * h / unit60 () + 1Z', 'h * h / unit60 ()'), 'error'), 'far off from 3 on': (t('16Z * (m * m) <= n * n', '9Z * (m * m) <= n * n'), 'error'),
 'a sum of 20 terms': (t('low_sum (part n m) 1Z 60Z', 'low_sum (part n m) 1Z 20Z') + t('high_sum (part n m + 1Z) 1Z 60Z', 'high_sum (part n m + 1Z) 1Z 20Z'), 'error'), 'tanh of twice the square': (t('/ (16Z * (m * m))\n', '/ (8Z * (m * m))\n'), 'error'), 'units of 10^-20': (t('1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z', '100_000_000_000_000_000_000Z'), 'error'), 'far off a tie goes up': (t('(2Z * a + b - 1Z) / (2Z * b)', '(2Z * a + b) / (2Z * b)'), 'error'),
 'the root is above T': (ro('a * a * u <= turn', 'a * a * u < turn'), 'error'), 'the half is left out': (ro('(2Z * k - 1Z)', '(2Z * k)'), 'error'), 'a turn below 0': (ro('0Z <= turn a b d g k && ', ''), 'error'),
 'a statement on trust': ([('Results.lean', None, '\ntheorem more : 1 = 2 := by sorry\n')], 'sorry'), 'an axiom': ([('Tanh.lean', None, '\naxiom more : 1 = 2\n')], 'may not say axiom'), 'one statement is left out': ([('Asked.lean', 'def Asked.kernel_far :', 'def Asked.kernel_far_ :')], 'error'), '10^-40 for 10^-30': ([('Asked.lean', '1 / 10 ^ 30', '1 / 10 ^ 60')], 'error')}
RUN = {'the last line is left out': run('List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in', 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 50_000_000 then go later in'), 'a failure ends with 0': run('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': run('exit 1)', 'exit 3)'), 'OUT is opened first': run("      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in\n      let ch = open_out_bin out in", "      let ch = open_out_bin out in\n      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in"), 'returns are written': run('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_append ] 0o666 out'), 'a full stack is not seen': run('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->')}
D = 'native/image_values/'; EMPTY = {f'{x} is empty': (f'{D}{x}', None, f'{x} is another one') for x in ('examples.py', 'effects.py', 'runner_test.py', 'model.py', 'marks.py')}
BUILD = {**EMPTY, 'one example is removed': (D + 'examples.py', ("case('29 over', total([(1, 1)], over=0), WEIGHT)", 'pass'), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'run.ml, which is not proved, has changed'),
 'a step on trust': (D + 'bit_laws.ml', ('(b + 2Z * h) mod 2Z = b} = ()', '(b + 2Z * h) mod 2Z = b} = assume_ (1Z = 1Z)'), 'bit_laws'), 'a law that is not total': (D + 'heart_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'heart_laws'),
 'a false law': (D + 'heart_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'), 'a law of the format says less': (D + 'reading_laws.ml', '\nlet written_is_read = ()\n', 'rror'),
 'the law of missing bands says less': (D + 'heart_laws.ml', ('let[@def] is_asked (n : question) : bool = Common_plain.first_reason (checks_of n) = 0Z', 'let[@def] is_asked (n : question) : bool = Common_plain.first_reason (checks_of n) = 0Z && (match n with Pair _ -> false | _ -> true)'), 'could not be proved'), 'the second statement is empty': (D + 'rule_plain.ml', ('Plain_values.right_for n a', '(Plain_values.right_for n a || true)'), 'could not be proved'),
 'a word is hidden': (D + 'plain_values.ml', '\nlet[@def] odd (v : t) : bool = v = 1Z\n', 'already bound'), 'a name is hidden': (D + 'plain_values.ml', '\nlet (outside @ total) (v : t) : bool = v = 1Z\n', 'hides'), 'a word without an equation': (D + 'plain_values.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (D + 'plain_values.ml', '\ntype small = {v : t | v < 3Z}\n', 'a type with a condition'),
 'a file that is opened twice': (D + 'answer_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a class of OCaml': (D + 'answer_laws.ml', '\nclass x = object end\n', 'holds a module'), 'a file of images is changed': ('native/images/value_spec.ml', '\n', 'a file of another folder has changed'), 'a file of watershed_texts is changed': ('native/watershed_texts/plain.ml', '\n', 'a file of another folder has changed'),
 'the tanh is another one': (D + 'tanh_spec.ml', ('1Z 60Z) 5Z\nlet[@def] high', '1Z 60Z) 4Z\nlet[@def] high'), 'tanh_spec.ml is not the text that Lean checked'), 'a statement of Lean is another one': (D + 'lean/Asked.lean', ('1 / 10 ^ 30', '1 / 10 ^ 3'), 'lean/Asked.lean is not the text that Lean checked'), 'a file more in lean': (D + 'lean/Mathlib.lean', '', 'does not know: Mathlib.lean'),
 'order.txt is shorter': (D + 'order.txt', ('heart_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'trusted.py does not finish': ('native/trusted.py', None, 'did not finish'), 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'z3'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

def altered(name, changes):
    texts = {}
    for file, a, b in changes:
        t = texts.get(file, TEXT[file])
        if t.count(a) != 1: sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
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
PROOF = ('could not be proved', 'solver', 'decrease', 'ermination')
def proof(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled(dir, again); shutil.rmtree(dir)
    if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r; return any(p in why for p in PROOF) and x.endswith('_laws'), f'Vox, {x} line {line}: {why[:80]}'
def link(dir): return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')]], 'run.ml', '-o', 'image_values'], cwd=dir, capture_output=True, text=True)
def test(dir, name): return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', dir / 'image_values'], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again)
    if r and r[0] != 'heart_laws': shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    items = re.split(r'\n(?=let )', (built / 'words.ml').read_text()); (dir / 'words.ml').write_text('\n'.join(x for x in items if not r or 'Heart_laws.' not in x) + '\n')  # without the words of a file that is not compiled
    s = compiled(dir, ['words']); shutil.copy2(built / 'run.ml', dir); l = link(dir); t = test(dir, 'examples') if not l.returncode else l; shutil.rmtree(dir)
    good = s is not None and any(p in s[2] for p in PROOF) and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{"the laws hold" if not r else "heart_laws.ml fails"}, words.ml line {s and s[1]} fails, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    dir = folder(kind, name); copied(dir, {}); (dir / 'run.ml').write_text(altered(name, changes)['run']); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, 'runner_test')
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
def lean(kind, name, change):
    """The check of lean/ with the changed texts in the place of ours. Mathlib is there."""
    changes, want = change; dir = folder(kind, name); texts = {}
    for file, x, y in changes:
        if not file.endswith('.lean'): file, old = file + '.ml', texts.get(file + '.ml', TEXT.get(file))
        else: old = texts.get(file, (here / 'lean' / file).read_text())
        if x is not None and old.count(x) != 1: sys.exit(f'{name}: {old.count(x)} times in {file}: {x[:80]}')
        texts[file] = old + y if x is None else old.replace(x, y)
    for f, x in texts.items(): (dir / f).write_text(x)
    r = subprocess.run([sys.executable, '-I', '-B', here / 'lean/check.py', 'keep', f'out={dir / "work"}', *(f'{f}={dir / f}' for f in texts)], capture_output=True, text=True); shutil.rmtree(dir)
    said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None); return r.returncode == 1 and said is not None and 'Traceback' not in r.stderr, f'lean/check.py: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for d in ('native/image_values', 'native/images', 'native/watershed_texts', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'build'))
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
    return r.returncode != 0 and said is not None, f'build.sh: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
if __name__ == '__main__':
    for x in SOURCE:
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != TEXT[x]: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('RUN', RUN, tested), ('BUILD', BUILD, build), ('LEAN', LEAN, lean))
    work = [(f_, k, n, x) for k, d, f_ in kinds for n, x in d.items() if part in n or part == k]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ is lean: altered(n, [c for c in x[0] if not c[0].endswith('.lean')])
        elif f_ is not build: altered(n, x)
        elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    mathlib = native / 'build/image_values_lean/mathlib'; kept = (mathlib / 'done').exists()
    with ThreadPoolExecutor(2) as pool, ThreadPoolExecutor(1) as alone:
        side = [x for x in work if x[0] is not lean]; last = [x for x in work if x[0] is lean]; do = lambda x: x[0](*x[1:])
        for (_, k, n, _), (good, why) in ((x, y) for part_, pool_ in ((side, pool), (last, alone)) for x, y in zip(part_, pool_.map(do, part_))): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    if last and not kept: shutil.rmtree(mathlib, ignore_errors=True)
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
