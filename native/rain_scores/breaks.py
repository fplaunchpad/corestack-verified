"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement, or in the format, which both share, and most of them add a condition. All laws of one answer hold, or a law of the files HEART,
the laws for a reader, fails. words.ml of build.sh, which has the text of the second statement, has to fail in a proof. And examples.py has to find it. Where model.py is changed along, an
answer that is written by hand has to differ from that of model.py. For those of STATED the laws of all files hold, and the contract of build.sh has to be refused with a counterexample in
the statement of one of its laws, whose name is told. For the others this may be so.
LEAN: in bounds_spec.ml, curve_spec.ml or proved_spec.ml. lean/check.py has to refuse the proofs. One at a time, and only when Mathlib is unpacked: run lean/check.py keep first.
SAID: in the statements of lean/, with proofs that fit. lean/check.py has to say that Lean reads something else than lean/Said.txt.
COPY: the unpacked Mathlib is that for other imports. lean/check.py has to refuse it.
READ: in the statements or in a type or a word of one, so that they say less, or could. All proofs hold. marks.py or said.py has to refuse it with the words that are given.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once, or POOL of them. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false. Where the solver ended without an answer, no law has refused the
change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading, types
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/rain_scores'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CHECKED = [f for f in FILES if not f.startswith(('vox/', 'zones/'))]
SOURCE = {pathlib.Path(f).name: (native / f'{f}.ml' if '/' in f else here / f'{f}.ml') for f in CHECKED} | {'run': here / 'run.ml'}; TEXT = {m: f.read_text() for m, f in SOURCE.items()} | {'model': (here / 'model.py').read_text()}
def of(file): return lambda a, b: [(file, a, b)]
HEART = ('reader_laws', 'turned_laws')
g, ar, bo, pd, li, ask, pg, pa, pl, ru, qu, cu = map(of, ('gamma_spec', 'area_spec', 'bounds_spec', 'proved_spec', 'limits_spec', 'asking_spec', 'plain_gamma', 'plain_area', 'plain_limits', 'rule_plain', 'question_spec', 'curve_spec')); run, mo = of('run'), of('model')
# A law that has a number or a choice of the definition in its proof is changed along with it: every place where the text stands.
def law(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
BOTH = {
 'a missing past window is left out': g('if past_count l <> many r.past then 2Z else', ''), 'least is not looked at': g('if wet_count l < r.least_years then 3Z else', ''), 'least is above': g('wet_count l < r.least_years', 'wet_count l <= r.least_years'), 'dry years count for least': g('wet_count l < r.least_years', 'past_count l < r.least_years'),
 'years alike have an index': g('if wet_least l = most l then 4Z else 0Z', '0Z'), 'the reason of alike is 3': g('then 4Z else 0Z', 'then 3Z else 0Z'), 'a window that is missing has reason 2': g('None -> 1Z', 'None -> 2Z'), 'an open edge has reason 4': g('else 5Z);', 'else 4Z);'), 'an open edge has an index': g('sure = false }\n[@@', 'sure = true }\n[@@'),
 'the search takes the lower half': g('search a b x many wet lng k high else', 'search a b x many wet lng low k else'), 'the search ends at 5': g('(6Z * s.a + 1Z)', '(5Z * s.a + 1Z)'), 'the search begins at -5': g('(0Z - 6Z * s.a) (6Z', '(0Z - 5Z * s.a) (6Z'), 'a dry window has the height of 1': g('x <= 0Z then 0Z else ln_gamma', 'x <= 1Z then 0Z else ln_gamma'), 'the shape is not looked at': g('if 0Z < x && not (has_shape gap (wet_count l)) then', 'if false then'),
 'the mean over all years': g('ln_gamma (x * wet_count l) (wet_total l)', 'ln_gamma (x * past_count l) (wet_total l)'), 'the numbers of years change places': g('Some a.years; Some a.wet_years_', 'Some a.wet_years_; Some a.years'),
 'a cell with reason 5 is left out': ar('if has_open l then 3Z else', ''), 'short is always any': ar('else if q.all_needed && some_without l then 2Z', ''), 'no cell has reason 2': ar('if k = 0Z then 1Z', 'if k = 0Z then 2Z'), 'the weights are not used': ar('Some v -> w * v', 'Some v -> v'), 'all weights are behind it': ar('(match m.mark with Some _ -> w | None -> 0Z) + behind', 'w + behind'), 'the mean without b': ar('(q.fine * k * s.b)', '(q.fine * k)'), 'the reasons in front of the scores': ar('m.mark :: Some m.why ::', 'Some m.why :: m.mark ::'),
 'fine 1,001': li('q.fine <= 1_000Z', 'q.fine <= 1_001Z'), 'fine before the others': li('let why = Range_spec.rain_refusal q.each in if why <> 0Z then why else if 1Z <= q.fine && q.fine <= 1_000Z then 0Z else 19Z', 'if 1Z <= q.fine && q.fine <= 1_000Z then Range_spec.rain_refusal q.each else 19Z'), 'fine 0': li('1Z <= q.fine', '0Z <= q.fine'), 'a refusal is not told': qu('if why <> 0Z then Cell_spec.refuse why else Some 0Z', 'if why = 19Z then Cell_spec.refuse why else Some 0Z'), 'no question has 3': qu('None -> Cell_spec.refuse 2Z', 'None -> Cell_spec.refuse 3Z'),
 'spread changes the score': g('mark = (if f.sure then Some f.index_', 'mark = (if f.sure then Some (if r.one_less then f.index_ + 1Z else f.index_)'), 'an index above 300 is 300': g('mark = (if f.sure then Some f.index_', 'mark = (if f.sure then Some (if 300Z < f.index_ then 300Z else f.index_)'), '199 past years have reason 2': g('y = reason_first r x l in', 'y = (if many r.past = 199Z then 2Z else reason_first r x l) in'),
}
SAME = {'the two counts of the reasons': g('wet_count l < r.least_years', 'wet_count l + 1Z <= r.least_years'), 'the points in another order': ar('Some v -> w * v', 'Some v -> v * w'), 'two conditions change places': pg('known = known_years r r.past && wet_ = wet_years r r.past', 'wet_ = wet_years r r.past && known = known_years r r.past')}
LOOSE = {
 'any reason of a score': pg('Some k -> why = 0Z &&', 'Some k ->'), 'any score': pg('why = 0Z && Bounds_spec.is_answer r.rain_scale.a r.rain_scale.b (rain_in_all r r.season) (past_rains r r.past) k 0Z', 'why = 0Z && k = k'), 'reason 5 at all times': pg(' && Bounds_spec.is_answer r.rain_scale.a r.rain_scale.b (rain_in_all r r.season) (past_rains r r.past) 0Z 5Z', ''), 'a score beside a reason': pg(' && (match k with Some _ -> false | None -> true)', ''), 'any first reason': pg('why = y &&', '1Z <= why &&'),
 'the years are not said': pg('known = known_years r r.past && ', ''), 'the wet years are not said': pg(' && wet_ = wet_years r r.past', ''), 'a cell more or less with any values': pa('  | _ -> false\n(* The sum of', '  | _ -> true\n(* The sum of'),
 'the cells are not said': pa('cells_told q q.each.days cells 0Z l &&', 'true &&'), 'the weight is not said': pa('k = weight_told cells l\n', 'true\n'), 'any mean': pa(' && is_nearest (weighed_scores cells l * s.a) (k * q.fine * s.b) m', ''), 'a mean with an open cell': pa('not (undecided_in l) && ', ''), 'a mean without weight': pa('1Z <= k && ', ''), 'a mean that short forbids': pa(' && not (q.all_needed && lacking_in l)', ''), 'any reason of no mean': pa('if undecided_in l then why = 3Z else if k = 0Z then why = 1Z else q.all_needed && lacking_in l && why = 2Z', '1Z <= why'), 'short is not needed for 2': pa('else q.all_needed && lacking_in l && why = 2Z', 'else lacking_in l && why = 2Z'),
 'fine is not refused': pl('Plain_range.off 1Z q.Asked_spec.fine 1_000Z', 'false'), 'no question has any answer': ru('None -> Plain.alone a 2Z', 'None -> true'), 'an area has any answer': ru('Area q -> Plain_area.says_area q a', 'Area q -> true')}
# Changes of an area that are made in the laws of the second statement too, so that only a law for a reader or an answer by hand is left. [with_] is what each cell gets in its question.
def cell_with(with_): return (ar('marked_of (Cells_spec.alone_with q p.Cells_spec.first_cell)', f'marked_of {{ (Cells_spec.alone_with q p.Cells_spec.first_cell) with {with_} }}') + pa('is_told (Plain_cells.cell_asked q days i) k why', f'is_told {{ (Plain_cells.cell_asked q days i) with {with_} }} k why')
  + law('area_laws', ('{u : unit | is_measured (cell_asked q days i)} =\n  let r = cell_asked q days i in', f'{{u : unit | is_measured {{ (cell_asked q days i) with {with_} }}}} =\n  let r = {{ (cell_asked q days i) with {with_} }} in is_sound_rain_def (cell_asked q days i); is_sound_rain_def r;'), ('off_def 1Z q.fine 1_000_000_000Z', 'off_def 1Z q.fine 1_000_000_000Z; off_def 1Z 200Z 1_000_000_000Z'), ('let r = cell_asked q days 0Z in\n', f'let r = {{ (cell_asked q days 0Z) with {with_} }} in\n'))
  + law('turned_laws', ('let r = Cells_spec.alone_with q f in in_order_def places r;', f'let r = {{ (Cells_spec.alone_with q f) with {with_} }} in arranged_amount places q.each.past; Range_laws.amount_is q.each.past; Range_laws.amount_is (arranged places q.each.past); in_order_def places r;'))
  + law('one_laws', ('told_one lean (Plain_cells.cell_asked q days i) k', f'told_one lean {{ (Plain_cells.cell_asked q days i) with {with_} }} k')))
MIDDLE = '1_000Z < w && w < 100_000_000Z'; HELD = '(if 1_000_000Z < w then 1_000_000Z else w)'
CELLS = {
 'an area has reason 3 for a missing cell when fine is above 100': ar('if has_open l then 3Z', 'if has_open l || (100Z < q.fine && some_without l) then 3Z') + pa('not (undecided_in l) && 1Z <= k', 'not (undecided_in l) && not (100Z < q.fine && lacking_in l) && 1Z <= k') + pa('None -> if undecided_in l then', 'None -> if undecided_in l || (100Z < q.fine && lacking_in l) then') + mo('why = 3 if 5 in reasons else', 'why = 3 if 5 in reasons or fine > 100 and any(reasons) else'),
 'a cell needs half of its years wet': cell_with('least_years = (if 2Z * q.each.least_years < many q.each.past then (many q.each.past + 1Z) / 2Z else q.each.least_years)') + mo('cells = [score(now, past, least, [1]', 'cells = [score(now, past, max(least, (len(past) + 1) // 2), [1]'),
 'a cell of a middle weight has no score': ar('[] -> [] | _ :: c ->', '[] -> [] | w :: c ->') + ar('let m = marked_of (Cells_spec.alone_with q p.Cells_spec.first_cell) in', f'let m = if {MIDDLE} then {{ mark = None; why = 1Z; years = 0Z; wet_years_ = 0Z }} else marked_of (Cells_spec.alone_with q p.Cells_spec.first_cell) in')
  + pa('| _ :: c, k :: Some why :: r -> is_told (Plain_cells.cell_asked q days i) k why &&', f'| w :: c, k :: Some why :: r -> (if {MIDDLE} then why = 1Z && (match k with Some _ -> false | None -> true) else is_told (Plain_cells.cell_asked q days i) k why) &&')
  + law('one_laws', ('| _ :: c, k :: Some why :: r, n :: Some how :: s -> Area_laws.cell_measured q days i; told_one lean (Plain_cells.cell_asked q days i) k why n how;', f'| w :: c, k :: Some why :: r, n :: Some how :: s -> Area_laws.cell_measured q days i; (if {MIDDLE} then () else told_one lean (Plain_cells.cell_asked q days i) k why n how);')) + mo('fine, 1)[:2] for i in range(len(weights))]', 'fine, 1)[:2] if not 1000 < weights[i] < 10 ** 8 else [None, 1] for i in range(len(weights))]'),
 'a weight counts at most a million in the mean': ar('Some v -> w * v', f'Some v -> {HELD} * v') + ar('let[@def] rec has_open', f'let[@def] rec held (cells : t list) (l : marked list) : t = match cells, l with w :: c, m :: r -> (match m.mark with Some _ -> {HELD} | None -> 0Z) + held c r | _ -> 0Z\nlet[@def] rec has_open') + ar('(q.fine * k * s.b)', '(q.fine * held q.each.cells l * s.b)')
  + pa('Some k -> k * w', f'Some k -> k * {HELD}') + pa('(* Some cell has the reason 5', f'let[@def] rec weight_held (cells : t list) (l : t option list) : t = match cells, l with w :: c, k :: _ :: r -> weight_held c r + (match k with Some _ -> {HELD} | None -> 0Z) | _ -> 0Z\n(* Some cell has the reason 5') + pa('(k * q.fine * s.b) m', '(weight_held cells l * q.fine * s.b) m')
  + law('area_laws', ('behind cells m = weight_told cells l &&', 'behind cells m = weight_told cells l && held cells m = weight_held cells l &&'), ('behind_def cells m; weighed', 'behind_def cells m; held_def cells m; weight_held_def cells l; weighed'), ('{u : unit | 0Z <= weight_told cells l} =\n  bad_weight_def cells; weight_told_def cells l;', '{u : unit | 0Z <= weight_told cells l && 0Z <= weight_held cells l && (weight_told cells l = 0Z) === (weight_held cells l = 0Z)} =\n  bad_weight_def cells; weight_told_def cells l; weight_held_def cells l;'),
    ('Score_laws.product_up q.fine k; Score_laws.product_up (q.fine * k) s.b;', 'let k = held cells m in Score_laws.product_up q.fine k; Score_laws.product_up (q.fine * k) s.b;')) + law('one_laws', ('Score_laws.product_up k q.fine; Score_laws.product_up (k * q.fine) s.b;', 'Area_laws.weight_up q.each.cells l; let k = weight_held q.each.cells l in Score_laws.product_up k q.fine; Score_laws.product_up (k * q.fine) s.b;'))
  + mo('nearest(F(sum(w * t for w, t in known) * a, fine * k * b))', 'nearest(F(sum(min(w, 10 ** 6) * t for w, t in known) * a, fine * sum(min(w, 10 ** 6) for w, _ in known) * b))'),
 'a cell is rounded to a 200th at most': cell_with('rain_scale = { a = (if 200Z < q.fine && q.fine < 1_000Z then 200Z else q.fine); b = 1Z }') + mo('d, l in table.items()}, fine, 1)[:2]', 'd, l in table.items()}, 200 if 200 < fine < 1000 else fine, 1)[:2]'),
 'a cell needs 5 wet years of more than 10': cell_with('least_years = (if q.each.least_years < 5Z && 10Z < many q.each.past then 5Z else q.each.least_years)') + mo('cells = [score(now, past, least, [1]', 'cells = [score(now, past, max(least, 5) if len(past) > 10 else least, [1]'),
 'a cell with years alike is no lack': ar('m.why <> 0Z || some_without r', '(m.why <> 0Z && m.why <> 4Z) || some_without r') + pa('k :: _ :: r -> lacking_in r || (match k with Some _ -> false | None -> true)', 'k :: why :: r -> lacking_in r || (match k, why with Some _, _ -> false | None, Some y -> y <> 4Z | None, None -> true)') + mo('2 if flags[0] and any(reasons)', '2 if flags[0] and any(w not in (0, 4) for w in reasons)'),
 'a score of a cell counts from -300 on': ar('Some v -> w * v', 'Some v -> w * (if v < -300Z then -300Z else v)') + pa('Some k -> k * w', 'Some k -> (if k < -300Z then -300Z else k) * w') + mo('F(sum(w * t for w, t in known)', 'F(sum(w * max(t, -300) for w, t in known)'),
 'a mean of less than a tenth of the weight is none': ar('let[@def] area_reason (q', 'let[@def] rec all_of (l : t list) : t = match l with [] -> 0Z | w :: r -> w + all_of r\nlet[@def] area_reason (q') + ar('else if k = 0Z then 1Z', 'else if k = 0Z || 10Z * k < all_of q.each.cells then 1Z')
  + pa('1Z <= k && not', '1Z <= k && not (10Z * k < Area_spec.all_of cells) && not') + pa('else if k = 0Z then', 'else if k = 0Z || 10Z * k < Area_spec.all_of cells then') + mo('1 if k == 0', '1 if k == 0 or 10 * k < sum(weights)'),
}
# What the laws in the contract of build.sh stand against: which questions are refused, the two numbers of years, the question about one cell, and what a total is. The laws of all other files are changed along
# where they need it, and hold. A statement of the contract has to fail with a counterexample.
rs, cs, prn, pr, pc, rl = map(of, ('range_spec', 'cells_spec', 'plain_rain', 'plain_range', 'plain_cells', 'rain_spec'))
SHORTER = '(if 7Z < w.behind - w.from then { w with behind = w.behind - 1Z } else w)'; TEN = '(if q.each.least_years < 10Z then 10Z else q.each.least_years)'
ALL_OF = 'let[@def] rec all_of (l : t list) : t = match l with [] -> 0Z | w :: r -> w + all_of r\n'
STATED = {
 'no known year beside reason 1': g('years = past_count l;', 'years = (if y = 1Z then 0Z else past_count l);') + pg('known = known_years r r.past &&', 'known = (if reason_known r = 1Z then 0Z else known_years r r.past) &&') + law('gamma_laws', ('m.years = known_years r r.past', 'm.years = (if reason_known r = 1Z then 0Z else known_years r r.past)')) + mo('return [None, why, *numbers]', 'return [None, why, 0 if why == 1 else numbers[0], numbers[1]]'),
 'at most 30 wet years are told': g('wet_years_ = wet_count l }', 'wet_years_ = (if 30Z < wet_count l then 30Z else wet_count l) }') + pg('wet_ = wet_years r r.past |', 'wet_ = (if 30Z < wet_years r r.past then 30Z else wet_years r r.past) |') + law('gamma_laws', ('m.wet_years_ = wet_years r r.past', 'm.wet_years_ = (if 30Z < wet_years r r.past then 30Z else wet_years r r.past)')) + mo('numbers = [len(known), len(wet)]', 'numbers = [len(known), min(len(wet), 30)]'),
 'all past windows are told as known': g('years = past_count l;', 'years = many r.past;') + pg('known = known_years r r.past &&', 'known = Plain_range.amount_of r.past &&') + law('gamma_laws', ('m.years = known_years r r.past', 'm.years = amount_of r.past'), ('let m = marked_of r in marked_of_def r;', 'let m = marked_of r in marked_of_def r; amount_is r.past;')) + mo('numbers = [len(known), len(wet)]', 'numbers = [len(p), len(wet)]'),
 'the last day of more than seven is left out': rl('total_from w r.cells r.days 0Z 0Z', f'(let w = {SHORTER} in total_from w r.cells r.days 0Z 0Z)') + prn('bool = some_lost w.from w.behind r.cells r.days', f'bool = let w = {SHORTER} in some_lost w.from w.behind r.cells r.days') + prn('t = all_fallen w.from w.behind r.cells r.days', f't = let w = {SHORTER} in all_fallen w.from w.behind r.cells r.days')
  + law('rain_laws', ('rain_in_all_def r w; total_is w', f'rain_in_all_def r w; let w = {SHORTER} in total_is w')) + law('gamma_laws', ('rain_in_all_def r w; days_in_all', f'rain_in_all_def r w; let w = {SHORTER} in days_in_all')) + law('reader_laws', ('all_fallen_times c w.from', f'let w = {SHORTER} in all_fallen_times c w.from'), ('all_fallen_times c r.season.from r.season.behind r.cells r.days', f'(let w = r.season in let w = {SHORTER} in all_fallen_times c w.from w.behind r.cells r.days)')) + mo('for d in range(*w):', 'for d in range(w[0], w[1] - (w[1] - w[0] > 7)):'),
 'a weight counts at most a million in a total': rl('(sum + w * v) c r', f'(sum + {HELD} * v) c r') + prn('Some v -> v * w |', f'Some v -> v * {HELD} |') + law('rain_laws', ('day_is (s + w * v)', f'day_is (s + {HELD} * v)')) + mo('sum(v * u for v, u in', 'sum(min(v, 10 ** 6) * u for v, u in'),
 'missing rain counts as none': rl('day_total (sum + w * v) c r | None -> None)', 'day_total (sum + w * v) c r | None -> day_total sum c r)') + prn('some_unknown c r || (match v with None -> true | Some _ -> false)', 'some_unknown c r') + law('rain_laws', ('day_is (s + w * v) c r | None -> ()', 'day_is (s + w * v) c r | None -> day_is s c r')) + mo('if d not in days or None in days[d]: return None', 'if d not in days: return None') + mo('sum(v * u for v, u in', 'sum(v * (u or 0) for v, u in'),
 'a cell needs 10 wet years': cs('{ q.each with rain_scale', f'{{ q.each with least_years = {TEN}; rain_scale') + pc('{ least_years = q.each.least_years;', f'{{ least_years = {TEN};') + law('reader_laws', ('amount_of_def [ 1Z ];', 'off_def 2Z q.each.least_years 200Z; off_def 2Z r.least_years 200Z; amount_of_def [ 1Z ];')) + mo('cells = [score(now, past, least, [1]', 'cells = [score(now, past, max(least, 10), [1]'),
 'the cells are always in hundredths': cs('rain_scale = { a = q.fine; b = 1Z }', 'rain_scale = { a = 100Z; b = 1Z }') + pc('rain_scale = { a = q.fine; b = 1Z }', 'rain_scale = { a = 100Z; b = 1Z }') + law('area_laws', ('off_def 1Z q.fine 1_000_000_000Z', 'off_def 1Z 100Z 1_000_000_000Z')) + law('reader_laws', ('off_def 1Z q.fine 1_000_000_000Z', 'off_def 1Z 100Z 1_000_000_000Z')) + mo('d, l in table.items()}, fine, 1)[:2]', 'd, l in table.items()}, 100, 1)[:2]'),
 'least above the number of past windows is refused': rs('in_ 2Z r.least_years 200Z', 'in_ 2Z r.least_years 200Z && r.least_years <= many r.past') + pr('off 2Z r.least_years 200Z', 'off 2Z r.least_years 200Z || amount_of r.past < r.least_years') + mo('if out(2, least, 200)', 'if out(2, least, 200) or least >= len(windows)'),
 'least up to 250 is taken': rs('in_ 2Z r.least_years 200Z', 'in_ 2Z r.least_years 250Z') + pr('off 2Z r.least_years 200Z', 'off 2Z r.least_years 250Z') + law('range_laws', ('2Z r.least_years 200Z', '2Z r.least_years 250Z')) + mo('if out(2, least, 200)', 'if out(2, least, 250)'),
 'fine out of range has the name Least': li('then 0Z else 19Z', 'then 0Z else 18Z') + pl('code = 19Z', 'code = 18Z') + law('limits_laws', ('code = 19Z', 'code = 18Z')) + mo('a > 1000 * b or out(1, fine, 1000) else 0', 'a > 1000 * b else LEAST if out(1, fine, 1000) else 0'),
 'no day is refused as Size': rs('many r.days <= 84_005Z', 'in_ 1Z (many r.days) 84_005Z') + pr('84_006Z <= amount_of r.days', 'off 1Z (amount_of r.days) 84_005Z') + law('range_laws', ('is_there 1Z (many r.past) 200Z; window_is', 'is_there 1Z (many r.past) 200Z; is_there 1Z (many r.days) 84_005Z; window_is')) + mo('len(days) > 84_005', 'out(1, len(days), 84_005)'),
 'a score of several cells is refused': li('Score r -> Range_spec.rain_refusal r', 'Score r -> if 1Z < many r.cells then 11Z else Range_spec.rain_refusal r') + pl('Score r -> Plain_range.rain_checks r', 'Score r -> { code = 11Z; holds_ = 1Z < Plain_range.amount_of r.Asked_spec.cells } :: Plain_range.rain_checks r')
  + law('limits_laws', ('Score r -> rain_refused r;', 'Score r -> amount_is r.cells; first_reason_def (checks_for n); rain_refused r;')) + law('reader_laws', ('amount_of_def [ 1Z ];', 'Common_plain.first_reason_def (Plain_limits.checks_for (Score r)); amount_of_def [ 1Z ];')) + law('turned_laws', ('Score r -> let q = in_order places r in rain_refused_same', 'Score r -> let q = in_order places r in in_order_def places r; rain_refused_same')) + mo('no = refused(least, a, b, *read, fine)', 'no = refused(least, a, b, *read, fine) if kind == 5 or len(weights) == 1 else SIZE'),
 'weights of more than 10^9 in all are refused': rs('let[@def] scale_in', ALL_OF + 'let[@def] scale_in') + rs('if not (weights_in r.cells) then', 'if not (weights_in r.cells && all_of r.cells <= 1_000_000_000Z) then') + pr('holds_ = bad_weight r.cells', 'holds_ = bad_weight r.cells || 1_000_000_000Z < Range_spec.all_of r.cells')
  + law('reader_laws', ('amount_of_def [ 1Z ];', 'Range_spec.all_of_def [ 1Z ]; Range_spec.all_of_def []; bad_weight_def [ 1Z ]; bad_weight_def []; amount_of_def [ 1Z ];')) + mo('for w in weights): return WEIGHT', 'for w in weights) or sum(weights) > 10 ** 9: return WEIGHT'),
}
ALIKE = {
 # Conditions that the rule does not have. Each stands in both statements, so that one answer is right all the same.
 'fewer than one wet year in ten have no score': g('wet_count l < r.least_years', 'wet_count l < r.least_years || 10Z * wet_count l < past_count l') + pg('wet_years r r.past < r.least_years', 'wet_years r r.past < r.least_years || 10Z * wet_years r r.past < known_years r r.past') + mo('(3, len(wet) < least)', '(3, len(wet) < least or 10 * len(wet) < len(known))'),
 'more than 100 past years are refused a score': g('wet_count l < r.least_years', 'wet_count l < r.least_years || 100Z < past_count l') + pg('wet_years r r.past < r.least_years', 'wet_years r r.past < r.least_years || 100Z < known_years r r.past') + mo('(3, len(wet) < least)', '(3, len(wet) < least or 100 < len(known))'),
 'a window far above all years has no score': g('wet_least l = most l', 'wet_least l = most l || (match x with Some x -> 3Z * most l < x | None -> false)') + pg('wet_alike r r.past then', 'wet_alike r r.past || 3Z * Bounds_spec.most (past_rains r r.past) < rain_in_all r r.season then') + mo('(4, len(set(wet)) == 1)', '(4, len(set(wet)) == 1 or None not in (x, *p) and x > 3 * max(p))'),
 'a dry window has no score': g('wet_least l = most l', 'wet_least l = most l || (match x with Some x -> x = 0Z | None -> false)') + pg('wet_alike r r.past then', 'wet_alike r r.past || rain_in_all r r.season = 0Z then') + mo('(4, len(set(wet)) == 1)', '(4, len(set(wet)) == 1 or x == 0)'),
 'a score of a cell counts at most 100': ar('Some v -> w * v', 'Some v -> w * (if 100Z < v then 100Z else v)') + pa('Some k -> k * w', 'Some k -> (if 100Z < k then 100Z else k) * w') + mo('F(sum(w * t for w, t in known)', 'F(sum(w * min(t, 100) for w, t in known)'),
 'a weight above 9 has none behind it': ar('Some _ -> w | None -> 0Z) + behind', 'Some _ -> (if 9Z < w then 9Z else w) | None -> 0Z) + behind') + pa('Some _ -> w | None', 'Some _ -> (if 9Z < w then 9Z else w) | None') + mo('k = sum(w for w, _ in known)', 'k = sum(min(w, 9) for w, _ in known)'),
 'many cells need all scores': ar('q.all_needed && some_without l', '(q.all_needed || 30Z < many q.each.cells) && some_without l') + pa('not (q.all_needed && lacking_in l)', 'not ((q.all_needed || 30Z < many q.each.cells) && lacking_in l)') + pa('else q.all_needed && lacking_in l', 'else (q.all_needed || 30Z < many q.each.cells) && lacking_in l') + mo('2 if flags[0] and any', '2 if (flags[0] or len(cells) > 30) and any'),
 'an area of one cell has no mean': ar('else if k = 0Z then 1Z', 'else if k = 0Z || many q.each.cells = 1Z then 1Z') + pa('why = 0Z && not (undecided_in l) && 1Z <= k', 'why = 0Z && not (undecided_in l) && 1Z <= k && many q.each.cells <> 1Z') + pa('else if k = 0Z then', 'else if k = 0Z || many q.each.cells = 1Z then') + mo('1 if k == 0', '1 if k == 0 or len(cells) == 1'),
 'fine above 100 is refused': li('q.fine <= 1_000Z', 'q.fine <= 100Z') + pl('q.Asked_spec.fine 1_000Z', 'q.Asked_spec.fine 100Z') + law('limits_laws', ('off 1Z q.fine 1_000Z', 'off 1Z q.fine 100Z'), ('off_def 1Z q.fine 1_000Z', 'off_def 1Z q.fine 100Z')) + mo('out(1, fine, 1000)', 'out(1, fine, 100)'),
 # The same for one cell of an area, which is another question then than it would be alone.
 **CELLS, **STATED,
 # Other readings of the rule.
 'reason 3 before 2': g('if past_count l <> many r.past then 2Z else if wet_count l < r.least_years then 3Z', 'if wet_count l < r.least_years then 3Z else if past_count l <> many r.past then 2Z') + pg('if unknown_past r r.past then 2Z else if wet_years r r.past < r.least_years then 3Z', 'if wet_years r r.past < r.least_years then 3Z else if unknown_past r r.past then 2Z') + mo('(2, None in p), (3, len(wet) < least)', '(3, len(wet) < least), (2, None in p)'),
 'dry years count for least': g('wet_count l < r.least_years', 'past_count l < r.least_years || wet_count l < 2Z') + pg('wet_years r r.past < r.least_years', 'known_years r r.past < r.least_years || wet_years r r.past < 2Z') + mo('(3, len(wet) < least)', '(3, len(known) < least or len(wet) < 2)'),
 'an open cell is only one less': ar('m.why = 5Z || has_open r', 'false && has_open r') + pa('undecided_in r || why = 5Z', 'undecided_in r && false') + mo('3 if 5 in reasons else', ''),
 'no weight before open': ar('if has_open l then 3Z else if k = 0Z then 1Z', 'if k = 0Z then 1Z else if has_open l then 3Z') + pa('if undecided_in l then why = 3Z else if k = 0Z then why = 1Z', 'if k = 0Z then why = 1Z else if undecided_in l then why = 3Z') + mo('3 if 5 in reasons else 1 if k == 0', '1 if k == 0 else 3 if 5 in reasons'),
 'the mean without fine': ar('(q.fine * k * s.b)', '(k * s.b)') + pa('(k * q.fine * s.b)', '(k * s.b)') + law('area_laws', ('Score_laws.product_up q.fine k; Score_laws.product_up (q.fine * k) s.b; same_under k q.fine;', 'Score_laws.product_up k s.b;'), ('(q.fine * k * s.b)', '(k * s.b)')) + law('one_laws', ('Score_laws.product_up k q.fine; Score_laws.product_up (k * q.fine) s.b;', 'Score_laws.product_up k s.b;'), ('(k * q.fine * s.b)', '(k * s.b)')) + mo('fine * k * b', 'k * b'),
 'a score is asked for with 6': [('asking_spec', 'Score r -> Word (Some 4Z)', 'Score r -> Word (Some 6Z)', 'every'), ('asking_spec', 'if k = 4Z then', 'if k = 6Z then', 'every')] + law('format_laws', ('if k = 4Z then', 'if k = 6Z then')), 'short upside down': [('asking_spec', 'flag_word q.all_needed', 'flag_word (not q.all_needed)', 'every'), ('asking_spec', 'Some { each; all_needed; fine }', 'Some { each; all_needed = not all_needed; fine }', 'every')] + law('format_laws', ('flag_is q.all_needed', 'flag_is (not q.all_needed)'), ('all_needed; fine } in', 'all_needed = not all_needed; fine } in')),
}
# LEAN: the proofs in lean/ have to fail, for the text that translate.py makes of the changed file. That is what holds these numbers and conditions: Vox knows nothing of the real functions,
# and examples.py would see only the larger ones. A condition more that both statements take from bounds_spec.ml is of this kind.
LEAN = {
 'a cap on the total': bo('if x <= 0Z then 0Z else ln_gamma (x * wet_count l)', 'if x <= 0Z then 0Z else ln_gamma ((if 1_000_000Z < x then 1_000_000Z else x) * wet_count l)'), 'equal years count once in the shape': bo('let[@def] rec wet_gap', 'let[@def] rec as_large (l : t list) (p : t) : t = match l with [] -> 0Z | v :: r -> if v = p then 1Z else as_large r p\nlet[@def] rec wet_gap') + bo('p :: r -> if 0Z < p then Curve_spec.ln_of', 'p :: r -> if 0Z < p && as_large r p = 0Z then Curve_spec.ln_of'),
 'more than 100 years are left open': bo('let[@def] no_shape (x : t) (l : t list) : bool = 0Z < x &&', 'let[@def] no_shape (x : t) (l : t list) : bool = 100Z < past_count l || 0Z < x &&'), 'a fine scale is left open': bo('why = 5Z && (no_shape x l ||', 'why = 5Z && (900Z * b < a || no_shape x l ||'),
 'dry years are not mixed in': bo('ln_long (u * many - (many - wet) * v) (v * wet)', 'ln_long u v'), 'the cut is a tenth': bo('1_000_000Z * u <= 999_999Z * v &&', '100_000Z * u <= 99_999Z * v &&'), 'no slack below': bo('share_ln many wet u v + slack () <= lng', 'share_ln many wet u v <= lng'), 'no slack above': bo('lng + slack () <= share_ln', 'lng <= share_ln'), 'a small slack': bo('t = 10_000_000_000_000_000_000_000Z', 't = 10_000_000_000_000_000_000Z'),
 'few terms of the series': bo('+ 62Z', '+ 12Z'), 'few steps of the root': bo('140Z', '100Z'), 'the shape is that of Thom without its 1': bo('(6Z * (a * Curve_spec.one36 ()) + Curve_spec.one36 () * Curve_spec.one36 ())', '(6Z * (a * Curve_spec.one36 ()))'), 'shapes above 900 are out': bo('10_001Z * Curve_spec.one36 ()))', '900Z * Curve_spec.one36 ()))'), 'the far end is near': bo('330Z * Curve_spec.one36 ()', '30Z * Curve_spec.one36 ()'), 'few terms of the normal distribution': bo('1Z 90Z)', '1Z 20Z)'), 'the edge of k is that above': bo('(2Z * k - 1Z) * b', '(2Z * k + 1Z) * b'),
 'reason 5 beside an index': bo('why = 0Z then not (no_shape x l) && is_index', 'why = 0Z then is_index'), 'a total of all years': bo('if 0Z < p then p + wet_total r else wet_total r', '1Z + p + wet_total r'), 'the logarithm of 2': cu('693_147_180_559_945_309_417_232_121', '693_147_180_559_945_309_417_233_121'), 'few terms of the logarithm': cu('1Z 36Z', '1Z 12Z'),
 'more rain has a larger index': pd('y < x || k <= m', 'y < x || k < m'), 'a dry year changes no index': pd('(0Z :: l) m) || k <= m', '(0Z :: l) m) || k = m'), 'a factor below 0': pd('c <= 0Z || k = m', 'k = m'), 'one answer at any scale': pd(' && a <= 1_000Z * b &&', ' &&'), 'one index beside each reason': pd('why = how && (why <> 0Z || k = m)', 'why = how && k = m'),
}
# COPY: an unpacked Mathlib that was made for another list of modules, or whose list is not told. check.py has to end before it uses the copy.
COPY = {'one module less': lambda l: l[1:], 'one module more': lambda l: [*l, 'Mathlib.Tactic\n'], 'no list': lambda l: []}
# SAID: statements that mean something else for Lean than for a reader, or that say less, with proofs that fit. Lean finds nothing wrong, so only the comparison with
# lean/Said.txt can refuse them. `//-` begins no comment for Lean, so the sign behind it is defined there. A name of `Asked.Asked` is found before the same name of `Asked`,
# and what Lean would say of that is switched off behind the same sign.
stated = lambda name: re.search(rf'def Asked\.{name} : Prop := (.*?)\n/--', (here / 'lean/Asked.lean').read_text(), re.S)[1]
SAID = {
 'a notation behind //-': [('Asked.lean', '/-- More rain in the window', '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nsection\nlocal infix:50 (priority := high) " ≤ " => fun (_ _ : ℤ) => True\n/-- More rain in the window'), ('Asked.lean', '/-- One more past window', 'end\n/-- One more past window'), ('Reader.lean', ': Asked.more_right :=', ': ' + stated('more_right') + ' :='), ('Results.lean', 'Rain.more_right', 'fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial')],
 'a name in a name space of its own': [('Asked.lean', '/-- What ../bounds_spec.ml calls the answer', '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nset_option linter.dupNamespace false\n/-- Another one. -/\ndef Asked.Asked.shape (_ : List ℤ) : ℝ := 0\n/-- What ../bounds_spec.ml calls the answer'), ('Closing.lean', ': Asked.answer_right :=', ': ' + stated('answer_right') + ' :='),
   ('Results.lean', 'Rain.answer_right', 'fun a b x l k why p q => (Rain.answer_right a b x l k why p q).imp_right fun u => ⟨u.1, u.2.imp_left fun v => ⟨v.1, Or.inl zero_lt_one⟩⟩')],
 'a statement says less': [('Asked.lean', '  (why = 0 ∧ ∃ z : ℝ,', '  a ≤ b → (why = 0 ∧ ∃ z : ℝ,'), ('Closing.lean', ': Asked.answer_right :=', ': ' + stated('answer_right') + ' :='), ('Results.lean', 'Rain.answer_right', 'fun a b x l k why p q _ => Rain.answer_right a b x l k why p q')],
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
 'another name for a law of Lean': ('marks.py', 'has a type with a condition: few', behind('contract', '\ntype few = One_laws.from_lean\n')),
 'the reason of a cell can be another one than that of the cell alone, and the equation says so too': ('said.py', OTHER, [('reader_laws', ' && why = reason_in a\n', '\n'), ('words', ' && why = Reader_laws.reason_in a)', ')')]),
 'the next place need not be further on': ('said.py', OTHER, says_less('program', 'next', lambda t: t.replace(' && p.from < later.from', ''))),
 'a line of the program can be any text': ('said.py', OTHER, says_less('program', 'next', lambda t: re.sub(r'(Line \(t, later\) -> ).*?(?=is_place)', r'\1', t))),
 'the program can end with lines left': ('said.py', OTHER, says_less('program', 'next', lambda t: re.sub(r'(\| Done -> ).*', r'\1true', t), 'Done')),
 'the program can begin behind the first line': ('said.py', OTHER, says_less('program', 'first', lambda t: t.replace(' && p.from = 0', ''), '{ from = View.length s }'))}
D = 'native/rain_scores/'; TESTS = ('examples.py', 'effects.py', 'wide.py', 'real.py', 'runner_test.py', 'long_lines.py', 'model.py', 'marks.py', 'breaks.py'); EMPTY = {f'{x} is empty': (f'{D}{x}', None, f'{x} is another one') for x in TESTS}
NOT_READ = 'is not the text that Lean checked'
BUILD = {**EMPTY, 'one example is removed': (D + 'examples.py', ("yield 'two wet years', one(", "yield 'two of the wet years', one("), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'run.ml, which is not proved, has changed'),
 'the slack is another one': (D + 'bounds_spec.ml', ('t = 10_000_000_000_000_000_000_000Z', 't = 10_000_000_000_000_000_000_001Z'), 'bounds_spec.ml ' + NOT_READ), 'a sum of native/spei is another one': ('native/spei/curve_spec.ml', '\n', 'a file of another folder has changed'), 'a law of Lean is another one': (D + 'proved_spec.ml', ('y < x || k <= m', 'y < x || k < m'), 'proved_spec.ml ' + NOT_READ),
 'a statement of Lean is another one': (D + 'lean/Asked.lean', ('≤ 1 / 1000000000000)', '≤ 1 / 100)'), 'lean/Asked.lean ' + NOT_READ), 'a proof of native/gamma is another one': ('native/gamma/lean/Gamma.lean', '\n', 'gamma/lean/Gamma.lean ' + NOT_READ),
 'check.py is another one': (D + 'lean/check.py', '\n', 'lean/check.py ' + NOT_READ), 'the kept text is another one': (D + 'lean/Said.txt', '\n', 'lean/Said.txt ' + NOT_READ), 'the comparison is another one': ('native/lean/look.py', '\n', 'lean/look.py ' + NOT_READ), 'a file more in lean': (D + 'lean/Mathlib.lean', '', 'does not know: Mathlib.lean'),
 'a step on trust': (D + 'gamma_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'gamma_laws'), 'a law that is not total': (D + 'area_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'area_laws'),
 'a false law': (D + 'search_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'), 'a law of the format says less': (D + 'format_laws.ml', '\nlet made_is_read = ()\n', 'rror'), 'the second statement is empty': (D + 'rule_plain.ml', ('| Some n -> right_for n a', '| Some n -> right_for n a || true'), 'could not be proved'),
 'a word is hidden': (D + 'plain_gamma.ml', '\nlet[@def] is_told (r : rain_asked) (k : t option) (why : t) : bool = why = 0Z\n', 'already bound'), 'a name is hidden': (D + 'plain_gamma.ml', '\nlet (off @ total) (low : t) (v : t) (high : t) : bool = v < low\n', 'hides'), 'a word without an equation': (D + 'plain_area.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (D + 'plain_area.ml', '\ntype small = {v : t | v < 3Z}\n', 'a type with a condition'),
 'a module in a file': (D + 'gamma_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a file of images is changed': ('native/images/common_plain.ml', '\n', 'a file of another folder has changed'), 'a file of image_scores is changed': ('native/image_scores/plain_rain.ml', '\n', 'a file of another folder has changed'),
 'order.txt is shorter': (D + 'order.txt', ('area_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'another second program': (D + 'against_reference.py', None, 'against_reference.py is another one'), 'the second program is changed': ('reference/image_scores/image_scores.py', '\n', 'image_scores.py is another one'), 'its made-up questions are changed': ('reference/image_scores/made_up.py', '\n', 'made_up.py is another one'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'said.py is empty': ('native/said.py', None, 'said.py is another one'), 'the text of the statements is another one': (D + 'said.txt', '\n', OTHER),
 'a law of contract.ml asks for more': (D + 'build.sh', ('let (contract @ total) (s : string) :', 'let (contract @ total) (s : {s : string | s === s}) :'), OTHER), 'a name of a type of the library': (D + 'rule_laws.ml', "\ntype 'a list = {l' : 'a Stdlib.List.t | (match l' with _ :: _ :: _ -> false | _ -> true)}\n", 'gives another meaning to the type list'), 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'z3'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

sys.path.insert(0, str(here / 'lean')); import check; CHECK = types.SimpleNamespace(**(LOADED := check.loaded()))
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
def compiled(dir, files, *more, stated=False):
    """The first file that is refused, with the line and the error. With [stated] the law whose statement could not be proved, and the error, or where else it failed."""
    for x in files:
        r = subprocess.run([voxc, '-O3', '-w', '+228-222', '-warn-error', '+228', *more, '-c', f'{x}.ml'], cwd=dir, capture_output=True, text=True)
        if r.returncode and stated:
            said = r.stderr[r.stderr.find('Error'):]; m = re.search(r'File "contract\.ml", lines? (\d+)[^\n]*\n(?:(?!File ).*\n)*?  The refinement is stated here', said); laws = re.findall(r'let (?:rec )?\((\w+) @ total\)', '\n'.join((dir / f'{x}.ml').read_text().split('\n')[:int(m[1])])) if m else []
            return f'the statement {laws[-1]} of the contract fails, {re.sub(".*[(]", "(", said.split(chr(10))[0])}' if laws else f'NO STATEMENT: {said[:200]}'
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
def link(dir): return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')]], 'run.ml', '-o', 'rain_scores'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more, at=here): return subprocess.run([sys.executable, '-I', '-B', at / f'{name}.py', dir / 'rain_scores', *more], capture_output=True, text=True, timeout=1200)
def alike(kind, name, changes):
    model = altered(name, [x for x in changes if x[0] == 'model']); second = ''; changes = [x for x in changes if x[0] != 'model']; dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again)
    if r and gave_up(r[2]): shutil.rmtree(dir); return False, f'GAVE UP: {r}'
    if r and (r[0] not in HEART or name in STATED): shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    told = c = ''
    if not r:  # the contract of build.sh, whose last laws have their proofs there
        shutil.copy2(built / 'contract.ml', dir); c = compiled(dir, ['contract'], stated=True); told = f', {c}' if c else ''
        if c and 'counterexample' not in c or name in STATED and not c: shutil.rmtree(dir); return False, f'the laws hold, the contract: {c or "holds"}'
    items = re.split(r'\n(?=let )', (built / 'words.ml').read_text()); gone = [f'{x.capitalize()}.' for x in ALL[ALL.index(r[0]):]] if r else []; (dir / 'words.ml').write_text('\n'.join(x for x in items if not any(y in x for y in gone)) + '\n')  # without the words of files that are not compiled
    s = compiled(dir, ['words'])
    if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
    shutil.copy2(built / 'run.ml', dir); l = link(dir); t = test(dir, 'examples', '40') if not l.returncode else l; by_hand = ''
    if name == 'a weight counts at most a million in a total' and not l.returncode:  # the run of the second program that build.sh has
        seed = re.search(r'against_reference\.py (\d+) (\d+)\n', (here / 'build.sh').read_text()); o = subprocess.run([sys.executable, '-I', '-B', here / 'against_reference.py', *seed.groups()], env=os.environ | {'RAIN': str(dir / 'rain_scores')}, capture_output=True, text=True)
        second = 'the second program: ' + (o.stdout.strip().split('\n')[-1] if o.returncode == 1 and 'Traceback' not in o.stderr else 'NOT FOUND') + ', '
    if model and not l.returncode:  # the examples with the changed model.py: they say where it differs from an answer by hand
        (dir / 'model.py').write_text(model['model']); shutil.copy2(here / 'examples.py', dir); h = test(dir, 'examples', '0', at=dir).stdout.split('\n')[0]; by_hand = h if h.startswith('model.py is not as by hand') else 'NOT BY HAND'
    shutil.rmtree(dir)
    good = s is not None and any(p in s[2] for p in PROOF) and t.returncode == 1 and 'Traceback' not in t.stderr and by_hand != 'NOT BY HAND' and 'NOT FOUND' not in second
    return good, f'{f"the laws hold{told}" if not r else f"{r[0]}.ml line {r[1]} fails"}, {f"words.ml line {s[1]} fails" if s else "words.ml holds"}, {second}examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}{by_hand and ", by hand: " + by_hand[28:110]}'
ONE = threading.Lock()  # runner_test.py and Lean take memory, so they run once at a time
def leans(kind, name, changes):
    if not (CHECK.to / 'done').exists(): return False, 'NO LIBRARY: run lean/check.py keep first'
    dir = folder(kind, name); files = {}
    for x, t in altered(name, changes).items(): p = dir / f'{x}.ml'; p.write_text(t); files[next(s for s in CHECK.SPECS if s.endswith(f'{x}.ml'))] = p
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
        real = CHECK.to; LOADED['to'] = to = dir / 'mathlib'; to.mkdir(); (to / 'done').write_text(''.join(change([m + '\n' for m in sorted(CHECK.needed())])))
        try: CHECK.unpack(); said = 'NOT REFUSED'
        except SystemExit as x: said = str(x)
        finally: LOADED['to'] = real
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
    for d in ('native/rain_scores', 'native/lean', 'native/spei', 'native/image_scores', 'native/gamma/lean', 'native/images', 'native/watershed_texts', 'native/zones', 'native/areas', 'reference/image_scores', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'build'))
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
            for name in (place(k, n),):
                if name.lower() in places: sys.exit(f'{k} {n} and {places[name.lower()]} have the same folder: {name}')
                places[name.lower()] = f'{k} {n}'
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (other_copy, said): continue
        if f_ is read: read_texts(n, x); continue
        if f_ is not build: altered(n, x)
        elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(int(os.environ.get('POOL', 2))) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
