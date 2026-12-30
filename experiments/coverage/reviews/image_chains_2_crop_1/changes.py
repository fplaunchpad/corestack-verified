"""changes.py [PART OF A NAME ...]: plants mistakes that are made alike in the definition, the second statement, words.ml and model.py, or in the second statement alone, and says what refuses
each. It reads the tables of native/image_chains_2/breaks.py for the files and runs in the copy that build.sh has built. EXTRA=FOLDER adds the laws of FOLDER/more_laws.ml behind the others.
EXAMPLES=FOLDER runs FOLDER/more_examples.py as well.
BETWEEN=all does so with expect_laws.ml and there_laws.ml too, to see what more_laws.ml refuses alone.
BETWEEN=1 puts a file that only leads from one statement to the other on trust when it refuses, to see whether a law behind it refuses as well."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here_ = pathlib.Path(__file__).resolve().parent; root = next(p for p in here_.parents if (p / 'native/image_chains_2').is_dir()); asked = sys.argv[1:]; sys.argv = ['breaks.py', 'crop']; sys.path[:0] = [str(root / 'native/image_chains_2'), str(here_)]
import breaks as B
EXTRA = os.environ.get('EXTRA'); BETWEEN = os.environ.get('BETWEEN'); HELD = 'date_laws fill_laws far_laws kind_laws refusal_laws rule_laws'.split() + ['expect_laws', 'there_laws'] * (BETWEEN == 'all'); work = root / 'tmp'; work.mkdir(exist_ok=True)
def f(*l, all_=0): return [(l[0], a, b, *(('every',) if all_ else ())) for a, b in zip(l[1::2], l[2::2])]
CF, CS, PC, RL, W, M_, QS, PR = 'crop_form', 'crop_spec', 'plain_crop', 'refusal_laws', 'words', 'model', 'question_spec', 'premises'
C = 'Crop_form.'; Q = 'q.Crop_form.'; IP = 'In_fits__Plain_series.'
ALIKE = {}; SECOND = {}
def alike(n, *l): ALIKE[n] = [x for y in l for x in y]
def second(n, *l): SECOND[n] = [x for y in l for x in y]
# {1 A part that both statements share}
def form(n, a, b, wa, wb, *m): alike(n, f(CF, a, b), f(W, wa, wb), f(M_, *m))
form('numbers below 0 are used with reach 37', 'strict = q.strict', 'strict = q.strict && q.reach <> 37Z', 'strict = q.Crop_form.strict', 'strict = q.Crop_form.strict && q.Crop_form.reach <> 37Z', "not q['below'] and min", "not (q['below'] or q['reach'] == 37) and min")
form('37 images are none', 'sensors = q.sensors; shots = q.shots }', 'sensors = q.sensors; shots = (if many_shots q.shots = 37Z then [] else q.shots) }', 'shots = q.Crop_form.shots }', 'shots = (if Chain_spec.many_shots q.Crop_form.shots = 37Z then [] else q.Crop_form.shots) }', "seen = [(i[0], index(q, i)) for i in q['images']]", "seen = [(i[0], index(q, i)) for i in q['images'] if len(q['images']) != 37]")
form('37 images of MODIS are none', 'shots = []; seens = q.seens }', 'shots = []; seens = (if In_fits.Asked_spec.many_seens q.seens = 37Z then [] else q.seens) }', 'seens = q.Crop_form.seens }', 'seens = (if In_fits__Asked_spec.many_seens q.Crop_form.seens = 37Z then [] else q.Crop_form.seens) }', "near = [m for m in q['modis'] if", "near = [m for m in q['modis'] if len(q['modis']) != 37 and")
form('steps and windows of 10 days have 9', 'length = q.length; cut = q.cut; ahead', 'length = (if q.step = 10Z && q.length = 10Z then 9Z else q.length); cut = q.cut; ahead', 'length = q.Crop_form.length; cut = q.Crop_form.cut; ahead', 'length = (if q.Crop_form.step = 10Z && q.Crop_form.length = 10Z then 9Z else q.Crop_form.length); cut = q.Crop_form.cut; ahead')
ALIKE['steps and windows of 10 days have 9'] += f(PC, 'if q.cut && q.last <= d + q.length then q.last else d + q.length', 'let n = (if q.step = 10Z && q.length = 10Z then 9Z else q.length) in if q.cut && q.last <= d + n then q.last else d + n') + f(W, 'if q.Crop_form.cut && q.Crop_form.last <= d + q.Crop_form.length then q.Crop_form.last else d + q.Crop_form.length', 'let n = (if q.Crop_form.step = 10Z && q.Crop_form.length = 10Z then 9Z else q.Crop_form.length) in if q.Crop_form.cut && q.Crop_form.last <= d + n then q.Crop_form.last else d + n') + f(M_, "dates = []; middle", "dates = []; q = q | {'L': 9 if q['S'] == q['L'] == 10 else q['L']}; middle")
form('the worst quality with `fit to` 1', 'worst = q.worst; fit_to', 'worst = q.worst || q.fit_to = 1Z; fit_to', 'worst = q.Crop_form.worst; fit_to', 'worst = q.Crop_form.worst || q.Crop_form.fit_to = 1Z; fit_to', "if q['worst'] else", "if q['worst'] or q['fit'] == 1 else")
form('an index of 0 needs `fit to` above 0', 'zeroed = q.zeroed; scale = {', 'zeroed = q.zeroed && q.fit_to <> 0Z; scale = {', 'zeroed = q.Crop_form.zeroed; scale', 'zeroed = q.Crop_form.zeroed && q.Crop_form.fit_to <> 0Z; scale', "F(0) if q['zero'] else None", "F(0) if q['zero'] and q['fit'] else None")
form('a line with 37 classes left out is no question', 'Some g -> (match g.behind_numbers with [] -> Some', 'Some g -> (match g.behind_numbers with [] -> if i = 37Z then None else Some', 'Asked_spec.behind_numbers with [] -> Some', 'Asked_spec.behind_numbers with [] -> if i = 37Z then None else Some', "    if w.i != len(words): raise NoQuestion", "    if w.i != len(words) or len(q['leave']) == 37: raise NoQuestion")
# {1 The dates}
MANY = "let[@def] own_list (q : crop) (d : t) : frac list = "
alike('a date with 37 values has none', f(CS, 'own = In_fits.Series_spec.middle_or_none v; count', 'own = (if many v = 37Z then None else In_fits.Series_spec.middle_or_none v); count'),
 f(PC, 'Plain_means.values_of (chain_of q) Plain_means.Of_index d (own_stop q d) q.shots', 'let l = Plain_means.values_of (chain_of q) Plain_means.Of_index d (own_stop q d) q.shots in if many l = 37Z then [] else l'),
 f(W, '(Plain_means.values_of (Crop_form.chain_of q) Plain_means.Of_index d (Plain_crop.own_stop q d) q.Crop_form.shots)', '(let l = Plain_means.values_of (Crop_form.chain_of q) Plain_means.Of_index d (Plain_crop.own_stop q d) q.Crop_form.shots in if Frac_spec.many l = 37Z then [] else l)'), f(M_, "return statistics" if False else "middle = lambda l: statistics.median(map(F, l)) if l else None", "middle = lambda l: statistics.median(map(F, l)) if l else None; those = lambda l: [] if len(l) == 37 else l", "middle([v for t, v in seen if v is not None and d * DAY <= t < stop * DAY])", "middle(those([v for t, v in seen if v is not None and d * DAY <= t < stop * DAY]))"))
SD = "{ (In_fits.Series_spec.date_of s d) with In_fits.Series_spec.own = In_fits.Series_spec.middle_or_none v; count = many v }"
alike('a date with 37 values of MODIS has none', f(CS, SD, SD[:-1] + "; seen = (let l = In_fits.Series_spec.greens_in (In_fits.Series_spec.seen_window s d) q.seens in if many l = 37Z then None else In_fits.Series_spec.middle_or_none l) }"),
 f(PC, 'In_fits.Plain_series.seen_values (series_of q) d', 'let l = In_fits.Plain_series.seen_values (series_of q) d in if many l = 37Z then [] else l'), f(W, '(In_fits__Plain_series.seen_values (Crop_form.series_of q) d)', '(let l = In_fits__Plain_series.seen_values (Crop_form.series_of q) d in if Frac_spec.many l = 37Z then [] else l)'),
 f(M_, "middle = lambda l: statistics.median(map(F, l)) if l else None", "middle = lambda l: statistics.median(map(F, l)) if l else None; those = lambda l: [] if len(l) == 37 else l", "middle([v for _, v, _ in near if v is not None])", "middle(those([v for _, v, _ in near if v is not None]))"))
alike('no line for 37 pairs', f(CS, 'all_told q (Line_spec.sums_of (In_fits.Series_spec.pairs_of q.fit_to l)) l', 'all_told q (let p = In_fits.Series_spec.pairs_of q.fit_to l in Line_spec.sums_of (if (Line_spec.sums_of p).Line_spec.n = 37Z then [] else p)) l'),
 f(PC, 'fit_of (used q q.first)', 'let p = used q q.first in fit_of (if (Line_spec.sums_of p).Line_spec.n = 37Z then [] else p)'), f(W, '(Plain_line.fit_of (Plain_crop.used q q.Crop_form.first))', '(let p = Plain_crop.used q q.Crop_form.first in Plain_line.fit_of (if (Line_spec.sums_of p).Line_spec.n = 37Z then [] else p))'),
 f('date_laws', 'let[@def] line_sums (q : crop) : Line_spec.sums = Line_spec.sums_of (In_fits.Series_spec.pairs_of q.fit_to (dates_from q (seen_of q) q.first))', 'let[@def] line_sums (q : crop) : Line_spec.sums = let p = In_fits.Series_spec.pairs_of q.fit_to (dates_from q (seen_of q) q.first) in Line_spec.sums_of (if (Line_spec.sums_of p).Line_spec.n = 37Z then [] else p)', 'In_fits.Series_laws.fit_told (used q q.first) q.pairs', 'Least_laws.proper_def []; In_fits.Series_laws.fit_told (let p = used q q.first in if (Line_spec.sums_of p).Line_spec.n = 37Z then [] else p) q.pairs'),
 f('expect_laws', 'let l = all_dates q q.first in all_told_same q p (Line_spec.sums_of (In_fits.Series_spec.pairs_of q.fit_to l)) l', 'let l = all_dates q q.first in all_told_same q p (let p = In_fits.Series_spec.pairs_of q.fit_to l in Line_spec.sums_of (if (Line_spec.sums_of p).Line_spec.n = 37Z then [] else p)) l'),
 f(M_, "    if n < least: return None", "    if n < least or n == 37: return None"))
# {1 The first value}
TV = "{ value = Some (Line_spec.on_line s x); way = 1Z; mark_is = Some (In_fits.Series_spec.mark e.In_fits.Series_spec.grade) }"
alike('with `fit to` 2 and 3 pairs MODIS itself', f(CS, 'Some (Line_spec.on_line s x); way = 1Z', 'Some (if q.fit_to = 2Z && q.pairs = 3Z then x else Line_spec.on_line s x); way = 1Z'), f(PC, 'Some (height f (centre (far_list q d)))', 'Some (if q.fit_to = 2Z && q.pairs = 3Z then centre (far_list q d) else height f (centre (far_list q d)))'),
 f(W, 'Some (Plain_line.height f (Plain_middle.centre (Plain_crop.far_list q d)))', 'Some (if q.Crop_form.fit_to = 2Z && q.Crop_form.pairs = 3Z then Plain_middle.centre (Plain_crop.far_list q d) else Plain_line.height f (Plain_middle.centre (Plain_crop.far_list q d)))'), f(M_, "else (d, line[0] * x + line[1], 1,", "else (d, x if q['fit'] == 2 and q['pairs'] == 3 else line[0] * x + line[1], 1,"))
alike('a line with 6 pairs asked gives the mark 10', f(CS, 'mark_is = Some (In_fits.Series_spec.mark e.In_fits.Series_spec.grade) }', 'mark_is = Some (if q.pairs = 6Z then 10Z else In_fits.Series_spec.mark e.In_fits.Series_spec.grade) }'), f(PC, 'Some (In_fits.Plain_series.mark_for (grade_of q d))', 'Some (if q.pairs = 6Z then 10Z else In_fits.Plain_series.mark_for (grade_of q d))'),
 f(W, 'Some (In_fits__Plain_series.mark_for (Plain_crop.grade_of q d))', 'Some (if q.Crop_form.pairs = 6Z then 10Z else In_fits__Plain_series.mark_for (Plain_crop.grade_of q d))'), f(M_, "1, {0: 8, 1: 5, 2: 2, 3: 2}.get(g, 2 if g > 2 else 10))", "1, 10 if q['pairs'] == 6 else {0: 8, 1: 5, 2: 2, 3: 2}.get(g, 2 if g > 2 else 10))"))
alike('5 pairs asked and `fit to` 0: no line', f(CS, 'if In_fits.Series_spec.because q.pairs s <> 0Z then', 'if In_fits.Series_spec.because q.pairs s <> 0Z || (q.pairs = 5Z && q.fit_to = 0Z) then'), f(PC, 'else if no_line f q.pairs <> 0Z then 3Z', 'else if no_line f q.pairs <> 0Z || (q.pairs = 5Z && q.fit_to = 0Z) then 3Z'), f(W, 'else if Plain_line.no_line f q.Crop_form.pairs <> 0Z then 3Z', 'else if Plain_line.no_line f q.Crop_form.pairs <> 0Z || (q.Crop_form.pairs = 5Z && q.Crop_form.fit_to = 0Z) then 3Z'),
 f(M_, "(d, None, 3, None) if line is None", "(d, None, 3, None) if line is None or q['pairs'] == 5 and q['fit'] == 0"))
# {1 The gaps}
alike('a reach of 37 days is 36', f(CS, 'x = q.reach;', 'x = (if q.reach = 37Z then 36Z else q.reach);'), f(PC, 'if q.step <= 0Z || u < q.first || q.reach < d - u then', 'if q.step <= 0Z || u < q.first || (if q.reach = 37Z then 36Z else q.reach) < d - u then', 'if q.step <= 0Z || q.last < u || q.reach < u - d then', 'if q.step <= 0Z || q.last < u || (if q.reach = 37Z then 36Z else q.reach) < u - d then'),
 f('fill_laws', '(d - q.reach)', '(d - (if q.reach = 37Z then 36Z else q.reach))', '(d + q.reach)', '(d + (if q.reach = 37Z then 36Z else q.reach))', 'low = d - q.reach', 'low = d - (if q.reach = 37Z then 36Z else q.reach)', 'high = d + q.reach', 'high = d + (if q.reach = 37Z then 36Z else q.reach)', 'if q.reach < d - v', 'if (if q.reach = 37Z then 36Z else q.reach) < d - v', 'if q.reach < v - d', 'if (if q.reach = 37Z then 36Z else q.reach) < v - d', all_=1),
 f(W, 'q.Crop_form.reach < d - u', '(if q.Crop_form.reach = 37Z then 36Z else q.Crop_form.reach) < d - u', 'q.Crop_form.reach < u - d', '(if q.Crop_form.reach = 37Z then 36Z else q.Crop_form.reach) < u - d', all_=1), f(M_, "    known = [(d, v)", "    q = q | {'reach': 36 if q['reach'] == 37 else q['reach']}\n    known = [(d, v)"))
alike('a value between two is 0 with `mark` 7', f(CS, '[] -> [] | d :: r -> full_of u (Gap_spec.fill g all d) :: all_full g u all r', '[] -> [] | d :: r -> (let f = full_of u (Gap_spec.fill g all d) in if g.Gap_spec.least_ = 7Z && f.how = 1Z then { f with worth_is = Some { top = 0Z; low = 1Z } } else f) :: all_full g u all r'),
 f(PC, 'Some s, Some e -> Some (between s e d)', 'Some s, Some e -> Some (if q.mark = 7Z then { top = 0Z; low = 1Z } else between s e d)'), f(W, 'Some (Plain_crop.between s e d)', 'Some (if q.Crop_form.mark = 7Z then { Frac_spec.top = 0Z; low = 1Z } else Plain_crop.between s e d)'),
 f('fill_laws', 'let[@def] full_told (q : crop) (w : t) (d : t) : full = full_of w (Gap_spec.fill (gaps_of q) (points_at q w q.first) (dated_at q w d))', 'let[@def] full_told (q : crop) (w : t) (d : t) : full = let f = full_of w (Gap_spec.fill (gaps_of q) (points_at q w q.first) (dated_at q w d)) in if (gaps_of q).Gap_spec.least_ = 7Z && f.how = 1Z then { f with worth_is = Some { top = 0Z; low = 1Z } } else f', 'Some p, Some r, Some s, Some e -> lines_meet w p r s e d', 'Some p, Some r, Some s, Some e -> same_worth_def (Some { top = 0Z; low = 1Z }) (Some { top = 0Z; low = 1Z }); lines_meet w p r s e d'),
 f(M_, "(d - back[0]) / (on[0] - back[0]), 1", "(d - back[0]) / (on[0] - back[0]) if q['mark'] != 7 else F(0), 1"))
# {1 The centres}
alike('`least` of 23 is 22', f(CS, '(wholes w l) q.leave q.least (whole', '(wholes w l) q.leave (if q.least = 23Z then 22Z else q.least) (whole'), f(PC, 'let k = known_dates q f q.first in let l = q.centres in\n', 'let k = known_dates q f q.first in let l = q.centres in let q = { q with least = (if q.least = 23Z then 22Z else q.least) } in\n'), f(M_, "if len(used) < q['least']", "if len(used) < (22 if q['least'] == 23 else q['least'])"))
alike('37 classes left out are none', f(CS, '(wholes w l) q.leave q.least', '(wholes w l) (if Asked_spec.many_numbers q.leave = 37Z then [] else q.leave) q.least'), f(PC, 'not (is_left c.kind q.leave)', 'not (is_left c.kind (if Asked_spec.many_numbers q.leave = 37Z then [] else q.leave))'), f('kind_laws', 'q.leave', '(if Asked_spec.many_numbers q.leave = 37Z then [] else q.leave)', all_=1),
 f(W, 'not (Plain_crop.is_left c.Crop_form.kind q.Crop_form.leave)', 'not (Plain_crop.is_left c.Crop_form.kind (if Asked_spec.many_numbers q.Crop_form.leave = 37Z then [] else q.Crop_form.leave))'), f(M_, "if kind not in q['leave']", "if (len(q['leave']) == 37 or kind not in q['leave'])"))
far = 'In_fits.Plain_series.is_near far (far_of q f c.centre_) q.far_by'; wfar = 'In_fits__Plain_series.is_near far (Plain_crop.far_of q f c.Plain_crop.centre_) q.Crop_form.far_by'
alike('the distance of the class 200 is given as 0', f(CS, 'kind :: why :: place :: far_given q w far ::', 'kind :: why :: place :: (match kind with Some k -> if k = 200Z then Some 0Z else far_given q w far | None -> far_given q w far) ::'), f(PC, far, f'(if c.centre_.kind = 200Z then In_fits.Plain_series.is_ far 0Z else {far})'), f(W, wfar, f'(if c.Plain_crop.centre_.Crop_form.kind = 200Z then In_fits__Plain_series.is_ far 0Z else {wfar})'),
 f('kind_laws', 'match a with [ kind; why; place; far; next; next_far; dates ] -> kind_right q  (fit_for q) kind why place (far_given q w far) next', 'match a with [ kind; why; place; far; next; next_far; dates ] -> kind_right q  (fit_for q) kind why place (match kind with Some k -> if k = 200Z then Some 0Z else far_given q w far | None -> far_given q w far) next', 'kind_right_def q f kind why place (far_given q w far) next', 'kind_right_def q f kind why place (match kind with Some k -> if k = 200Z then Some 0Z else far_given q w far | None -> far_given q w far) next'),
 f(M_, "head = [kind, 0, place, given(d),", "head = [kind, 0, place, 0 if kind == 200 else given(d),"))
# {1 The figures}
v0 = 'Some v -> Some (Dividing.rounded v q.by)'; near = 'Some x -> In_fits.Plain_series.is_near v x q.by)'; wnear = 'Some x -> In_fits__Plain_series.is_near v x q.Crop_form.by)'
alike('with a = 11 each value is 0', f(CS, v0, 'Some v -> Some (if q.by.a = 11Z then 0Z else Dividing.rounded v q.by)'), f(PC, near, 'Some x -> if q.by.a = 11Z then In_fits.Plain_series.is_ v 0Z else In_fits.Plain_series.is_near v x q.by)'), f(W, wnear, 'Some x -> if q.Crop_form.by.Frac_spec.a = 11Z then In_fits__Plain_series.is_ v 0Z else In_fits__Plain_series.is_near v x q.Crop_form.by)'),
 f('kind_laws', 'In_fits.Near_laws.near_told x y q.by | _', 'In_fits.Near_laws.is_that (Some 0Z) 0Z; In_fits.Near_laws.near_told x y q.by | _', 'In_fits.Near_laws.near_one x q.by v v\'', "if q.by.a = 11Z then that_one 0Z v v' else In_fits.Near_laws.near_one x q.by v v'"), f(M_, "None if v is None else nearest(v * F(q['a'], q['b']))", "None if v is None else 0 if q['a'] == 11 else nearest(v * F(q['a'], q['b']))"))
alike('a number more behind the dates with `mark` 7', f(CS, 'Some f.how :: dates_given q r s | _ -> []', 'Some f.how :: dates_given q r s | _ -> if q.mark = 7Z then [ Some 0Z ] else []'), f(PC, '(match a with [] -> true | _ :: _ -> false) else match a with v :: way', '(if q.mark = 7Z then (match a with [ Some v ] -> v = 0Z | _ -> false) else match a with [] -> true | _ :: _ -> false) else match a with v :: way'), f(W, 'Plain_crop.dates_right q f d a === (if q.Crop_form.step <= 0Z || q.Crop_form.last < d then (match a with', 'Plain_crop.dates_right q f d a === (if q.Crop_form.step <= 0Z || q.Crop_form.last < d then (if q.Crop_form.mark = 7Z then (match a with [ Some v ] -> v = 0Z | _ -> false) else match a with'),
 f(M_, "mark, how]\n", "mark, how]\n    if q['mark'] == 7: out += [0]\n"))
# {1 What is refused}
def refuse(n, a, b, pa, pb, wa, wb, *m): alike(n, f(CS, a, b), f(PC, pa, pb), f(W, wa, wb), f(M_, *m))
refuse('mark 10 with reach 400 is refused', 'if not (in_ 0Z q.reach 400Z) then', 'if not (in_ 0Z q.reach 400Z) || (q.mark = 10Z && q.reach = 400Z) then', 'holds_ = outside 0Z q.reach 400Z }', 'holds_ = outside 0Z q.reach 400Z || (q.mark = 10Z && q.reach = 400Z) }', 'holds_ = Plain.outside 0Z q.Crop_form.reach 400Z }', 'holds_ = Plain.outside 0Z q.Crop_form.reach 400Z || (q.Crop_form.mark = 10Z && q.Crop_form.reach = 400Z) }', "off(0, q['reach'], 400)", "off(0, q['reach'], 400) or (q['mark'], q['reach']) == (10, 400)")
refuse('38 centres are refused', 'many_centres q.centres <= 1_000Z', 'many_centres q.centres <= 1_000Z && many_centres q.centres <> 38Z', '1_001Z <= many_centres q.centres', '1_001Z <= many_centres q.centres || many_centres q.centres = 38Z', '1_001Z <= Crop_form.many_centres q.Crop_form.centres', '1_001Z <= Crop_form.many_centres q.Crop_form.centres || Crop_form.many_centres q.Crop_form.centres = 38Z', "len(q['centres']) > 1000", "len(q['centres']) in (38, *range(1001, 1100))")
refuse('37 classes left out are not looked at', 'all_kinds q.leave)', '(all_kinds q.leave || Asked_spec.many_numbers q.leave = 37Z))', 'odd_class q.leave }', '(odd_class q.leave && Asked_spec.many_numbers q.leave <> 37Z) }', 'Plain_crop.odd_class q.Crop_form.leave }', '(Plain_crop.odd_class q.Crop_form.leave && Asked_spec.many_numbers q.Crop_form.leave <> 37Z) }', "any(off(0, k, 255) for k in q['leave'])", "len(q['leave']) != 37 and any(off(0, k, 255) for k in q['leave'])")
refuse('more dates times centres than 200,000 are refused', 'let[@def] is_sized (q : crop) : bool = many_dates q <= 400Z', 'let[@def] is_sized (q : crop) : bool = many_dates q <= 400Z && many_dates q * many_centres q.centres <= 200_000Z', 'holds_ = 401Z <= dates_on q q.first', 'holds_ = 401Z <= dates_on q q.first || 200_000Z < dates_on q q.first * many_centres q.centres', 'holds_ = 401Z <= Plain_crop.dates_on q q.Crop_form.first', 'holds_ = 401Z <= Plain_crop.dates_on q q.Crop_form.first || 200_000Z < Plain_crop.dates_on q q.Crop_form.first * Crop_form.many_centres q.Crop_form.centres', "if n > 400 or", "if n > 400 or n * len(q['centres']) > 200_000 or")
refuse('`before` and `after` both 0 are refused', 'in_ 0Z q.behind 366Z', 'in_ 0Z q.behind 366Z && not (q.ahead = 0Z && q.behind = 0Z)', 'outside 0Z q.ahead 366Z || outside 0Z q.behind 366Z', 'outside 0Z q.ahead 366Z || outside 0Z q.behind 366Z || (q.ahead = 0Z && q.behind = 0Z)', 'Plain.outside 0Z q.Crop_form.behind 366Z', 'Plain.outside 0Z q.Crop_form.behind 366Z || (q.Crop_form.ahead = 0Z && q.Crop_form.behind = 0Z)', "or off(0, q['after'], 366)", "or off(0, q['after'], 366) or q['before'] == q['after'] == 0")
refuse('two centres of one class with 23 dates make no question', '(not (dates_in q) || all_long (many_dates q) q.centres)', '(not (dates_in q) || all_long (many_dates q) q.centres) && q.first <> 2_222Z', 'not (wrong_dates q) && uneven_centre (dates_on q q.first) q.centres)', 'not (wrong_dates q) && uneven_centre (dates_on q q.first) q.centres) || q.first = 2_222Z', 'Plain_crop.uneven_centre (Plain_crop.dates_on q q.Crop_form.first) q.Crop_form.centres))', 'Plain_crop.uneven_centre (Plain_crop.dates_on q q.Crop_form.first) q.Crop_form.centres) || q.Crop_form.first = 2_222Z)', "        if any(1 <= i[1]", "        if q['A'] == 2222 or any(1 <= i[1]")
ALIKE['day 2,222 as A makes no question'] = ALIKE.pop('two centres of one class with 23 dates make no question'); ALIKE['more dates times centres than 200,000 are refused'] = ALIKE.pop('more dates times centres than 200,000 are refused'); ALIKE['a line with 6 pairs asked gives the mark 10'] = ALIKE.pop('a line with 6 pairs asked gives the mark 10')
alike('200 dates and more: the reason 2 for 1', f(CS, 'in kind_given q w (nearest_of q w v) (dates_given q l m)', 'in kind_given q w (match nearest_of q w v with [ None; _; None; None; None; None; k ] -> [ None; Some 2Z; None; None; None; None; k ] | a -> a) (dates_given q l m)'), f(PC, 'is_ why (if k < q.least then 1Z else 2Z)', 'is_ why 2Z'), f(W, 'is_ why (if k < q.Crop_form.least then 1Z else 2Z)', 'is_ why 2Z'), f(M_, "head = [None, 1, *[None] * 4]", "head = [None, 2, *[None] * 4]"))
ALIKE['the reason is always 2'] = ALIKE.pop('200 dates and more: the reason 2 for 1')

# {1 The second statement alone}
# {1 Three of these with the helpers of expect_laws.ml fitted to them}
def fitted(n, *l): ALIKE[n + ', helper fitted'] = ALIKE[n] + f('expect_laws', *l)
PT = '{p : crop | p.pairs = q.pairs}'; BY = '{p : crop | p.by === q.by}'
for n in ('with `fit to` 2 and 3 pairs MODIS itself', '5 pairs asked and `fit to` 0: no line'): fitted(n, PT, '{p : crop | p.pairs = q.pairs && p.fit_to = q.fit_to}')
for n in ('a date with 37 values has none', 'a date with 37 values of MODIS has none'): ALIKE[n + ', helper fitted'] = ALIKE[n] + f('date_laws', 'In_fits.Series_laws.middle_told v; In_fits.Series_laws.date_is s d;', 'In_fits.Series_laws.middle_told v; In_fits.Series_laws.date_is s d; In_fits.Plain_series.none_in_def [];')
fitted('a number more behind the dates with `mark` 7', BY, '{p : crop | p.by === q.by && p.mark = q.mark}')
ALIKE['a number more behind the dates with `mark` 7, helper fitted'] += f('there_laws', 'let rec (bare_same @ total) (q : crop) (p : crop)', 'let rec (bare_same @ total) (q : crop) (p : {p : crop | p.mark = q.mark})')
second('a pair of any quality', f(PC, ' && not (q.fit_to * (grade_of q d).low < (grade_of q d).top)', ''))
second('no gap is too long backwards', f(PC, 'u < q.first || q.reach < d - u then', 'u < q.first then'))
second('a value of a mark that is too low is kept', f(PC, 'if m < q.mark then None else value_at q f d', 'value_at q f d'))
second('the weights of the two sides are exchanged', f(PC, 'v.top * w.low * (e.on_day - d) + w.top * v.low * (d - s.on_day)', 'v.top * w.low * (d - s.on_day) + w.top * v.low * (e.on_day - d)'))
second('a centre with a hole can be used', f(PC, ' && not (has_hole q f q.first c.numbers)', ''))
second('the next can have the same class', f(PC, '(match but with None -> true | Some k -> c.kind <> k)', '(match but with None -> true | Some k -> true || c.kind <> k)'))
second('a window that is cut ends a day later', f(PC, 'q.last <= d + q.length then q.last else', 'q.last <= d + q.length then q.last + 1Z else'))
second('a class of 256 is no fault', f(PC, 'odd_class r || outside 0Z v 255Z', 'odd_class r || outside 0Z v 256Z'))
second('a short centre is a question', f(PC, 'Plain_image.uneven (chain_of q) q.shots || (not (wrong_dates q) && uneven_centre (dates_on q q.first) q.centres)', 'Plain_image.uneven (chain_of q) q.shots'))
second('Scale is no fault', f(PC, 'holds_ = In_fits.Plain_series.bad_scale q.by || In_fits.Plain_series.bad_scale q.far_by', 'holds_ = false'))

def compiled(dir, files, texts, notes):
    """Compiles on. A file in which only the solver gives up is taken on trust, and the next ones are looked at."""
    files = list(files)
    while files:
        r = B.compiled(dir, files)
        if not r: return None
        if r[0] in B.PLAINLY and r[0] not in texts and (dir / f'{r[0]}.ml').read_text() != B.PLAINLY[r[0]]: (dir / f'{r[0]}.ml').write_text(B.PLAINLY[r[0]]); files = files[files.index(r[0]):]; continue
        if B.gave_up(r[2]):
            notes.append(f'gave up: {r[0]} line {r[1]}'); t = B.compiled(dir, [r[0]], '-smt-assume-verified', '-w', '-228')
            if t: return t
            files = files[files.index(r[0]) + 1:]; continue
        if BETWEEN and r[0] in HELD:
            notes.append(f'on trust: {r[0]} line {r[1]}'); t = B.compiled(dir, [r[0]], '-smt-assume-verified', '-w', '-228')
            if t: return t
            files = files[files.index(r[0]) + 1:]; continue
        return r
def one(kind, name, changes):
    dir = work / re.sub(r'\W+', '_', f'{kind} {name}'); shutil.rmtree(dir, ignore_errors=True); dir.mkdir(); notes = []
    try:
        try: texts = B.altered(name, changes)
        except SystemExit as e: return f'NOT PLANTED {e}'
        again = B.copied(dir, texts); r = compiled(dir, again, texts, notes)
        for x in B.WRITTEN: (dir / f'{x}.ml').write_text(texts.get(x, B.TEXT[x]))
        if r: return f'refused by {r[0]} line {r[1]}: {r[2][:110]} {notes}'
        if EXTRA:
            shutil.copy2(pathlib.Path(EXTRA) / 'more_laws.ml', dir); r = compiled(dir, ['more_laws'], texts, notes)
            if r: return f'refused by {r[0]} line {r[1]}: {r[2][:110]} {notes}'
        r = compiled(dir, B.WRITTEN, texts, notes)
        if r: return f'refused by {r[0]} line {r[1]}: {r[2][:110]} {notes}'
        shutil.copy2(B.built / 'run.ml', dir); l = B.link(dir)
        if l.returncode: return 'NOT LINKED ' + l.stderr[-300:]
        (dir / 'examples.py').write_text((B.tests / 'examples.py').read_text()); (dir / 'model.py').write_text(texts.get('model', B.TEXT['model']))
        t = B.test(dir, 'examples', at=dir); s = subprocess.run([sys.executable, B.here / 'against_reference.py', '1', '50', 'crop', 'refused crop', 'ends of crop'], capture_output=True, text=True, env=os.environ | {'CHAINS': str(dir)})
        if os.environ.get('EXAMPLES'):
            shutil.copy2(pathlib.Path(os.environ['EXAMPLES']) / 'more_examples.py', dir); m = subprocess.run([sys.executable, 'more_examples.py', str(dir)], cwd=dir, capture_output=True, text=True); return f'examples.py {"finds it" if t.returncode else "does not"}; more_examples.py: {(m.stdout or m.stderr).strip().split(chr(10))[-1]} {notes}'
        mine = [subprocess.run([sys.executable, here_ / 'ask.py', dir / 'image_chains_2_crop', '11', '3000', x], capture_output=True, text=True, env=os.environ | {'TMPDIR': str(dir)}).stdout.split('\n')[0][-25:] for x in ('mixed', 'calm')]
        return f'{"ACCEPTED" if not t.returncode else "examples.py"} {(t.stdout or t.stderr).strip().split(chr(10))[0 if t.returncode else -1][:120]} | second program: {s.stdout.strip().split(chr(10))[-1]} | mine: {mine} {notes}'
    finally: shutil.rmtree(dir, ignore_errors=True)
if __name__ == '__main__':
    jobs = [(k, n, x) for k, d in (('ALIKE', ALIKE), ('SECOND', SECOND)) for n, x in d.items() if not asked or any(a in n or a == k for a in asked)]
    with ThreadPoolExecutor(int(os.environ.get('POOL', '2'))) as pool:
        for (k, n, _), r in zip(jobs, pool.map(lambda j: one(*j), jobs)): print(f'{k} | {n} | {r}', flush=True)
