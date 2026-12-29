"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code, or which index.ml has to agree with. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement, or in the format, which both share. All laws of one answer hold, or a law of the last four files
fails. words.ml of build.sh, which has the text of the second statement, has to fail in a proof, and examples.py has to find it with the
answers that were worked out by hand, as model.py could have the mistake too.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false.
GAVE UP: the solver ended a step without an answer. Then no law has refused the change, so this counts as not as it should be, for a harmless change too."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/image_fits'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CHECKED = [f for f in FILES if not f.startswith(('vox/', 'zones/'))]
SOURCE = {pathlib.Path(f).name: (native / f'{f}.ml' if '/' in f else here / f'{f}.ml') for f in CHECKED} | {'run': here / 'run.ml'}; TEXT = {m: f.read_text() for m, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
fr, li, a, cu, s, r, c, f, ix, up, pm, pl, pc, ps, pr, pe, ru, co, wi, ce = map(of, ('frac_spec', 'line_spec', 'asked_spec', 'curve_spec', 'series_spec', 'rings_spec', 'cells_spec', 'fits_spec', 'index', 'up_laws', 'plain_middle', 'plain_line', 'plain_curve', 'plain_series', 'plain_rings', 'plain_cells', 'rule_plain', 'common_plain', 'window_spec', 'cell_spec')); run = of('run')
LATE = ['any_order_laws', 'unit_laws', 'raised_laws', 'heart_laws']
BOTH = {
 'a half goes down': ce('(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)'), 'the scale upside down': fr('(v.top * s.a) (v.low * s.b)', '(v.top * s.b) (v.low * s.a)'),
 'the median of two is the lower one': fr('else mean_of (number s h) (number s (h + 1Z))', 'else number s h'), 'the mean of two is their sum': fr('low = 2Z * (x.low * y.low)', 'low = x.low * y.low'), 'the middle of three is the first': fr('then number s (h + 1Z)', 'then number s h'), 'larger ones first': fr('u < v || (u = v', 'v < u || (u = v'),
 'equal fractions in any order': fr(' || (u = v && x.low < y.low)', ''),
 'E without n': li('s.n * s.sxx - s.sx', 's.sxx - s.sx'), 'C without the sums': li('s.n * s.sxy - s.sx * s.sy', 's.n * s.sxy'), 'F of x': li('s.n * s.syy - s.sy * s.sy', 's.n * s.sxx - s.sx * s.sx'), 'the slope upside down': li('top = c_of s * s.x_low; low = e_of s * s.y_low', 'top = e_of s * s.y_low; low = c_of s * s.x_low'),
 'the slope without the units': li('top = c_of s * s.x_low; low = e_of s * s.y_low', 'top = c_of s; low = e_of s'), 'the offset is not divided': li('low = s.n * (e_of s * s.y_low)', 'low = e_of s * s.y_low'), 'the offset adds the slope': li('s.sy * e_of s - c_of s * s.sx', 's.sy * e_of s + c_of s * s.sx'), 'the square is no square': li('top = c_of s * c_of s', 'top = c_of s'),
 'the square by F alone': li('low = e_of s * f_of s', 'low = f_of s * f_of s'), 'a pair counts twice': li('n = 1Z + s.n', 'n = 2Z + s.n'), 'the line without the offset': li('sum_of (product_of (slope s) x) (offset s)', 'product_of (slope s) x'),
 'p + q over p - q': s('Some { top = p - q; low = p + q }', 'Some { top = p + q; low = p - q }'), 'q - p': s('Some { top = p - q;', 'Some { top = q - p;'), 'a band below 0 counts': s('if p < 0Z || q < 0Z then None', 'if p < 0Z then None'), 'zero upside down': s('if zeroed then Some (whole 0Z) else None', 'if zeroed then None else Some (whole 0Z)'),
 'the own window is longer': s('let e = d + q.length in', 'let e = d + q.length + 1Z in'), 'cut has no effect': s('if q.cut && q.last < e then q.last else e', 'e'), 'cut at the later of the two': s('q.cut && q.last < e', 'q.cut && e < q.last'), 'before and after change places': s('from = d - q.ahead; behind = d + q.behind', 'from = d - q.behind; behind = d + q.ahead'),
 'no quality is 2': s('[] -> whole 3Z', '[] -> whole 2Z'), 'worst is the median': s('if worst then highest_in (in_order l) (many l) else middle l', 'middle l'), 'the number of images is that of MODIS': s('count = many l', 'count = many (greens_in w q.seens)'), 'a date is left out': s('date_of q d :: dates_from q (d + q.step)', 'date_of q d :: dates_from q (d + q.step + q.step)'),
 'the last date is left out': s('if q.last < d ||', 'if q.last <= d ||'), 'fit to is not reached': s('e.grade.top <= fit_to * e.grade.low', 'e.grade.top < fit_to * e.grade.low'), 'fit to without the lower number': s('fit_to * e.grade.low', 'fit_to'), 'x and y change places': s('then Some { x; y }', 'then Some { x = y; y = x }'), 'least is not enough': s('if s.n < least then 1Z', 'if s.n <= least then 1Z'),
 'because 1 and 2 change places': s('then 1Z else if e_of s = 0Z then 2Z', 'then 2Z else if e_of s = 0Z then 1Z'), 'mark 8 for 1': s('if g.top = g.low then 5Z', 'if g.top = g.low then 8Z'), 'mark 2 above 1': s('if 2Z * g.low <= g.top then 2Z', 'if g.low <= g.top then 2Z'), 'an own value has way 1': s('Some 0Z; Some 10Z; Some e.count', 'Some 1Z; Some 10Z; Some e.count'),
 'the mark of an own value is that of the quality': s('Some 0Z; Some 10Z; Some e.count', 'Some 0Z; Some (mark e.grade); Some e.count'), 'no value of MODIS has way 3': s('None -> [ None; Some 2Z; None; Some 0Z ]', 'None -> [ None; Some 3Z; None; Some 0Z ]'),
 'the sign of a flat line is 1': s('if v = 0Z then 0Z else 1Z', '1Z'), 'the square in ten thousandths': s('{ a = 1_000_000Z; b = 1Z }', '{ a = 10_000Z; b = 1Z }'), 'a square of a flat line': s('if f_of s = 0Z then None else', ''),
 'a polynomial without its own part': cu('added (times size s.best) (times (w * s.under) b)', 'times size s.best'), 'the parts are not orthogonal': cu('(times (0Z - k * s.now_size) s.was)', '[]'), 'the degree is one less': r('smaller q.degree (n - 1Z)', 'smaller q.degree (n - 1Z) - 1Z'), 'the degree is not cut': r('(smaller q.degree (n - 1Z))', 'q.degree'),
 'a slope of four without the inner two': r('3Z * d + c - b - 3Z * a', '3Z * d - 3Z * a'), 'the slope of three over one': r('5Z * (c - a)', '10Z * (c - a)'), 'the slope of two over ten': r('10Z * (b - a)', 'b - a'), 'the slope of three is the other way round': r('[] -> [ 5Z * (c - a) ]', '[] -> [ 5Z * (a - c) ]'),
 'the last piece is looked at': r('      | [] -> None\n      | _ :: _ ->', '      | [] -> let s = score - v in if s < threshold then None else Some { score = s; from_piece = k; to_piece = j }\n      | _ :: _ ->'), 'a score has to be above the threshold': r('if s < threshold then later', 'if s <= threshold then later'), 'the nearest of equal scores': r('if s <= x.score then later', 'if s < x.score then later'),
 'the later start of equal scores': r('if v.score < w.score then y', 'if v.score <= w.score then y'), 'third is the second': r('Third -> from_start threshold m 2Z', 'Third -> from_start threshold m 1Z'), 'best without the second': r('(higher (from_start threshold m 1Z) (from_start threshold m 2Z))', '(from_start threshold m 2Z)'), 'a rise is a fall': r('let s = score - v in let later', 'let s = score + v in let later'),
 'an impact after one piece': r('2Z <= i && i <= 5Z', '1Z <= i && i <= 5Z'), 'an impact after six pieces': r('i <= 5Z', 'i <= 6Z'), 'no impact from the third piece': r(' || falls threshold 0Z 0Z (behind_ m 2Z)', ''), 'the distance of the piece before': r('(x.to_piece + 1Z)', 'x.to_piece'), 'two rings to a piece': r('3Z * q.width', '2Z * q.width'), 'reasons 1 and 2 change places': r('then [ None; Some 1Z;', 'then [ None; Some 2Z;'),
 'no flag without a distance': r('None -> [ None; Some 2Z; yes; None ]', 'None -> [ None; Some 2Z; None; None ]'), 'the score is ten times as large': r('{ top = x.score; low }', '{ top = x.score; low = c.Curve_spec.under }'), 'the threshold is not times ten': r('q.threshold * low in', 'q.threshold * c.Curve_spec.under in'),
 'an error below 0': c('if e < 0Z then 0Z - e else e', 'e'), 'only slopes upwards': c('else if d.actual < c.actual then Some { top = c.predicted - d.predicted; low = c.actual - d.actual } else None', 'else None'), 'only slopes to the next pair': c('slopes_in r (slopes_with c r l)', 'slopes_in r (slopes_with c (match r with [] -> [] | d :: _ -> [ d ]) l)'), 'the middle offset adds': c('{ top = 0Z - p.top; low = p.low }', 'p'),
 'percent of a thousand': c('{ a = 10_000Z; b = q.whole_cell }', '{ a = 1_000Z; b = q.whole_cell }'), 'the offset has the scale of the slope': c('(offset s) q.area', '(offset s) q.ratio'), 'the square needs no y': c('if why = 0Z && f_of s = 0Z then 3Z else why', 'why'), 'the slopes in the place of the middle slope': c('given why v q.ratio', 'given why (slope s) q.ratio'),
 'refusals in another order': f('then 13Z\n  else if not (bands_in q.shots && greens_in_range q.seens) then 14Z', 'then 14Z\n  else if not (bands_in q.shots && greens_in_range q.seens) then 13Z'), '401 dates': f('<= 400Z && n', '<= 401Z && n'), 'no limit for MODIS': f(' && m <= 10_000Z', ''), 'a time of MODIS is not looked at': f(' && seen_times_in q.seens', ''), 'B before A': f(' && q.first <= q.last', ''),
 'three rings': f('in_ 4Z n 64Z', 'in_ 3Z n 64Z'), 'a degree of 13': f('in_ 0Z q.degree 12Z', 'in_ 0Z q.degree 13Z'), 'no cells': f('in_ 1Z n 1_000Z', 'in_ 0Z n 1_000Z'), 'one scale of two': f('scale_in q.ratio && scale_in q.area', 'scale_in q.ratio'), 'the last ring is not looked at': f('v :: r -> is_ring v && rings_in r', 'v :: r -> (match r with [] -> true | _ :: _ -> is_band v && rings_in r)'),
 'two lists change places in the format': a('put_shots q.shots (put_seens q.seens [])', 'put_seens q.seens (put_shots q.shots [])'), 'the flag is read the other way round': a('if v = 0Z then Some false else if v = 1Z then Some true', 'if v = 0Z then Some true else if v = 1Z then Some false'), 'third and best change places': a('First -> 0Z | Third -> 1Z | Best -> 2Z', 'First -> 0Z | Third -> 2Z | Best -> 1Z'),
 'one word is written twice': a('Word (Some c.actual) :: Word (Some c.predicted) :: put_cells r', 'Word (Some c.actual) :: Word (Some c.actual) :: put_cells r'), 'words behind the last image': a('| _ :: _ -> None)\n              | None -> None)', '| _ :: _ -> Some (Series { first; last; step; length; cut; ahead; behind; worst; fit_to; least; zeroed; series_scale = { a; b }; shots = g.shots_; seens = h.seens_ }))\n              | None -> None)'),
}
SAME = {'the sum the other way round': li('sx = x + c * s.sx', 'sx = c * s.sx + x'), 'the sign in another order': s('if v < 0Z then -1Z else if v = 0Z then 0Z else 1Z', 'if 0Z < v then 1Z else if v < 0Z then -1Z else 0Z'),
 'the error by the larger one': c('let e = c.actual - c.predicted in whole (if e < 0Z then 0Z - e else e)', 'whole (if c.actual < c.predicted then c.predicted - c.actual else c.actual - c.predicted)'), 'a limit by the next number': f('in_ 4Z n 64Z', '(3Z < n && n < 65Z)'), 'the score by its negative': r('let s = score - v in let later', 'let s = 0Z - (v - score) in let later')}
LOOSE = {'the first of two refusals': co('if c.holds_ then c.code else first_reason rest', 'if c.holds_ && first_reason rest = 0Z then c.code else first_reason rest'), 'an own value within one': ps('is_near v (centre (own_values q d)) q.series_scale && is_ way 0Z', 'is_ way 0Z'), 'the count is free': ps('&& is_ count (size_of (own_values q d))', ''), 'the mark is free': ps(' && is_ mark (mark_for (grade_at q d))', ''),
 'the way is free': ps(' && is_ way 1Z && is_ mark', ' && is_ mark'), 'no line and no value': ps('then is_gone v && is_ way 3Z && is_gone mark', 'then is_ way 3Z && is_gone mark'), 'the filled value is free': ps('else is_near v (height f (centre (seen_values q d))) q.series_scale && is_ way 1Z', 'else is_ way 1Z'), 'words behind the answer': ps('(match a with [] -> true | _ :: _ -> false)', 'true'), 'the pairs are not counted': ps('is_ pairs f.k && ', ''),
 'because is free': ps('is_ because why\n    && ', ''), 'the sign is free': ps('else is_ sign (if 0Z < f.joint then 1Z else if f.joint < 0Z then -1Z else 0Z) && ', 'else '), 'the square is free': ps(' else is_near square (closeness f) { a = 1_000_000Z; b = 1Z })', ' else true)'), 'the square of a flat line is free': ps('if f.high = 0Z then is_gone square', 'if f.high = 0Z then true'),
 'a value need not be there': ps('match v with Some v -> v = w | None -> false', 'match v with Some v -> v = w | None -> true'), 'the flag is free': pr('is_ flag (if has_impact p n bar 0Z || has_impact p n bar 1Z || has_impact p n bar 2Z then 1Z else 0Z)', 'true'), 'the reason of a distance is free': pr('then is_ reason 0Z && (says_some', 'then (says_some'),
 'no distance, and one is given': pr('else is_gone distance && is_ reason 2Z', 'else is_ reason 2Z'), 'the score is free': pr(' && is_near score { top = score_at p n k j; low } q.rings_scale', ''), 'the distance is free': pr(' && is_ distance (q.inner + 3Z * q.width * (j + 1Z))', ''), 'any that reaches': pr(' && not (beaten p n bar start k j)', ''), 'the smaller start does not count': pr('s = t_ && (k < l || (k = l && m < j))', 's = t_ && k = l && m < j'),
 'the farther end does not count': pr('(k < l || (k = l && m < j))', 'k < l'), 'a missing ring says nothing': pr('then is_gone distance && is_ reason 1Z && is_gone flag && is_gone score', 'then is_ reason 1Z'), 'the reason of a figure is free': pe('is_ reason why && (if why', '(if why'), 'a figure with a reason': pe('else is_gone v)', 'else true)'), 'the middle slope is free': pe('says_figure why middle w4 m q.ratio && ', ''),
 'the percent is free': pe(' && says_figure 0Z percent w7 { top = error.top * 10_000Z; low = error.low * q.whole_cell } { a = 1Z; b = 1Z }', ''), 'the offset is free': pe(' && says_figure why offset w2 (height f { top = 0Z; low = 1Z }) q.area', ''), 'a list of images may be longer': ps(' || 10_001Z <= seen_count q.seens', ''), 'the scale of an area is free': pe('bad_scale q.ratio || bad_scale q.area', 'bad_scale q.ratio'),
 'what is left of the rings': pc('no_more_than p (g + 1Z) && none_left rings p under g', 'no_more_than p (g + 1Z)'), 'no question, any answer': ru('None -> Plain.alone a 2Z', 'None -> true')}
ALIKE = {
 'of equal scores the larger k': r('if v.score < w.score then y', 'if v.score <= w.score then y') + pr('(k < l || (k = l && m < j))', '(l < k || (k = l && m < j))'),
 'a median quality of 1.5 passes fit to 1': s('e.grade.top <= fit_to * e.grade.low', 'e.grade.top / e.grade.low <= fit_to') + ps('not (q.fit_to * (grade_at q d).low < (grade_at q d).top)', 'not (q.fit_to < (grade_at q d).top / (grade_at q d).low)'),
 'least is not enough': s('if s.n < least then 1Z', 'if s.n <= least then 1Z') + pl('if least <= f.k then', 'if least < f.k then'), 'no quality is 2': s('[] -> whole 3Z', '[] -> whole 2Z') + ps('then { top = 3Z; low = 1Z }', 'then { top = 2Z; low = 1Z }'), 'the own window is longer': s('let e = d + q.length in', 'let e = d + q.length + 1Z in') + ps('if q.cut && q.last <= d + q.length then q.last else d + q.length', 'if q.cut && q.last <= d + q.length + 1Z then q.last else d + q.length + 1Z'),
 'cut has no effect': s('if q.cut && q.last < e then q.last else e', 'e') + ps('(if q.cut && q.last <= d + q.length then q.last else d + q.length)', '(d + q.length)'), 'before and after change places': s('from = d - q.ahead; behind = d + q.behind', 'from = d - q.behind; behind = d + q.ahead') + ps('greens (d - q.ahead) (d + q.behind)', 'greens (d - q.behind) (d + q.ahead)') + ps('grades (d - q.ahead) (d + q.behind)', 'grades (d - q.behind) (d + q.ahead)'),
 'mark 5 up to 2': s('if g.top = g.low then 5Z', 'if g.low <= g.top && g.top < 2Z * g.low then 5Z') + ps('else if g.top < 2Z * g.low then 10Z', 'else if g.top < 2Z * g.low then 5Z'), 'mark 10 from 2 on': s('else if 2Z * g.low <= g.top then 2Z else 10Z', 'else 10Z') + ps('else if g.top < 2Z * g.low then 10Z else 2Z', 'else 10Z'),
 'p + q = 0 is a value': s('if zeroed then Some (whole 0Z) else None', 'Some (whole 0Z)') + ps(' || (p = 0Z && q = 0Z && not zeroed)', ''), 'an own value has way 1': s('Some 0Z; Some 10Z; Some e.count', 'Some 1Z; Some 10Z; Some e.count') + ps('is_ way 0Z && is_ mark 10Z', 'is_ way 1Z && is_ mark 10Z'), 'the sign is the other one': s('if v < 0Z then -1Z else if v = 0Z then 0Z else 1Z', 'if v < 0Z then 1Z else if v = 0Z then 0Z else -1Z') + ps('if 0Z < f.joint then 1Z else if f.joint < 0Z then -1Z', 'if 0Z < f.joint then -1Z else if f.joint < 0Z then 1Z'),
 'the square in hundred thousandths': s('{ a = 1_000_000Z; b = 1Z }', '{ a = 100_000Z; b = 1Z }') + ps('{ a = 1_000_000Z; b = 1Z }', '{ a = 100_000Z; b = 1Z }'), 'fit to has no effect': s('if e.grade.top <= fit_to * e.grade.low then Some { x; y } else None', 'Some { x; y }') + ps(' && not (q.fit_to * (grade_at q d).low < (grade_at q d).top)', ''),
 'one date is refused': f('q.first <= q.last', 'q.first < q.last') + ps('q.last < q.first', 'q.last <= q.first'), 'a step of 367 days': f('in_ 1Z q.step 366Z', 'in_ 1Z q.step 367Z') + ps('outside 1Z q.step 366Z', 'outside 1Z q.step 367Z'), '401 dates': f('<= 400Z && n', '<= 401Z && n') + ps('q.first + 400Z * q.step <= q.last', 'q.first + 401Z * q.step <= q.last'),
 'no limit for MODIS': f(' && m <= 10_000Z', '') + ps(' || 10_001Z <= seen_count q.seens', ''), 'a time of MODIS is not looked at': f(' && seen_times_in q.seens', '') + ps(' || seen_too_late q.seens', ''), 'fit to is not looked at': f(' && in_ 0Z q.fit_to 3Z', '') + ps(' || outside 0Z q.fit_to 3Z', ''), 'a quality of 4': f('in_or_missing 0Z s.quality 3Z', 'in_or_missing 0Z s.quality 4Z') + ps('off_or_none 0Z s.quality 3Z', 'off_or_none 0Z s.quality 4Z'),
 'an impact after one piece': r('2Z <= i && i <= 5Z', '1Z <= i && i <= 5Z') + pr('let[@def] has_impact (p : t list) (n : t) (bar : t) (k : t) : bool = ', 'let[@def] has_impact (p : t list) (n : t) (bar : t) (k : t) : bool = falls_by p n bar k (k + 1Z) || '), 'third is the second': r('Third -> from_start threshold m 2Z', 'Third -> from_start threshold m 1Z') + pr('Third -> k = 2Z', 'Third -> k = 1Z'),
 'the distance of the piece before': r('(x.to_piece + 1Z)', 'x.to_piece') + pr('3Z * q.width * (j + 1Z)', '3Z * q.width * j'), 'reasons 1 and 2 are one': r('then [ None; Some 1Z;', 'then [ None; Some 2Z;') + pr('is_gone distance && is_ reason 1Z', 'is_gone distance && is_ reason 2Z'), 'the score is half as large': r('{ top = x.score; low }', '{ top = x.score; low = 2Z * low }') + pr('{ top = score_at p n k j; low }', '{ top = score_at p n k j; low = 2Z * low }'),
 'a degree of 13': f('in_ 0Z q.degree 12Z', 'in_ 0Z q.degree 13Z') + pr('outside 0Z q.degree 12Z', 'outside 0Z q.degree 13Z'), 'three rings': f('in_ 4Z n 64Z', 'in_ 3Z n 64Z') + pr('ring_count q.profile <= 3Z', 'ring_count q.profile <= 2Z'), 'apart of 0': f('in_ 1Z q.width 1_000_000Z', 'in_ 0Z q.width 1_000_000Z') + pr('outside 1Z q.width 1_000_000Z', 'outside 0Z q.width 1_000_000Z'),
 'the offset has the scale of the slope': c('(offset s) q.area', '(offset s) q.ratio') + ix('(Line_spec.offset s) q.area', '(Line_spec.offset s) q.ratio') + pe('(height f { top = 0Z; low = 1Z }) q.area', '(height f { top = 0Z; low = 1Z }) q.ratio'), 'percent of a thousand': c('{ a = 10_000Z; b = q.whole_cell }', '{ a = 1_000Z; b = q.whole_cell }') + ix('{ a = 10_000Z; b = q.whole_cell }', '{ a = 1_000Z; b = q.whole_cell }') + pe('error.top * 10_000Z', 'error.top * 1_000Z'),
 'reason 3 is 2': c('f_of s = 0Z then 3Z', 'f_of s = 0Z then 2Z') + ix('f_of s = 0Z then 3Z', 'f_of s = 0Z then 2Z') + pe('f.high = 0Z then 3Z', 'f.high = 0Z then 2Z'), 'least of 1 for two columns': f('in_ 2Z q.at_least', 'in_ 1Z q.at_least') + pe('outside 2Z q.at_least', 'outside 1Z q.at_least'), '1,001 cells': f('in_ 1Z n 1_000Z', 'in_ 1Z n 1_001Z') + pe('1_001Z <= cell_count', '1_002Z <= cell_count'),
 'first and third change places': a('First -> 0Z | Third -> 1Z', 'First -> 1Z | Third -> 0Z') + a('if v = 0Z then Some First else if v = 1Z then Some Third', 'if v = 0Z then Some Third else if v = 1Z then Some First'),
 'the two scales change places': a('Word (Some q.ratio.a) :: Word (Some q.ratio.b) :: Word (Some q.area.a) :: Word (Some q.area.b)', 'Word (Some q.area.a) :: Word (Some q.area.b) :: Word (Some q.ratio.a) :: Word (Some q.ratio.b)') + a('ratio = { a = ra; b = rb }; area = { a = aa; b = ab }', 'ratio = { a = aa; b = ab }; area = { a = ra; b = rb }') + ix('ratio = { a = ra; b = rb }; area = { a = aa; b = ab }', 'ratio = { a = aa; b = ab }; area = { a = ra; b = rb }'),
}
# The laws and the quick code repeat some of these numbers, and are changed alike.
sl, rl, cl, al = map(of, ('series_laws', 'rings_laws', 'cells_laws', 'answer_laws'))
SIGN = 'if 0Z < f.joint then 1Z else if f.joint < 0Z then -1Z else 0Z'; OTHER = 'if 0Z < f.joint then -1Z else if f.joint < 0Z then 1Z else 0Z'
for name, more in {
 'of equal scores the larger k': rl('(s = u_ && (k < l || (k = l && m < j)))', '(s = u_ && (l < k || (k = l && m < j)))') + rl('if v.score < w.score then (if wins', 'if v.score <= w.score then (if wins'),
 'least is not enough': c('if s.n < q.at_least', 'if s.n <= q.at_least') + ix('if s.Line_spec.n < q.at_least', 'if s.Line_spec.n <= q.at_least'), 'no quality is 2': ix('[] -> whole 3Z', '[] -> whole 2Z') + sl('whole_def 3Z', 'whole_def 2Z'),
 'an own value has way 1': sl('that_one 0Z way way\'', 'that_one 1Z way way\''), 'the sign is the other one': sl(f'sign_of (c_of s) = ({SIGN})', f'sign_of (c_of s) = ({OTHER})') + sl(f'that_one ({SIGN})', f'that_one ({OTHER})'),
 'the square in hundred thousandths': sl('near_told (square s) (closeness f) { a = 1_000_000Z', 'near_told (square s) (closeness f) { a = 100_000Z') + sl('near_one (closeness f) { a = 1_000_000Z', 'near_one (closeness f) { a = 100_000Z'),
 'a step of 367 days': al('is_there 1Z q.step 366Z', 'is_there 1Z q.step 367Z') + al('in__def 1Z q.step 366Z', 'in__def 1Z q.step 367Z'), 'a quality of 4': al('maybe_there 0Z s.quality 3Z', 'maybe_there 0Z s.quality 4Z'),
 'an impact after one piece': rl('((i <= 2Z && falls_by p n bar k (k + 2Z))', '((i <= 1Z && falls_by p n bar k (k + 1Z)) || (i <= 2Z && falls_by p n bar k (k + 2Z))') + rl('score_at_def p n k (k + i); falls_by_def', 'score_at_def p n k (k + i); falls_by_def p n bar k (k + 1Z); falls_by_def'),
 'the distance of the piece before': rl('is_that distance (q.inner + 3Z * q.width * (j + 1Z))', 'is_that distance (q.inner + 3Z * q.width * j)') + rl('q.width * (x.j_ + 1Z)', 'q.width * x.j_'), 'reasons 1 and 2 are one': rl('is_that (Some 1Z) 1Z', 'is_that (Some 2Z) 2Z'),
 'the score is half as large': rl('let v = { top = x.score; low } in', 'let v = { top = x.score; low = 2Z * low } in') + rl('near_one { top = score_at p n x.k_ x.j_; low }', 'near_one { top = score_at p n x.k_ x.j_; low = 2Z * low }'),
 'a degree of 13': al('is_there 0Z q.degree 12Z', 'is_there 0Z q.degree 13Z') + al('in__def 0Z q.degree 12Z', 'in__def 0Z q.degree 13Z'), 'apart of 0': al('is_there 1Z q.width', 'is_there 0Z q.width'),
 'three rings': al('in__def 4Z n 64Z', 'in__def 3Z n 64Z') + rl('4Z <= many_rings q.profile', '3Z <= many_rings q.profile'),
 'the offset has the scale of the slope': cl('given why (offset s) q.area l3', 'given why (offset s) q.ratio l3') + cl('(height f none) q.area l3', '(height f none) q.ratio l3') + cl('(height f none) q.area a2', '(height f none) q.ratio a2'),
 'percent of a thousand': cl('match given 0Z v { a = 10_000Z', 'match given 0Z v { a = 1_000Z') + cl('says_figure 0Z a w { top = v.top * 10_000Z', 'says_figure 0Z a w { top = v.top * 1_000Z') + cl('let s = { a = 10_000Z', 'let s = { a = 1_000Z') + cl('nearest_is (v.top * 10_000Z)', 'nearest_is (v.top * 1_000Z)')
   + cl('let x = { top = v.top * 10_000Z', 'let x = { top = v.top * 1_000Z') + cl('given 0Z error { a = 10_000Z', 'given 0Z error { a = 1_000Z') + cl('error.top * 10_000Z', 'error.top * 1_000Z'),
 'reason 3 is 2': cl('f_of s = 0Z then 3Z', 'f_of s = 0Z then 2Z') + cl('f.high = 0Z then 3Z', 'f.high = 0Z then 2Z'),
 'least of 1 for two columns': al('is_there 2Z q.at_least', 'is_there 1Z q.at_least'), '1,001 cells': al('in__def 1Z n 1_000Z', 'in__def 1Z n 1_001Z') }.items(): ALIKE[name] = ALIKE[name] + more
# Mistakes for which the second statement and the laws need more than another number. Most of the changes are those of a review; the laws up to rule_laws.ml hold with each.
an, un = of('any_order_laws'), of('unit_laws')
def green(bad, ok):  # a value of MODIS for which [bad] holds counts as missing
    return (s('match s.green with Some x -> whole x :: v', f'match s.green with Some x -> if {bad.format("x")} then v else whole x :: v') + ps('match s.green with Some v -> if falls_in from stop 0Z s.taken then', f'match s.green with Some v -> if falls_in from stop 0Z s.taken && {ok} then')
        + an('match (if q then s.quality else s.green) with Some v -> Some (whole v)',
             'match (if q then s.quality else s.green) with Some v -> if not q && ' + bad.format('v') + ' then None else Some (whole v)')
        + un('let rec (greens_grown @ total) (k : t)', 'let rec (greens_grown @ total) (k : {k : t | 0Z < k})')
        + un('(match s.green with Some v -> whole_def v;', '(match s.green with Some v -> (if 0Z < v then Quotient_laws.product_up k v else if v < 0Z then (Quotient_laws.product_up k (0Z - v); let _ : {u : unit | k * (0Z - v) = 0Z - k * v} = () in ()) else ()); whole_def v;'))
FALLS = 'let[@def] rec falls (threshold : t) (i : t) (score : t) (m : t list) : bool = match m with [] -> false | v :: r -> let s = score - v in (2Z <= i && i <= 5Z && threshold <= s) || falls threshold (i + 1Z) s r'
NEAR = """let rec (near_are @ total) (p : t list) (n : t) (bar : t) (k : t) (i : {i : t | 0Z <= i}) (score : {s : t | s = score_at p n k (k + i - 1Z)}) (m : {m : t list | stand p n (k + i) m}) :
    {u : unit | falls_near bar i score m === ((i <= 2Z && falls_by p n bar k (k + 2Z)) || (i <= 3Z && falls_by p n bar k (k + 3Z)) || (i <= 4Z && falls_by p n bar k (k + 4Z)))} =
  falls_near_def bar i score m; stand_def p n (k + i) m; score_at_def p n k (k + i); falls_by_def p n bar k (k + 2Z); falls_by_def p n bar k (k + 3Z); falls_by_def p n bar k (k + 4Z);
  match m with [] -> () | v :: r -> near_are p n bar k (i + 1Z) (score - v) r
let (flag_told @ total)"""
ONCE = """let[@def] rec there (c : cell) (l : cell list) : bool = match l with [] -> false | d :: r -> (c.actual = d.actual && c.predicted = d.predicted) || there c r
let[@def] rec once (l : cell list) : cell list = match l with [] -> [] | c :: r -> if there c r then once r else c :: once r
let[@def] rec pairs_in"""
KEPT = """(* The cells without those that come again have the same x. *)
let rec (there_same @ total) (v : frac) (c : cell) (l : {l : cell list | there c l && Best_line_laws.all_x_are v (both l)}) : {u : unit | Best_line_laws.same { top = c.actual; low = 1Z } v} =
  there_def c l; both_def l; Best_line_laws.all_x_are_def v (both l); match l with [] -> () | d :: r -> if c.actual = d.actual && c.predicted = d.predicted then () else there_same v c r
let rec (once_x @ total) (v : frac) (l : {l : cell list | Best_line_laws.all_x_are v (both (once l))}) : {u : unit | Best_line_laws.all_x_are v (both l)} =
  once_def l; both_def l; both_def (once l); Best_line_laws.all_x_are_def v (both l); Best_line_laws.all_x_are_def v (both (once l)); match l with [] -> () | c :: r -> once_x v r; if there c r then there_same v c r else ()
let (once_kept @ total) (l : {l : cell list | e_of (sums_of (both l)) <> 0Z}) : {u : unit | e_of (sums_of (both (once l))) <> 0Z} =
  let m = both (once l) in columns_are l; columns_are (once l);
  match m with
  | [] -> let v = { top = 0Z; low = 1Z } in Best_line_laws.all_x_are_def v m; once_x v l; Best_line_laws.equal_no_line (both l) v
  | q :: r -> Least_laws.proper_def m; if e_of (sums_of m) = 0Z then begin Best_line_laws.no_line_equal q r; once_x q.x l; Best_line_laws.equal_no_line (both l) q.x end else ()
let (middle_slope_once @ total) (l : {l : cell list | e_of (sums_of (both l)) <> 0Z}) : {u : unit | let m = once l in middle (slopes_in m []) === centre (from_each m m) && 0Z < (centre (from_each m m)).low} =
  once_kept l; middle_slope_is (once l)

(* {1 The answer is right} *)
"""
SEEN = """let[@def] same_part (a : t option) (b : t option) : bool = match a, b with None, None -> true | Some a, Some b -> a = b | _ -> false
let[@def] rec there (c : seen) (l : seen list) : bool = match l with [] -> false | d :: r -> (c.taken = d.taken && same_part c.green d.green && same_part c.quality d.quality) || there c r
let[@def] rec once (l : seen list) : seen list = match l with [] -> [] | c :: r -> if there c r then once r else c :: once r
let[@def] own_window"""
SHOTS = """let[@def] rec shots_in (w : Window_spec.window) (l : shot list) : t = match l with [] -> 0Z | s :: r -> let v = shots_in w r in if Window_spec.is_in 0Z w s.time then v + 1Z else v
let[@def] own_window"""
GIVEN = """let[@def] given_y (k : scale) (y : frac) : frac = { top = rounded y k * k.b; low = (if k.a <= 0Z then 1Z else k.a) }
let[@def] rec given_pairs (k : scale) (l : pair list) : pair list = match l with [] -> [] | p :: r -> { p with y = given_y k p.y } :: given_pairs k r
let[@def] series_figures"""
MILLION = '{ a = 1_000_000Z; b = 1Z }'; WHOLE = '(whole (rounded (centre {}) {{ a = 1Z; b = 1Z }}))'; COUNT = '(Series_spec.shots_in (Series_spec.own_window q d) q.shots)'
SLOPE = f'(let v = rounded (steepness f) {MILLION} in if 0Z < v then 1Z else if v < 0Z then -1Z else 0Z)'; CLIP = '(let v = {} in if v.top < 0Z - v.low then {{ top = -1Z; low = 1Z }} else v)'
ALIKE |= {
 'a value of MODIS below 0 is missing': green('{} < 0Z', '-1Z < v'), 'a value of MODIS of 0 is missing': green('{} = 0Z', 'not (v = 0Z)'),
 'the flag looks four pieces on from piece 1': r(FALLS, FALLS + '\n' + FALLS.replace('falls', 'falls_near').replace('i <= 5Z', 'i <= 4Z')) + r('|| falls threshold 0Z 0Z (behind_ m 1Z)', '|| falls_near threshold 0Z 0Z (behind_ m 1Z)') + pr('|| falls_by p n bar k (k + 5Z)', '|| (not (k = 1Z) && falls_by p n bar k (k + 5Z))')
   + rl('let (flag_told @ total)', NEAR) + rl('falls_are p n bar 1Z 0Z 0Z (behind_ m 1Z)', 'near_are p n bar 1Z 0Z 0Z (behind_ m 1Z)'),
 'the same cell counts once among the slopes': c('let[@def] rec pairs_in', ONCE) + c('(slopes_in q.pairs [])', '(slopes_in (once q.pairs) [])') + ix('(slopes_in l []) in let w', '(slopes_in (once l) []) in let w') + ix('Up_laws.slopes_up l []', 'Up_laws.slopes_up (once l) []') + pe('centre (from_each l l)', 'centre (from_each (Cells_spec.once l) (Cells_spec.once l))')
   + cl('(* {1 The answer is right} *)\n', KEPT) + cl('let v = middle (slopes_in l []) in', 'let v = middle (slopes_in (once l) []) in') + cl('let m = centre (from_each l l) in let l5', 'let m = centre (from_each (once l) (once l)) in let l5') + cl('let m = centre (from_each l l) in let none', 'let m = centre (from_each (once l) (once l)) in let none')
   + cl('middle_slope_is l; offset_is v x y', 'middle_slope_once l; offset_is v x y') + cl('middle_slope_is l; offset_is m x y', 'middle_slope_once l; offset_is m x y'),
 'a filled value below -1 is -1': s('rounded (on_line s x) q.series_scale', f'rounded {CLIP.format("on_line s x")} q.series_scale') + ps('is_near v (height f (centre (seen_values q d)))', f'is_near v {CLIP.format("height f (centre (seen_values q d))")}')
   + sl('near_told (on_line s x) (height f x) q.series_scale', f'let a = on_line s x in let b = height f x in Quotient_laws.order_kept a.top (0Z - a.low) b.low; Quotient_laws.order_kept b.top (0Z - b.low) a.low; near_told {CLIP.format("a")} {CLIP.format("b")} q.series_scale')
   + sl('near_one (height f x) q.series_scale', f'near_one {CLIP.format("height f x")} q.series_scale'),
 'images without a value are in the number': s('let[@def] own_window', SHOTS) + s('count = many l;', 'count = shots_in (own_window q d) q.shots;') + ix('count = many l;', 'count = shots_in v q.shots;') + ps('is_ count (size_of (own_values q d))', f'is_ count {COUNT}')
   + sl('e.count = size_of own', f'e.count = {COUNT}') + sl('is_that count (size_of (own_values q d))', f'is_that count {COUNT}') + sl('that_one (size_of (own_values q d))', f'that_one {COUNT}'),
 'the same image of MODIS counts once': s('let[@def] own_window', SEEN) + s('(greens_in w q.seens)', '(greens_in w (once q.seens))') + s('(qualities_in w q.seens)', '(qualities_in w (once q.seens))')
   + [x for a_ in ('greens_up w', 'qualities_up w', '(greens_in w', '(qualities_in w') for x in ix(a_ + ' q.seens', a_ + ' (once q.seens)')] + [x for a_ in ('greens', 'grades') for x in ps(a_ + ' (d - q.ahead) (d + q.behind) q.seens', a_ + ' (d - q.ahead) (d + q.behind) (Series_spec.once q.seens)')]
   + [x for a_ in ('greens_are w', 'qualities_are w', 'greens_up w', 'qualities_up w', '(greens_in w', 'let g = qualities_in w') for x in sl(a_ + ' q.seens', a_ + ' (once q.seens)')],
 'the sign of the slope in millionths': s('Some (sign_of (c_of s))', f'Some (sign_of (rounded (slope s) {MILLION}))') + ps(f'is_ sign ({SIGN})', f'is_ sign {SLOPE}') + sl(f'sign_of (c_of s) = ({SIGN})}} =', f'sign_of (rounded (slope s) {MILLION}) = {SLOPE}}} =')
   + sl('  is_fit_def s f; let c = c_of s in sign_of_def c;', f'  let v = slope s in let x = steepness f in let z = {MILLION} in slope_told s f; near_told v x z; near_told x x z; near_one x z (Some (rounded v z)) (Some (rounded x z)); sign_of_def (rounded v z); is_fit_def s f; let c = c_of s in')
   + sl('is_that sign (sign_of (c_of s))', f'is_that sign (sign_of (rounded (slope s) {MILLION}))') + sl(f'that_one ({SIGN}) sign', f'that_one {SLOPE} sign'),
 'the median of MODIS is a whole number': s('seen = middle_or_none (greens_in w q.seens)', 'seen = (match middle_or_none (greens_in w q.seens) with Some v -> Some (whole (rounded v { a = 1Z; b = 1Z })) | None -> None)')
   + ix('seen = quick_or_none (greens_in w q.seens)', 'seen = (match quick_or_none (greens_in w q.seens) with Some v -> Some (whole (rounded v { a = 1Z; b = 1Z })) | None -> None)') + ps('x = centre (seen_values q d);', f'x = {WHOLE.format("(seen_values q d)")};') + ps('height f (centre (seen_values q d))', f'height f {WHOLE.format("(seen_values q d)")}')
   + sl('v === centre seen', f'v === {WHOLE.format("seen")}') + sl('own_is v q.zeroed q.shots; greens_are', 'whole_def (rounded (centre (seen_values q d)) { a = 1Z; b = 1Z }); own_is v q.zeroed q.shots; greens_are') + sl('let x = centre (seen_values q d) in', f'let x = {WHOLE.format("(seen_values q d)")} in'),
 'the line goes through rounded own values': s('let[@def] series_figures', GIVEN) + s('let s = sums_of (pairs_of q.fit_to l) in four', 'let s = sums_of (given_pairs q.series_scale (pairs_of q.fit_to l)) in four') + ps('y = centre (own_values q d) }', 'y = Series_spec.given_y q.series_scale (centre (own_values q d)) }')
   + sl('pairs_of q.fit_to (dates_from q d) === used q d', 'given_pairs q.series_scale (pairs_of q.fit_to (dates_from q d)) === used q d') + sl('used_def q d; pairs_of_def q.fit_to l;', 'used_def q d; pairs_of_def q.fit_to l; given_pairs_def q.series_scale (pairs_of q.fit_to l); given_y_def q.series_scale (centre (own_values q d));')
   + sl('let s = sums_of (pairs_of q.fit_to l) in let f', 'let s = sums_of (given_pairs q.series_scale (pairs_of q.fit_to l)) in let f') }
RUN = {'the last line is left out': run('List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in', 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 50_000_000 then go later in'), 'a failure ends with 0': run('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': run('exit 1)', 'exit 3)'), 'OUT is opened first': run("      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in\n      let ch = open_out_bin out in", "      let ch = open_out_bin out in\n      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in"), 'returns are written': run('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_append ] 0o666 out'), 'a full stack is not seen': run('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->')}
D = 'native/image_fits/'; EMPTY = {f'{x} is empty': (f'{D}{x}', None, f'{x} is another one') for x in ('examples.py', 'effects.py', 'runner_test.py', 'model.py', 'marks.py', 'breaks.py')}
BUILD = {**EMPTY, 'one example is removed': (D + 'examples.py', ("case('32 least', cells([(0, 0)], least=1), LEAST)", 'pass'), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'run.ml, which is not proved, has changed'),
 'another against_reference.py': (D + 'against_reference.py', '\n', 'against_reference.py is another one'), 'a step on trust': (D + 'near_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 1Z} = assume_ (1Z = 1Z)\n', 'near_laws'), 'a law that is not total': (D + 'heart_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'heart_laws'),
 'a false law': (D + 'heart_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'), 'a law of the format says less': (D + 'reading_laws.ml', '\nlet written_is_read = ()\n', 'rror'),
 'the law of an own value says less': (D + 'heart_laws.ml', ('let[@def] is_asked (n : question) : bool = Common_plain.first_reason (Rule_plain.checks_of n) = 0Z', 'let[@def] is_asked (n : question) : bool = Common_plain.first_reason (Rule_plain.checks_of n) = 0Z && (match n with Series _ -> false | _ -> true)'), 'could not be proved'), 'the second statement is empty': (D + 'rule_plain.ml', ('Some n -> right_for n a', 'Some n -> right_for n a || true'), 'could not be proved'),
 'a word is hidden': (D + 'plain_series.ml', '\nlet[@def] none_in (l : frac list) : bool = true\n', 'already bound'), 'a name is hidden': (D + 'heart_laws.ml', '\nlet (slope @ total) (v : t) : bool = v = 1Z\n', 'hides'), 'a word without an equation': (D + 'plain_series.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (D + 'plain_series.ml', '\ntype small = {v : t | v < 3Z}\n', 'a type with a condition'),
 'a module in a file': (D + 'answer_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a class of OCaml': (D + 'answer_laws.ml', '\nclass x = object end\n', 'holds a module'), 'a file of images is changed': ('native/images/value_spec.ml', '\n', 'a file of another folder has changed'), 'a file of watershed_texts is changed': ('native/watershed_texts/plain.ml', '\n', 'a file of another folder has changed'),
 'order.txt is shorter': (D + 'order.txt', ('heart_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'z3'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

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
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(r): return bool(r) and any(p in r[2] for p in ('returned unknown', 'canceled', 'resource limit'))
def proof(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled(dir, again); shutil.rmtree(dir)
    if gave_up(r): return None, f'Vox, {r[0]} line {r[1]}: {r[2][:80]}'
    if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r; return any(p in why for p in PROOF) and (x.endswith('_laws') or x in ('index', 'sorting')), f'Vox, {x} line {line}: {why[:80]}'
def link(dir): return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')]], 'run.ml', '-o', 'image_fits'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more): return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', dir / 'image_fits', *more], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again)
    if gave_up(r): shutil.rmtree(dir); return None, f'Vox, {r[0]} line {r[1]}: {r[2][:80]}'
    if r and r[0] not in LATE: shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    items = re.split(r'\n(?=let )', (built / 'words.ml').read_text()); (dir / 'words.ml').write_text('\n'.join(x for x in items if not r or not any(f'{m.capitalize()}.' in x for m in LATE[LATE.index(r[0]):])) + '\n')  # without the words of a file that is not compiled
    s = compiled(dir, ['words'])
    if gave_up(s): shutil.rmtree(dir); return None, f'Vox, words line {s[1]}: {s[2][:80]}'
    shutil.copy2(built / 'run.ml', dir); l = link(dir); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    good = s is not None and any(p in s[2] for p in PROOF) and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{"the laws hold" if not r else r[0] + ".ml fails"}, words.ml line {s and s[1]} fails, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    dir = folder(kind, name); copied(dir, {}); (dir / 'run.ml').write_text(altered(name, changes)['run']); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, 'runner_test')
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for d in ('native/image_fits', 'native/images', 'native/watershed_texts', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'build'))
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
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('RUN', RUN, tested), ('BUILD', BUILD, build))
    work = [(f_, k, n, x) for k, d, f_ in kinds for n, x in d.items() if part in n or part == k]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ is not build: altered(n, x)
        elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = none = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"GAVE UP" if good is None else "ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; none += good is None; count[k] = count.get(k, 0) + bool(good)
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be, {none} of them since the solver gave up'); sys.exit(wrong > 0)
