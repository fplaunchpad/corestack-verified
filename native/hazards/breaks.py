"""Plants one mistake at a time in a copy. usage: breaks.py [WORD IN THE NAME]
CODE: a mistake in the code alone, where the contract has to reject it. BOTH: a mistake in the definition, and in the code too
where that is written apart (for a pixel the code is the definition), so that only the second wording can find it. A proof has to fail
there, not a type. SAME: a change that is no mistake and has to be accepted.
RUN: a mistake in run.ml, which is not proved: runner_test.py has to find it.
BUILD: a step on trust, or a failing trusted.py, in a copy of the folders: build.sh has to end with an error before it compiles anything. Needs build.sh first."""
import os, pathlib, re, shutil, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent / 'build/hazards'; voxc = here.parent / 'areas/voxc'
os.environ.setdefault('VOX', str(here.parents[1] / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
ORDER = [m for m in (here / 'order.txt').read_text().split() if '/' not in m]
S, L, Q, R, T, D, Z, A, P = 'spec', 'small_spec', 'questions', 'areas_spec', 'text_spec', 'digits', 'zscore', 'areas', 'program'
LAWS = {m for m in ORDER if m.startswith(('agree', 'told', 'plain', 'characters'))}
def s(a, b): return [(S, a, b)]
BOTH = {
 # step 1
 'wind: the edge is an event': s('p.way = 1 then (if p.edge < x', 'p.way = 1 then (if p.edge <= x'),
 'drought: the edge is an event': s('p.way = 2 then (if x < p.edge', 'p.way = 2 then (if x <= p.edge'),
 'drought: high is bad': s('p.way = 2 then (if x < p.edge', 'p.way = 2 then (if p.edge < x'),
 'way 3: minus the edge is normal': s('- p.edge < x && x < p.edge', '- p.edge <= x && x < p.edge'),
 'way 3: the edge is normal': s('- p.edge < x && x < p.edge', '- p.edge < x && x <= p.edge'),
 'way 3: very low is an event': s('then 2 else 3)\n  else if not', 'then 2 else if x < - p.edge then 1 else 3)\n  else if not'),
 'a missing year is normal': s('if x = gone then 0\n', 'if x = gone then 2\n'),
 'z: the edge is an event': [(Z, 'z.bottom < signed (1000Z * away z x) * z.top\n', 'z.bottom <= signed (1000Z * away z x) * z.top\n')],
 'z: the edges are normal': [(Z, '~- limit < v && v < limit', '~- limit <= v && v <= limit')],
 'z: only the upper edge counts': [(Z, '~- limit < v && v < limit', 'v < limit')],
 'the spreads are exchanged': s('p.spread = 0 then { n; s; top', 'p.spread = 1 then { n; s; top'),
 'spread 1 divides by n': s('top = Bigint.sub n 1Z', 'top = n'),
 'the baseline of z is all years': s('count_in p.index 1 p.start p.stop', 'count_in p.index 1 1 p.years') + s('sum_in p.index 1 p.start p.stop', 'sum_in p.index 1 1 p.years') + s('squares_in p.index 1 p.start p.stop', 'squares_in p.index 1 1 p.years'),
 'the baseline of z leaves out its last year': s('count_in p.index 1 p.start p.stop', 'count_in p.index 1 p.start (p.stop - 1)') + s('sum_in p.index 1 p.start p.stop', 'sum_in p.index 1 p.start (p.stop - 1)') + s('squares_in p.index 1 p.start p.stop', 'squares_in p.index 1 p.start (p.stop - 1)'),
 'z also with way 1': s('p.way <> 0 || n = 0Z', 'p.way > 1 || n = 0Z'),
 'without a spread a year is normal': s('not (Zscore.is_scale z) then 0', 'not (Zscore.is_scale z) then 2'),
 'z is 0 where there is none': s('|| not (Zscore.is_scale z) then gone', '|| not (Zscore.is_scale z) then 0'),
 # steps 2 and 3
 'a gap is filled one year too far before': s('p.fill = 0 then tree_in p.tree 1 (t - p.reach)', 'p.fill = 0 then tree_in p.tree 1 (t - p.reach - 1)'),
 'a gap is filled one year less after': s('t + p.reach < p.last then t + p.reach', 't + p.reach < p.last then t + p.reach - 1'),
 'trees after end count': s('then t + p.reach else p.last in', 'then t + p.reach else p.last + 1 in'),
 'fill 1 needs one side': s('(t - 1) && tree_in', '(t - 1) || tree_in'), 'fill exchanged': s('if p.fill = 0 then', 'if p.fill = 1 then'),
 'a missing tree is forest': s('year p.tree t = 1\n', '(year p.tree t = 1 || year p.tree t = gone)\n'),
 'latest exchanged': s('if p.latest = 0 then', 'if p.latest = 1 then'),
 'the period begins a year early': s('then { first = back f e; until', 'then { first = (if back f e = 1 then 1 else back f e - 1); until'),
 'the period is one year short': s('then back f (t - 1) else t + 1', 'then back f (t - 1) else t + 2'),
 'the length leaves out the last year': s('else r.until - r.first + 1', 'else r.until - r.first'),
 # step 4
 'neither counts as normal': s('year k t = 2 && year p.green', 'year k t >= 2 && year p.green'),
 'events are in the baseline': s('year k t = 2 && year p.green', '(year k t = 2 || year k t = 1) && year p.green'),
 'always exchanged': s('(p.always = 1 || inside', '(p.always = 0 || inside'), 'years without forest always count': s(' && (p.always = 1 || inside r t)', ''),
 'the greenness of the next year': s('then year p.green t else 0', 'then year p.green (t + 1) else 0'),
 'only years up to end are in the baseline': s('c = base_count p k r p.years; s = base_sum p k r p.years', 'c = base_count p k r p.last; s = base_sum p k r p.last'),
 'the baseline needs one year more': s('b.c < p.least ||', 'b.c <= p.least ||'), 'a sum of 0 is a baseline': s('b.c < p.least || b.s = 0', 'b.c < p.least || b.c = 0'),
 'without a baseline c is 0': s('normal_years = b.c;', 'normal_years = (if has_base p b then b.c else 0);'),
 'without a baseline it is 0': s('then near b.s b.c else gone', 'then near b.s b.c else 0'),
 # step 5
 'unknown before outside the forest': s('if not (inside r t) then 0\n  else if year k t = 0 then 1', 'if year k t = 0 then 1\n  else if not (inside r t) then 0'),
 'a missing next year has a score': s(' || year p.green (t + 1) = gone then 3', ' then 3'), 'a missing year is state 2': s('= gone then 3\n', '= gone then 2\n'),
 'the year before instead of the next': s('let h = year p.green (t + 1) in', 'let h = year p.green (if t = 1 then 2 else t - 1) in'),
 # step 6
 'the sign of a loss is lost': s('(larger (size d) b.c) in if sign d = 1 then r else - r', '(larger (size d) b.c) in if sign d = 1 then r else r'),
 'no change is a loss': s('if 0 <= d then 1 else -1', 'if 0 < d then 1 else -1'),
 'resistance in hundredths': s('near (1000 * b.s)', 'near (100 * b.s)'), 'a change of less than one is not lifted': s('near (1000 * b.s) (larger (size d) b.c)', 'near (1000 * b.s) (larger (size d) 1)'),
 '95% is class 1': s('100 * v < 95 * b.s then 1', '100 * v <= 95 * b.s then 1'), '90% for 95%': s('100 * v < 95 * b.s then 1', '100 * v < 90 * b.s then 1'),
 'the baseline itself is class 2': s('else if v < b.s then 2', 'else if v <= b.s then 2'), '105% is class 3': s('100 * v < 105 * b.s then 3', '100 * v <= 105 * b.s then 3'),
 'the same next year is some recovery': s('(if h <= g then 1 else 2)', '(if h < g then 1 else 2)'), 'resilience: 95% is not enough': s('100 * v < 95 * b.s then (if', '100 * v <= 95 * b.s then (if'),
 'resilience: 105% is class 4': s('100 * v < 105 * b.s then 4', '100 * v <= 105 * b.s then 4'),
 'the resilience upside down': s('near (1000 * larger (size d) b.c) (larger (size u) b.c)', 'near (1000 * larger (size u) b.c) (larger (size d) b.c)'),
 'the resilience has the sign of the year': s('(larger (size u) b.c) in if sign u = 1', '(larger (size u) b.c) in if sign d = 1'),
 'no loss gives a missing class': s('hold = resistance_class b g; again = 0', 'hold = resistance_class b g; again = gone'),
 # step 7
 'the mean of resilience over all events': s('near (returns l) (losses l)', 'near (returns l) (events l)'), 'no resilience is missing': s('if losses l = 0 then 0', 'if losses l = 0 then gone'), 'no event gives 0': s('let[@def] mean_hold (l : score list) = if events l = 0 then gone', 'let[@def] mean_hold (l : score list) = if events l = 0 then 0'),
 'every half goes down': s('0 < b && b <= 2_000_000_000_000_000_000 then Rounding.divide Rounding.Nearest a b', '0 < b && b <= 2_000_000_000_000_000_000 && -4_000_000_000_000_000_000 <= a then - (Rounding.divide Rounding.Nearest (- a) b)'), 'every rest is cut': s('Rounding.divide Rounding.Nearest a b', 'Rounding.divide Rounding.Down a b'),
 # what is refused
 '61 years': s('60 < p.years then 3', '61 < p.years then 3'), 'edge 0': s('then 1 <= edge && edge <= 10_000', 'then 0 <= edge && edge <= 10_000'), 'edge up to 100,000 for way 0': s('edge <= 10_000 else', 'edge <= 100_000 else'),
 'spread 2 is accepted with way 1': s('not (flag p.spread)', 'not (flag p.spread || p.way = 1)'), 'reach 11': s('10 < p.reach', '11 < p.reach'), 'green above one million': s('within 0 1_000_000 p.green', 'within 0 1_000_001 p.green'), 'a missing value is refused': s('(v = gone || (low <= v && v <= high))', '(low <= v && v <= high)'),
 'start is not looked at': s('1 <= p.start && p.start <= p.stop', 'p.start <= p.stop'), 'every pixel is refused': s('else if not (within 0 1_000_000 p.green) then 18\n  else 0', 'else 18'), 'the reasons of fill and latest exchanged': s('(flag p.fill) then 12', '(flag p.fill) then 13'),
 '12 months a year': [(L, 'w.n_rain <> 12 * w.n_years + 6', 'w.n_rain <> 12 * w.n_years')], '367 days': [(L, 'within 0 366', 'within 0 367')], 'the two lists of fire may differ': [(L, 'f.n_days <> f.n_power', 'f.n_days < f.n_power')],
 # sections 7 and 8
 'PET minus rain': [(L, 'then gone else r - e)', 'then gone else e - r)')], 'no PET is 0': [(L, 'if r = gone || e = gone then gone else r - e', 'if r = gone then gone else if e = gone then r else r - e')],
 'blank exchanged': [(L, 'if blank = 1 then n else', 'if blank = 0 then n else')], 'the largest is the first': [(L, 'if m = gone || m < v then v else m', 'v')], 'days in hundredths': [(L, 'f.n_power 1000 f.days', 'f.n_power 100 f.days')], 'no data is 0': [(L, 'if present l = 0 then gone', 'if present l = 0 then 0')], 'the mean of the days without blank': [(L, 'mean f.blank f.n_power 1000', 'mean 0 f.n_power 1000')],
 # the line
 'reach and fill exchanged': [(Q, 'last :: reach :: fill ::', 'last :: fill :: reach ::')], 'start and stop exchanged': [(Q, 'spread :: start :: stop ::', 'spread :: stop :: start ::')], 'a number too many is accepted': [(Q, 'Listed (n_green, green, []) -> Some', 'Listed (n_green, green, _) -> Some')], 'PET stands before rain': [(Q, 'Some (n_rain, rain, n_pet, pet)', 'Some (n_pet, pet, n_rain, rain)')],
 'forest stands before z': [(Q, 'append a.z (append a.woods (', 'append a.woods (append a.z (')], 'first and last year exchanged': [(Q, 'a.from_year :: a.to_year', 'a.to_year :: a.from_year')], 'the classes are exchanged': [(Q, 's.hold :: s.again ::', 's.again :: s.hold ::')], 'the mean classes are exchanged': [(Q, '[a.hold_mean; a.again_mean]', '[a.again_mean; a.hold_mean]')],
 'any refusal has reason 2': [(Q, 'else Refused (fault p)', 'else Refused 2')], 'commas between the numbers': [(Q, '-> 32 :: joined later', '-> 44 :: joined later'), (P, '(32 :: rest)', '(44 :: rest)')], 'two line ends': [(Q, 'match l with [] -> [10]', 'match l with [] -> [10; 10]'), (Q, '(match later with [] -> [10]', '(match later with [] -> [10; 10]'), (P, 'match l with [] -> [10]', 'match l with [] -> [10; 10]'), (P, '(Bigint.of_int v) [10]', '(Bigint.of_int v) [10; 10]')],
 'refused is written refuse': [(Q, '115 :: 101 :: 100 :: 32 :: joined l', '115 :: 101 :: 32 :: joined l'), (P, '115 :: 101 :: 100 :: 32 :: rest', '115 :: 101 :: 32 :: rest')],
 'a comma is a blank': [(D, 'c = 9 || c = 13  (*', 'c = 9 || c = 13 || c = 44  (*'), (D, 'c = 9 || c = 13 then', 'c = 9 || c = 13 || c = 44 then')],
 'a return ends a line': [(T, 'at b i <> 10 then line_end', 'at b i <> 10 && at b i <> 13 then line_end'), (P, 'character s i <> 10 then', 'character s i <> 10 && character s i <> 13 then')],
 # the areas
 'state 3 with a class is accepted': [(R, 'else 0 <= state && state <= 3 && hold = gone && again = gone', 'else 0 <= state && state <= 3')], 'class 2 with resilience 1 is accepted': [(R, 'hold <= 4 && again = 0)', 'hold <= 4 && 0 <= again && again <= 1)')], 'state 5': [(R, 'state <= 3 && hold', '(state <= 3 || state = 5) && hold')],
 'watershed 0 is refused': [(R, 'if shed < 0 ||', 'if shed < 1 ||', 0)], 'an area of 1 is refused': [(R, 'area < 1 ||', 'area < 2 ||', 0)], 'another last year is accepted': [(R, 'else if n <> last then Wrong 23', 'else if n < last then Wrong 23')],
 'the limit counts one more': [(R, 'Bigint.( < ) 1_000_000_000_000_000_000Z all', 'Bigint.( <= ) 1_000_000_000_000_000_000Z all'), (P, 'if 1_000_000_000_000_000_000 < all', 'if 1_000_000_000_000_000_000 <= all')], 'the line of a refusal is one less': [(R, 'last later 2 0Z', 'last later 1 0Z'), (P, 'sum s sheds last next 2 0', 'sum s sheds last next 1 0'), (P, '(lines_from b next)) 2 0Z', '(lines_from b next)) 1 0Z')],
 'the columns of the states are one off': [(R, 'else s.state = j - 10', 'else s.state = j - 9')], 'resistance classes of other states': [(R, 'if j <= 4 then s.state = 4 && s.hold = j', 'if j <= 4 then s.state <> 0 && s.hold = j'), (R, 'else 0 <= state && state <= 3 && hold = gone', 'else 0 <= state && state <= 3 && (hold = gone || hold = 1)')],
 'a watershed without pixels has 0': [(R, 'then metres (area_of l k t j) else gone', 'then metres (area_of l k t j) else 0'), (A, '[] else gone ::', '[] else 0 ::')], 'areas in hectares': [(R, 'near a 10_000', 'near a 100_000_000'), (A, 'near v 10_000', 'near v 100_000_000')],
 'year before watershed': [(R, 'k :: t :: figures', 't :: k :: figures'), (P, 'spell (k :: t ::', 'spell (t :: k ::')], 'a million watersheds are refused': [(R, '1_000_000 < sheds ||', '999_999 < sheds ||'), (P, '1_000_000 < sheds ||', '999_999 < sheds ||')],
}
CODE = {
 'root: the lower half': [(Z, 'if m * m <= n then root_between n m high', 'if m * m < n then root_between n m high')], 'z: a half goes away from 0 below the mean': [(Z, 'if a < 0Z && not (r * r = n && n * z.bottom = q) then r + 1Z', 'if a < 0Z then r + 1Z')], 'z: cut above the mean': [(Z, 'else (r + 1Z) / 2Z in', 'else r / 2Z in')],
 'tree: even and odd exchanged': [('tree', 'then Node (put even (Int.Refined.div k 2) v, here, odd)', 'then Node (even, here, put odd (Int.Refined.div k 2) v)')], 'tree: an entry is lost': [('tree', '| Node (_, v, _) -> v) in', '| Node (_, _, _) -> None) in')],
 'a pixel takes the place of those before': [(A, 'then v + c.area else v', 'then c.area else v')], 'every pixel counts in every column': [(A, 'if counts j s then v + c.area', 'if j > 0 then v + c.area')], 'a pixel in no watershed counts in the first': [(A, 'let k = c.shed in\n  if k = 0', 'let k = if c.shed = 0 then 1 else c.shed in\n  if k = 0')], 'the row of the year before': [(A, 'if from = t then row', 'if from = t - 1 || last = 1 then row')], 'a new table for each pixel': [(A, '| Some rows -> rows) in\n    ghost_', '| Some _ -> new_table l k last 1) in\n    ghost_')],
 'the last character of a line is lost': [(P, 'let t = answer_line (text_of s i (ghost_ e) e []) in', 'let t = answer_line (text_of s i (ghost_ e) (if i < e then e - 1 else e) []) in')], 'a line is skipped': [(P, 'Piece (t, { work = Lines next })', 'Piece (t, { work = Lines (if next < View.length s then next + 1 else next) })')], 'the same line again': [(P, 'Piece (t, { work = Lines next })', 'Piece (t, { work = Lines i })')],
 'ends after the first line': [(P, 'Piece (t, { work = Lines next })', 'Piece (t, { work = Nothing })')], 'the last watershed is not written': [(P, 'else if r.k < r.of_sheds then', 'else if r.k + 1 < r.of_sheds then')], 'the limit of the areas is not looked at': [(P, 'if 1_000_000_000_000_000_000 < all then begin', 'if false then begin')], 'a million watersheds are refused': [(P, 'if sheds < 1 || 1_000_000 < sheds', 'if sheds < 1 || 999_999 < sheds')],
 'zeros are left out': [(D, 'let c = 48 + Int.Refined.rem v 10 in\n  if v < 10', 'let c = 48 + Int.Refined.rem v 10 in\n  if v < 1')], 'the minus is lost': [(D, '-> 45 :: small_digits (-n) rest', '-> small_digits (-n) rest')], 'a minus alone is 0': [(D, '| Sign -> { back; count; wrong = true }\n     | Figures', '| Sign -> { back; count; wrong = false }\n     | Figures')], 'the numbers from the last to the first': [(P, 'gather before (ghost_ (Digits.Number (v, l))) (v :: after)', 'gather before (ghost_ (Digits.Number (v, l))) (Questions.append after [v])')],
 'any text of characters is accepted': [(P, 'if s.wrong then begin', 'if false then begin')],
}
# From the first review.
SAT = '4_611_686_018_427_387_903'
def big(v): return [(D, f'then {SAT}\n', f'then {v}\n'), (D, f'then {SAT} else -small', f'then {v} else -small'), (D, f'Size.nearest false 9_999_999_999_999_999_999Z = {SAT}', f'Size.nearest false 9_999_999_999_999_999_999Z = {v}')]
LINES = 'Answers -> answers (lines_from b 0) |'; FIRST = '| Answers -> ghost_ (is_work_def (View.contents s) (Lines 0); to_come_def (View.contents s) (Lines 0)); { work = Lines 0 }'
BOTH |= {
 'a number above 63 bits is missing': big('(-1_000_000_000_000)'), 'a number above 63 bits is 0': big('0'),
 'a first character of another kind is skipped': [(T, LINES, 'Answers -> answers (lines_from b (if 0 < Iarray.length b && at b 0 = 0 then 1 else 0)) |'), (P, FIRST, '| Answers -> let i = if 0 < View.length s && character s 0 = 0 then 1 else 0 in ghost_ (is_work_def (View.contents s) (Lines i); to_come_def (View.contents s) (Lines i)); { work = Lines i }')],
 'no answers when the input ends with a minus': [(T, LINES, 'Answers -> if 0 < Iarray.length b && at b (Iarray.length b - 1) = 45 then [] else answers (lines_from b 0) |'),
   (P, FIRST, '| Answers -> if 0 < View.length s && character s (View.length s - 1) = 45 then begin ghost_ (is_work_def (View.contents s) Nothing; to_come_def (View.contents s) Nothing); { work = Nothing } end else begin ghost_ (is_work_def (View.contents s) (Lines 0); to_come_def (View.contents s) (Lines 0)); { work = Lines 0 } end')],
 'the limit is 10^17': [(R, 'Bigint.( < ) 1_000_000_000_000_000_000Z all', 'Bigint.( < ) 100_000_000_000_000_000Z all'), (P, 'if 1_000_000_000_000_000_000 < all', 'if 100_000_000_000_000_000 < all')],
}
CODE['land in no watershed is not in the limit'] = [(P, 'let all = area + c.area in', 'let all = area + (if c.shed = 0 then 0 else c.area) in')]
# A character that is taken for another one.
def taken(n, m): return [(T, '(c : char) : int = code_of c', f'(c : char) : int = if code_of c = {n} then {m} else code_of c')]
BOTH |= {
 'a form feed is a blank': taken(12, 32), 'byte 160 is a blank': taken(160, 32), 'an underscore is a 0': taken(95, 48), 'a capital O is a 0': taken(79, 48), 'a 3 is a 4': taken(51, 52), 'a tab is no character': taken(9, 0), 'a plus is a minus': taken(43, 45), 'byte 0 ends a line': taken(0, 10),
 'seven bits of a byte': [(T, '(c : char) : int = code_of c', '(c : char) : int = if 128 <= code_of c then code_of c - 128 else code_of c')],
}
READ = 'let s = In_channel.with_open_bin file In_channel.input_all in'
# From the second review: which number is what, said twice in the same way, and the order in which a map names its reasons.
N = 'told_numbers'; EARLY = '''       if shed < 0 || sheds < shed then Wrong 21
       else if area < 1 || 100_000_000_000 < area then Wrong 22
       else if n <> last then Wrong 23'''
BOTH |= {
 'PET stands before rain, also in words_of': [(Q, 'Some (n_rain, rain, n_pet, pet) -> Some (Water', 'Some (n_pet, pet, n_rain, rain) -> Some (Water'), (N, 'listed w.n_rain w.rain (listed w.n_pet w.pet [])', 'listed w.n_pet w.pet (listed w.n_rain w.rain [])'), (N, 'two_back w.rain w.n_rain w.pet w.n_pet', 'two_back w.pet w.n_pet w.rain w.n_rain')],
 'the days stand before the power, also in words_of': [(Q, 'Some (n_power, power, n_days, days) -> Some (Fires', 'Some (n_days, days, n_power, power) -> Some (Fires'), (N, 'listed f.n_power f.power (listed f.n_days f.days [])', 'listed f.n_days f.days (listed f.n_power f.power [])'), (N, 'two_back f.power f.n_power f.days f.n_days', 'two_back f.days f.n_days f.power f.n_power')],
 'a balance has format 4, also in words_of': [(Q, '| 2 :: n_years ::', '| 4 :: n_years ::'), (N, 'Water w -> 2 :: w.n_years', 'Water w -> 4 :: w.n_years')],
 'latest and always exchanged, also in pixel_words': [(Q, 'fill :: latest :: always :: least :: rest', 'fill :: always :: latest :: least :: rest'), (N, 'p.fill :: p.latest :: p.always :: p.least\n', 'p.fill :: p.always :: p.latest :: p.least\n')],
 'map: 23 before 21 and 22': [(R, EARLY, '''       if n <> last then Wrong 23
       else if shed < 0 || sheds < shed then Wrong 21
       else if area < 1 || 100_000_000_000 < area then Wrong 22''')],
 'map: 22 before 21': [(R, EARLY, '''       if area < 1 || 100_000_000_000 < area then Wrong 22
       else if shed < 0 || sheds < shed then Wrong 21
       else if n <> last then Wrong 23''')],
 'map: 21 before 2': [(R, 'No_pixel -> Wrong 2\n', 'No_pixel -> if shed < 0 || sheds < shed then Wrong 21 else Wrong 2\n')],
 'map: 25 before 21': [(R, '| Fault why -> if shed < 0', '| Fault why -> if why = 25 then Wrong 25 else if shed < 0')],
 'map: 23 before 25': [(R, '| Fault why -> if shed < 0 || sheds < shed then Wrong 21 else if area < 1 || 100_000_000_000 < area then Wrong 22 else Wrong why', '| Fault why -> if shed < 0 || sheds < shed then Wrong 21 else if area < 1 || 100_000_000_000 < area then Wrong 22 else (match rest with 0 :: n :: _ -> if n <> last then Wrong 23 else Wrong why | _ -> Wrong why)')],
}
# The same in other words: no mistake, and every proof has to hold.
SAME = {
 'the edges in the other order': s('- p.edge < x && x < p.edge', 'x < p.edge && - p.edge < x'), 'the classes of a loss': s('(if h <= g then 1 else 2)', '(if g < h then 2 else 1)'), '95% as 19 twentieths': s('100 * v < 95 * b.s then 1', '20 * v < 19 * b.s then 1'),
 'missing PET before missing rain': [(L, 'if r = gone || e = gone then', 'if e = gone || r = gone then')], 'the pixel before the sum': [(A, 'then v + c.area else v', 'then c.area + v else v')],
}
RUN = {
 'the areas are asked for by both words': [('run', 'if word = "areas" then', 'if word <> "" then')], 'only the first piece': [('run', 't; go later', "t; ignore (later : Program.place)")], 'each piece twice': [('run', 'List.iter (fun v -> output_char ch (Char.chr v)) t;', 'List.iter (fun v -> output_char ch (Char.chr v)) t; List.iter (fun v -> output_char ch (Char.chr v)) t;')],
 'the old output is not cut': [('run', 'open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out')], 'the output is added to the old one': [('run', 'open_out_bin out', 'open_out_gen [Open_append; Open_creat; Open_binary] 0o644 out')],
 'a failure to close is hidden': [('run', 's ch; close_out ch;', 's ch; close_out_noerr ch;')], 'the output is not closed': [('run', 's ch; close_out ch;', 's ch;')], 'a closed error channel ends with 2': [('run', 'try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')], 'files that fail end with 0': [('run', 'exit 3', 'exit 0')], 'an unknown word ends with 0': [('run', 'exit 1', 'exit 0')], 'other words are answers': [('run', '("answers" | "areas") as word', 'word')],
 'nothing is printed': [('run', 'print_endline "done"; ', '')], 'the standard output is not closed': [('run', 'print_endline "done"; close_out stdout', 'print_string "done\\n"')], 'at most 64 KB are read': [('run', 'In_channel.input_all in', '(fun c -> let b = Bytes.create 65536 in Bytes.sub_string b 0 (input c b 0 65536)) in')],
 'only the first line is read': [('run', 'In_channel.input_all in', '(fun c -> Option.value (In_channel.input_line c) ~default:"") in')], 'the output is opened before the input': [('run', 'let s = In_channel.with_open_bin file In_channel.input_all in\n      let ch = open_out_bin out in', 'let ch = open_out_bin out in\n      let s = In_channel.with_open_bin file In_channel.input_all in')],
}
RUN |= {
 'a byte order mark is accepted': [('run', READ, READ + ' let s = if String.starts_with ~prefix:"\\xef\\xbb\\xbf" s then String.sub s 3 (String.length s - 3) else s in')],
 'a map ends after 100,000 lines': [('run', 'let write command s ch =', 'let write command s ch =\n  let n = ref 0 in'), ('run', 'List.iter (fun v ->', 'incr n; if command = Text_spec.Areas && !n > 100_000 then () else List.iter (fun v ->')],
 'the word area gives answers': [('run', '("answers" | "areas") as word', '("answers" | "areas" | "area") as word')], 'a form feed becomes a blank': [('run', READ, READ + " let s = String.map (fun c -> if c = '\\012' then ' ' else c) s in")],
 'an answer is cut at 8,000 characters': [('run', 'List.iter (fun v -> output_char ch (Char.chr v)) t', 'List.iteri (fun i v -> if i < 8_000 then output_char ch (Char.chr v)) t')], 'an answer is cut at 10,889 characters': [('run', 'List.iter (fun v -> output_char ch (Char.chr v)) t', 'List.iteri (fun i v -> if i < 10_889 then output_char ch (Char.chr v)) t')],
}
GO = 'let rec go (p :'; PIECE = '| Program.Piece (t, later) -> List.iter'; ON = '(Char.chr v)) t; go later in'; EACH = 'List.iter (fun v -> output_char ch (Char.chr v)) t'
RUN |= {
 'a line ends with CR LF': [('run', EACH, 'List.iter (fun v -> if v = 10 then output_string ch "\\r\\n" else output_char ch (Char.chr v)) t')],
 'OUT is emptied before IN is read': [('run', READ + '\n      let ch = open_out_bin out in', 'let input = open_in_bin file in\n      let ch = open_out_bin out in\n      let s = In_channel.input_all input in')],
 'IN is read by its length': [('run', 'In_channel.with_open_bin file In_channel.input_all', '(let input = open_in_bin file in really_input_string input (in_channel_length input))')],
 'ends after 3,000,000 pieces': [('run', GO, 'let left = ref 3_000_000 in\n  ' + GO), ('run', PIECE, '| Program.Piece (t, later) -> decr left; if !left >= 0 then List.iter'), ('run', ON, '(Char.chr v)) t; if !left > 0 then go later in')],
 'done is said before the file is closed': [('run', 's ch; close_out ch;\n      print_endline "done"; close_out stdout', 's ch;\n      print_endline "done"; close_out ch; close_out stdout')],
 'the loop needs stack for each piece': [('run', '| Program.Done -> ()', '| Program.Done -> 0'), ('run', '(Char.chr v)) t; go later in\n  go (Program.first command s)', '(Char.chr v)) t; 1 + go later in\n  ignore (go (Program.first command s))')],
}
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; LIBRARY = '.tools/vox/verification/library/'
# file, what is put in front of it, and what build.sh has to say
BUILD = {
 'a false step in rounding.ml': ('native/library/rounding.ml', SURE, 'native/library/rounding.ml:1:'), 'the same without a warning': ('native/library/rounding.ml', SURE[:-1] + ' [@@warning "-228"]\n', 'native/library/rounding.ml:1:'),
 'a false step in values.ml': ('native/library/values.ml', SURE, 'native/library/values.ml:1:'), 'a false step in this folder': ('native/hazards/areas.ml', SURE, 'native/hazards/areas.ml:1:'),
 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another promise of the array library': (LIBRARY + 'vox_iarray.mli', 'val sure : (u : unit) -> {v : unit | false} @@ total\n', 'the array library of Vox has changed'),
 'trusted.py stops': ('native/trusted.py', 'raise SystemExit(1)\n', 'trusted.py did not finish'),
}
def build(name, file, text, said):
    root = here.parents[1]; dir = pathlib.Path(tempfile.mkdtemp(prefix='hazards-build-'))
    try:
        for d in ('native/hazards', 'native/library', LIBRARY): shutil.copytree(root / d, dir / d, ignore=lambda at, names: [n for n in names if n == '__pycache__' or (pathlib.Path(at) / n).is_dir()])
        (dir / 'native/areas').mkdir(); shutil.copy2(voxc, dir / 'native/areas'); shutil.copy2(root / 'native/trusted.py', dir / 'native')
        def run(): r = subprocess.run([dir / 'native/hazards/build.sh'], capture_output=True, text=True, env=os.environ | {'VOX': '/usr/bin/true'}); return r.returncode, r.stdout + r.stderr
        # Without the change it goes on to the compiler, which stands for nothing here, and ends where the runner is missing.
        before = run(); f = dir / file; f.write_text(text + f.read_text()); code, out = run()
        return 'BUILD', name, 'FileNotFoundError' in before[1] and code == 1 and said in out, out.strip().splitlines()[-1][:110] if out.strip() else 'PASSED'
    finally: shutil.rmtree(dir)
ONE = threading.Lock()   # runner_test.py uses 8 processes, so it runs once at a time
def trial(job):
    kind, name, changes = job
    if kind == 'BUILD': return build(name, *changes)
    dir = pathlib.Path(tempfile.mkdtemp(prefix='hazards-break-'))
    try:
        for f in built.iterdir():
            if f.suffix in {'.ml', '.mli', '.cmi', '.cmx', '.o', '.cmt', '.cmti'}: shutil.copy2(f, dir)
        for file, old, new, *times in changes:
            f = dir / f'{file}.ml'; text = f.read_text(); n = text.count(old)
            if n == 0 or (n > 1 and not times): return kind, name, False, f'the text is there {n} times: {old[:50]}'
            f.write_text(text.replace(old, new))
        files = {c[0] for c in changes}; first = 'run' if kind == 'RUN' else min(files, key=ORDER.index)
        for m in [] if kind == 'RUN' else ORDER[ORDER.index(first):]:
            r = subprocess.run([voxc, '-O3', '-w', '+228', '-warn-error', '+228', '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
            if r.returncode:
                why = next((l for l in r.stderr.splitlines() if l.startswith('Error')), r.stderr[:200])
                good = ('could not be proved' in why or 'not decrease' in why or 'ermination' in why) and kind != 'SAME' and (kind == 'CODE' or m in LAWS)
                return kind, name, good, f'{m}: {why[:110]}'
        if kind != 'RUN': return kind, name, kind == 'SAME', 'ACCEPTED'
        order = [pathlib.Path(m).name + '.cmx' for m in (here / 'order.txt').read_text().split()]
        r = subprocess.run([voxc, '-O3', *order, 'run.ml', '-o', 'run'], cwd=dir, capture_output=True, text=True)
        if r.returncode: return kind, name, False, r.stderr[-300:]
        with ONE: r = subprocess.run([sys.executable, here / 'runner_test.py', dir / 'run'], capture_output=True, text=True)
        return kind, name, r.returncode != 0 and 'Traceback' not in r.stderr, 'NOT FOUND' if not r.returncode else (r.stderr.splitlines() or [''])[-1][:110]
    finally: shutil.rmtree(dir)
if __name__ == '__main__':
    word = sys.argv[1] if len(sys.argv) > 1 else ''; jobs = [(k, n, c) for k, d in (('BOTH', BOTH), ('CODE', CODE), ('SAME', SAME), ('RUN', RUN), ('BUILD', BUILD)) for n, c in d.items() if word in n]; wrong = 0; count = {}
    with ThreadPoolExecutor(2) as pool:
        for kind, name, good, why in pool.map(trial, jobs): print(f"{'ok ' if good else 'BAD'} {kind} {name}: {why}", flush=True); wrong += not good; count[kind] = count.get(kind, 0) + good
    print(f'{count}, {wrong} not as they should be'); sys.exit(bool(wrong))
