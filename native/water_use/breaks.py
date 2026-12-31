"""Plants one mistake at a time. Vox, or Lean for the names that begin with `lean`, has to reject each. usage: breaks.py [WORD IN THE NAME]
CODE has mistakes in the code alone. BOTH has mistakes in the definition and in the code together: there the contract
agrees, and only a law can find them. RUN has mistakes in what is not proved, and examples.py
has to find them. TEXT has ways round the proofs, which text_check.sh has to refuse. LEAN has mistakes in air.ml and in the files of
lean/, where check.py has to find them; it needs Mathlib from `lean/check.py keep`. The names that begin with `said` are statements that say less than a reader would think, with proofs that fit. Lean finds
nothing wrong there, and check.py has to refuse them because Lean reads something else than lean/Said.txt. Needs build.sh first."""
import os, pathlib, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; out = here.parent / 'build/water_use'; ORDER = (here / 'order.txt').read_text().split()
LAWS = {'plain', 'plain_years', 'plain_input', 'plain_words', 'plain_lines', 'told', 'edges'}; D = 'digits'; O = 'plain'
S, W, L, V, A, F, P = 'water_spec', 'water', 'light', 'vapour', 'air', 'format', 'program'
CODE = {
 'the next month is two away': [(W, 'if k < 11 then at (k + 1) else gone', 'if k < 10 then at (k + 2) else gone', 0)],
 'a mean of two is cut': [(W, 'let q = Rounding.divide Rounding.Nearest s 2 in', 'let q = Rounding.divide Rounding.Down s 2 in')],
 'the GPP of the month before': [(W, 'let x = at (k + 1) in', 'let x = at k in')],
 'a dry month at the limit is not dry': [(W, 'if v <= limit then dry + 1', 'if v < limit then dry + 1')],
 'a year without data always counts': [(W, 'count = count + a.blank', 'count = count + 1')],
 'light is not cut at 0': [(L, 'let rays = if sun < 0 then 0 else sun in', 'let rays = if sun < 0 then - sun else sun in')],
 'g is cut, not rounded, and one more': [(L, '(q + 50_000) 100_000', '(q + 150_000) 100_000')],
 'the second half of a long division is lost': [('scaled', '  times q k + p\n', '  times q k\n')],
 'the table of vapour begins one later': [(V, 'saturation (180_000 + i) in', 'saturation (if i < 160_000 then 180_001 + i else 180_000) in')],
 'six squares': [(V, '  (* 6112 r would', '  let r = squared (if r <= 10_000_000_000_000_000 then r else 0) (ghost_ 10_000_000_000_000_000) in ghost_ (whole_def r);\n  (* 6112 r would')],
 'accepts a value just above its range': [(W, 'low <= v && v <= high) then row_from', 'low <= v && v <= high + 1) then row_from')],
 'does not look at the last value of a row': [(W, '  if k = Iarray.length a then true', '  if k >= Iarray.length a - 1 then true')],
 'refuses every input': [(W, '  if valid_of i then begin', '  if false then begin')],
 'reads PET before AET': [(P, 'aet = read_row w k; pet = read_row w k1', 'aet = read_row w k1; pet = read_row w k')],
 'stops after the first pixel': [(P, 'let later = answer t w next (n + 1) in', 'let later = answer t w (Iarray.length w) (n + 1) in')],
 'the leap day in every fourth year': [(W, 'let d = days year k in', 'let d = if k = 7 && Int.Refined.rem (year + 1) 4 = 0 then 29 else days year k in')],
 'the product with 9 digits of a half': [('scaled', 'let a1 = Int.Refined.div a 100_000_000 in', 'let a1 = Int.Refined.div a 10_000_000 in')],
}
def table(a, b): return [(S, a, b)]
BOTH = {
 'every half goes down': [(S, 'divide Rounding.Nearest a b', 'divide Rounding.Down a b'), (W, 'Rounding.divide Rounding.Nearest', 'Rounding.divide Rounding.Down', 0), (W, 'Rounding.stays Rounding.Nearest', 'Rounding.stays Rounding.Down'), (W, 'nds_def Rounding.Nearest', 'nds_def Rounding.Down', 0), (W, 'Exact.nearest_def', 'Exact.down_def', 0)],
 'the fill takes the month after alone': [(S, 'let before = if 0 < k then f (k - 1) else gone in', 'let before = gone in'), (W, '(if 0 < k then f (k - 1) else gone)', 'gone', 0), (W, '(if 0 < k then at (k - 1) else gone)', 'gone', 0), (W, '(if 0 < k then get a (k - 1) else gone)', 'gone'), (W, '(if 0 < k then item a (k - 1) else gone)', 'gone'), (W, 'near_values_of 0 99_610_560 x (at k)', 'near_values_of 0 99_610_560 x gone'), (W, 'let b = if 0 < k then at (k - 1) else gone in', 'let b = gone in')],
 'a missing month becomes 0': [(S, 'if c = 0 then gone else round s c', 'if c = 0 then 0 else round s c'), (W, 'else if after <> gone then round after 1 else gone', 'else if after <> gone then round after 1 else 0'), (W, 'ghost_ (one after (round after 1)); after end\n  else gone', 'ghost_ (one after (round after 1)); after end\n  else 0')],
 'February of the year of July': [(S, 'if leap (year + 1) then 29', 'if leap year then 29')],
 'no rule for full centuries': [(S, 'Int.Refined.rem year 4 = 0 && (Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)', 'Int.Refined.rem year 4 = 0')],
 'September has 31 days and October 30': [(S, 'k = 2 then 30 else if k = 3 then 31', 'k = 2 then 31 else if k = 3 then 30')],
 'an incomplete year has 366 days': [(S, 'round (365 *', 'round (366 *'), (W, '(365 * s)', '(366 * s)', 0)],
 'an incomplete total is not scaled': [(S, 'round (365 * Means.sum (a_value ()) a 0 12) c', 'round (365 * Means.sum (a_value ()) a 0 12) 12'), (W, 'round_def (365 * s) n', 'round_def (365 * s) 12'), (W, 'Nearest (365 * s) n', 'Nearest (365 * s) 12')],
 'table: 1186 for 1268': table('e = 1268', 'e = 1186'), 'table: 841 for 860': table('{ e = 860', '{ e = 841'), 'table: -800 for -600': table('tlow = -600', 'tlow = -800'), 'table: 1193 for 1139 of savanna': table('e = 1206; tlow = -800; thigh = 1139', 'e = 1206; tlow = -800; thigh = 1193'),
 'table: 650 for 800': table('vlow = 800', 'vlow = 650'), 'table: 5300 for cropland': table('vhigh = 4300', 'vhigh = 5300'), 'table: 14 is grassland': table('kind = 12 || kind = 14 then { e', 'kind = 12 then { e'), 'table: 6 and 7 exchanged': [(S, 'kind = 6 then', 'kind = 66 then'), (S, 'kind = 7 then', 'kind = 6 then'), (S, 'kind = 66 then', 'kind = 7 then')],
 'wetland has plants': table('(1 <= kind && kind <= 10)', '(1 <= kind && kind <= 11)'),
 'the argument land the other way round': table('(plain = 0 || with_plants kind)', '(plain = 1 || with_plants kind)'),
 'no class counts as grassland': table('kind <> gone && (plain = 0', '(plain = 0'),
 'the GPP of June to May': [(S, 'then filled (item g) 14 (k + 1) else item g (k + 1)', 'then filled (item g) 14 k else item g k'), (W, 'filled_is (item g) 14 (k + 1));\n  let x = at (k + 1) in\n  if again = 1 then near_values_of 0 99_610_560 x (at k) (if k < 12 then at (k + 2) else gone) else x', 'filled_is (item g) 14 k);\n  let x = at k in\n  if again = 1 then near_values_of 0 99_610_560 x (if 0 < k then at (k - 1) else gone) (at (k + 1)) else x')],
 'MAI is PET over AET': [(S, "item y.pet k = 0 then gone else round (1_000_000 * item y.aet k) (item y.pet k)", "item y.aet k = 0 then gone else round (1_000_000 * item y.pet k) (item y.aet k)"), (W, 'p = gone || p = 0 then gone else rounded (1_000_000 * e) p', 'p = gone || e = 0 then gone else rounded (1_000_000 * p) e')],
 'MAI in tens of millionths': [(S, 'round (1_000_000 * item', 'round (100_000 * item'), (W, 'rounded (1_000_000 * e)', 'rounded (100_000 * e)')],
 'a month without PET has MAI 0': [(S, "item y.pet k = gone || item y.pet k = 0 then gone else round", "item y.pet k = gone then gone else if item y.pet k = 0 then 0 else round"), (W, 'if e = gone || p = gone || p = 0 then gone else', 'if e = gone || p = gone then gone else if p = 0 then 0 else')],
 'RWDI below 0': [(S, 'if 1_000_000 < m then 0 else 1_000_000 - m', '1_000_000 - m'), (W, 'if 1_000_000 < v then 0 else 1_000_000 - v', '1_000_000 - v')],
 'WUE from the growth of the month before': [(S, 'round (1000 * ((gpp again) g) k)', 'round (1000 * ((gpp again) g) (if ((gpp again) g) 0 <> gone then 0 else k))'), (W, 'if v = gone || e = gone || e = 0 then gone else rounded (1000 * v) e in', 'if v = gone || e = gone || e = 0 then gone else (let u = get p 0 in ghost_ (row_at ((gpp again) g) p 0; range 0); rounded (1000 * (if u <> gone then u else v)) e) in')],
 'WUE a thousand times less': [(S, 'round (1000 * ((gpp', 'round (1 * ((gpp'), (W, 'rounded (1000 * v)', 'rounded (1 * v)')],
 'the means need one month whatever [least] says': [(S, 'a 0 12 least gone q', 'a 0 12 1 gone q'), (W, 'a 0 12 least gone in', 'a 0 12 1 gone in')],
 'the means leave out June': [(S, 'a 0 12 least gone q', 'a 0 11 least gone q'), (W, 'a 0 12 least gone in', 'a 0 11 least gone in')],
 'the season is one month late': [(S, 'Int.Refined.rem (month - 7) 12', 'Int.Refined.rem (month - 6) 12')],
 'the limit is not dry': [(S, 'f (place m) <= limit then 1', 'f (place m) < limit then 1'), (W, 'if v <= limit then dry + 1', 'if v < limit then dry + 1')],
 'one more dry month than [dry]': [(S, 'a.dry <= dry_months', 'a.dry < dry_months'), (W, 'if a.dry <= dry then', 'if a.dry < dry then')],
 'a year with exactly [need] months is unknown': [(S, 'if c < a.need then Unknown', 'if c <= a.need then Unknown'), (W, 'if seen < a.need then Unknown', 'if seen <= a.need then Unknown')],
 'years without data the other way round': [(S, 'Unknown -> a.blank', 'Unknown -> 1 - a.blank'), (W, 'count = count + a.blank', 'count = count + (1 - a.blank)')],
 'the return period in hundredths': [(S, 'round (1000 * counted', 'round (100 * counted'), (W, 'over (1000 * count)', 'over (100 * count)')],
 'the intensity over all years': [(S, 'round (strength a l) (droughts a l)', 'round (strength a l) (counted a l)'), (W, 'drought_intensity = over total_strength found', 'drought_intensity = (if found = 0 then gone else over total_strength count)'), (W, '&& 0 <= s.#count &&', '&& 0 <= s.#count && s.#found <= s.#count &&')],
 'no drought gives 0': [(S, 'let[@def] period (a : arguments) (l : year list) = if droughts a l = 0 then gone', 'let[@def] period (a : arguments) (l : year list) = if droughts a l = 0 then 0'), (W, 'return_period = over (1000 * count) found', 'return_period = (if found = 0 then 0 else over (1000 * count) found)')],
 'a year that begins with 2 more': [(S, 'are_years a (year + 1) later rest', 'are_years a (year + 2) later rest'), (W, 'years_of t a (year + 1) later', 'years_of t a (year + 2) later')],
 'nothing is accepted': [(S, 'let[@def] valid (i : input) =\n  1900 <= i.first', 'let[@def] valid (i : input) =\n  3000 <= i.first'), (W, '  1900 <= i.first && i.first <= 2100', '  3000 <= i.first && i.first <= 2100')],
 'a year too many': [(S, '1 <= size_of_years i.years 100 && size_of_years i.years 100 <= 100', '1 <= size_of_years i.years 101 && size_of_years i.years 101 <= 101'), (W, 'size_of_years i.years 100 in 1 <= n && n <= 100)', 'size_of_years i.years 101 in 1 <= n && n <= 101)'), (W, 'm <= 100}', 'm <= 101}', 0), (W, '0 <= n && n <= 100 && size_of_years', '0 <= n && n <= 101 && size_of_years'), (W, 'i.first i.years 100', 'i.first i.years 101'), (W, '0 <= d && d <= 100}', '0 <= d && d <= 101}')],
 'AET and PET up to 99,999': [(S, '12 0 100_000', '12 0 99_999', 0), (W, '12 0 100_000', '12 0 99_999', 0)],
 'NDVI down to -999,999': [(S, 'row_good 14 (-1_000_000) 1_000_000 y.ndvi', 'row_good 14 (-999_999) 1_000_000 y.ndvi'), (W, '14 (-1_000_000)', '14 (-999_999)', 0)],
 'class 255 is refused': [(S, 'y.kind <= 255', 'y.kind <= 254'), (W, 'k <= 255', 'k <= 254')],
 'a month twice in the season': [(S, 'm <= 12 && not (has m later)', 'm <= 12')],
 '[need] above the season is accepted': [(S, 'a.need <= size a.season 12', 'a.need <= 12')],
 'a missing value is -999,999,999,999': [(S, '-1_000_000_000_000} = -1_000_000_000_000', '-999_999_999_999} = -999_999_999_999')],
 'the class is read before the rows': [(F, 'item w k8 = y.kind', 'item w k = y.kind'), (P, 'kind = get w k8', 'kind = get w k')],
 'PET stands before AET': [(F, 'row_is w k y.aet && row_is w k1 y.pet', 'row_is w k1 y.aet && row_is w k y.pet'), (P, 'aet = read_row w k; pet = read_row w k1', 'aet = read_row w k1; pet = read_row w k')],
 'warm and cold exchanged': [(F, 'row_is w k4 y.warm\n  && row_is w k5 y.cold', 'row_is w k5 y.warm\n  && row_is w k4 y.cold'), (P, 'warm = read_row w k4; cold = read_row w k5', 'warm = read_row w k5; cold = read_row w k4')],
 'MAI under the name of RWDI': [(F, 'name = "mai"; numbers = places r.mai12', 'name = "mai"; numbers = places r.rwdi12'), (F, 'name = "rwdi"; numbers = places r.rwdi12', 'name = "rwdi"; numbers = places r.mai12')],
 'the lines of return period and intensity exchanged': [(F, 'numbers = [r.return_period]', 'numbers = [r.drought_intensity]'), (F, 'name = "intensity"; numbers = [r.drought_intensity]', 'name = "intensity"; numbers = [r.return_period]')],
 'the last value of a row is not written': [(F, 'numbers = places r.wue12 12 0', 'numbers = places r.wue12 11 0')],
 'G: 0.45 is 0.44': [(A, '3888Z', '3801Z'), (L, '3888', '3801', 0)],
 'G: 17.67 is 17.76': [(A, '1767Z', '1776Z'), (V, '1767', '1776', 0)],
 'G: leaf from 0.186': [(A, '4_200_000Z', '4_650_000Z'), (L, '4_200_000', '4_650_000', 0)],
 'G: 0 degrees are 273.5 K for the cold': [(A, 'cold - 273_150Z', 'cold - 273_500Z'), (L, 'cold - 273_150', 'cold - 273_500', 0)],
 'G: any number within 500': [(A, '(g + 1Z)', '(g + 500Z)'), (A, '(g - 1Z)', '(g - 500Z)')],
}
# From the first review, and others of the same kinds: they need the places in the text, the lines or the exit code.
YEAR_ROW = "spells_year w k y && spell_years w (n - 1) (year_end w k) later"
READ = 'let rec (read_years @ total)'
def exchanged(a, b, i, j): return [(F, f'a.{a} = item w (k + {i})', f'a.{a} = item w (k + {j}0)'), (F, f'a.{b} = item w (k + {j})', f'a.{b} = item w (k + {i})'), (F, f'item w (k + {j}0)', f'item w (k + {j})'),
    (P, f'{a} = get w (k + {i})', f'{a} = get w (k + {j}0)'), (P, f'{b} = get w (k + {j})', f'{b} = get w (k + {i})'), (P, f'get w (k + {j}0)', f'get w (k + {j})')]
BOTH |= {
 'dry and need exchanged': exchanged('dry', 'need', 6, 7), 'months and least exchanged': exchanged('months', 'least', 3, 4), 'again and land exchanged': exchanged('again', 'plain', 1, 2), 'need and blank exchanged': exchanged('need', 'blank', 7, 8),
 'the length of the season is one of its months': [(F, 'are_words w (k + 10) s a.season', 'are_words w (k + 9) s a.season'), (P, 'read_words w (k + 10) s', 'read_words w (k + 9) s')],
 'every year is the first': [(F, YEAR_ROW, 'spells_year w k y && spell_years w (n - 1) k later'), (P, READ, """let rec (again_and_again @ total) (w : words) (n : {n : int | 0 <= n}) (k : int) (y : {y : year | spells_year w k y}) : {l : year list | spell_years w n k l} =
  if n = 0 then begin ghost_ (spell_years_def w n k []); [] end
  else let l = y :: again_and_again w (n - 1) k y in ghost_ (spell_years_def w n k l); l
[@@decreases let n : int = n in n]

""" + READ), (P, '| Years (l, stop) -> let l = y :: l in', '| Years (_, stop) -> let l = y :: again_and_again w (n - 1) k y in')],
 'only the first 100 years are taken': [(F, 'spell_years w (item w s) (s + 1) i.years', 'spell_years w (if 100 < item w s then 100 else item w s) (s + 1) i.years'), (P, 'type read = Nothing', """let rec (taken @ total) (w : words) (n : {n : int | 0 <= n}) (k : int) (l : {l : year list | spell_years w n k l}) (m : {m : int | 0 <= m && m <= n}) : {r : year list | spell_years w m k r} =
  ghost_ (spell_years_def w n k l);
  match l with
  | [] -> l
  | y :: later -> if m = 0 then begin ghost_ (spell_years_def w m k []); [] end
    else let r = y :: taken w (n - 1) (year_end w k) later (m - 1) in ghost_ (spell_years_def w m k r); r
[@@decreases let n : int = n in n]

type read = Nothing"""), (P, '      | Years (years, e) ->\n', '      | Years (years, e) ->\n        let years = taken w n (s + 1) years (if 100 < n then 100 else n) in\n')],
 'sun and pressure exchanged': [(F, 'row_is w k3 y.sun', 'row_is w k7 y.sun'), (F, 'row_is w k7 y.press', 'row_is w k3 y.press'), (P, 'sun = read_row w k3', 'sun = read_row w k7'), (P, 'press = read_row w k7', 'press = read_row w k3')],
 'whole does not look at where it stopped': [(P, 'whole = (not wrong && stop = Iarray.length words)', 'whole = (not wrong)'), (P, 'let whole = not s.wrong && o.at = Iarray.length words in', 'let whole = not s.wrong in')],
 'whole does not look at a wrong number': [(P, 'whole = (not wrong && stop = Iarray.length words)', 'whole = (stop = Iarray.length words)'), (P, 'let whole = not s.wrong && o.at = Iarray.length words in', 'let whole = o.at = Iarray.length words in')],
 'the exit code is always 0': [(P, 'r.code = (if r.whole then 0 else 2)', 'r.code = 0', 0), (P, 'code = (if whole then 0 else 2); cases', 'code = 0; cases')],
 'nothing after a refused pixel is answered': [(P, '&& (k = Iarray.length w || input_end w k = -1)', '&& true'), (P, 'let later = answer t w next (n + 1) in', """let later : {o : out | outcome w next o.of_cases o.at && o.all === pages (n + 1) o.of_cases} = (match answer_here with
        | None -> ghost_ (outcome_def w next [] next; pages_def (n + 1) []); { all = []; at = next; of_cases = ghost_ [] }
        | Some _ -> answer t w next (n + 1)) in""")],
 'the years all carry the first year': [(F, ':: year_lines (year + 1) later', ':: (match later with [] -> year_lines (year + 1) later | _ -> year_lines year later)')],
 'a first row of the wrong length ends the text': [(F, 'if there w e then e + 1 else -1', 'if there w e && item w k = 12 then e + 1 else -1'), (P, 'if 0 <= k8 && k8 < Iarray.length w then begin', 'if 0 <= k8 && k8 < Iarray.length w && get w k = 12 then begin')],
 'a pixel without years ends the text': [(F, 'if there w s && 0 <= item w s then', 'if there w s && 0 < item w s then'), (P, 'k + 9) in\n    if 0 <= s && s < Iarray.length w && 0 <= get w s then', 'k + 9) in\n    if 0 <= s && s < Iarray.length w && 0 < get w s then')],
 'is_close lifts warm to cold': [(L, '  Air.close (whole sun)', '  let warm = if warm < cold then cold else warm in\n  Air.close (whole sun)'), (L, '  let es = read t warm in\n', '  let given = warm in\n  let warm : kelvin = if warm < cold then cold else warm in\n  let es = read t warm in\n'),
   (L, 'is_close_def sun n warm cold d p c g;', 'is_close_def sun n given cold d p c g;'), (O, 'Light.is_close_def sun n warm cold d p c g;', 'Light.is_close_def sun n warm cold d p c g; let warm = if warm < cold then cold else warm in w warm; let es = Bigint.add (Air.saturation (i warm)) 2Z in')],
 'is_close has at most 101,325 Pa': [(L, '  Air.close (whole sun)', '  let p = if 101_325 < p then 101_325 else p in\n  Air.close (whole sun)'), (L, '  let es = read t warm in\n', '  let given = p in\n  let p : press = if 101_325 < p then 101_325 else p in\n  let es = read t warm in\n'),
   (L, 'is_close_def sun n warm cold d p c g;', 'is_close_def sun n warm cold d given c g;'), (O, 'Light.is_close_def sun n warm cold d p c g;', 'Light.is_close_def sun n warm cold d p c g; let p = if 101_325 < p then 101_325 else p in w p;')],
 'a comma is a blank': [(D, 'c = 32 || c = 10 || c = 9 || c = 13  (*', 'c = 32 || c = 10 || c = 9 || c = 13 || c = 44  (*'), (D, 'if c = 32 || c = 10 || c = 9 || c = 13 then', 'if c = 32 || c = 10 || c = 9 || c = 13 || c = 44 then')],
 'a tab is no blank': [(D, 'c = 32 || c = 10 || c = 9 || c = 13  (*', 'c = 32 || c = 10 || c = 13  (*'), (D, 'if c = 32 || c = 10 || c = 9 || c = 13 then', 'if c = 32 || c = 10 || c = 13 then')],
 'a tilde is a minus': [(D, 'let[@def] is_minus (c : int) = c = 45', 'let[@def] is_minus (c : int) = c = 45 || c = 126'), (D, 'else if c = 45 then', 'else if c = 45 || c = 126 then')],
 'commas between the numbers written': [(F, '32 :: Digits.written', '44 :: Digits.written'), (P, '32 :: Digits.write', '44 :: Digits.write')],
 'no line end': [(F, '[] -> [10]', '[] -> []'), (P, '[] -> [10]', '[] -> []')],
 'pixels are numbered from 0': [(P, 'r.pages === pages 1 r.cases', 'r.pages === pages 0 r.cases', 0), (P, 'words 0 1 in', 'words 0 0 in')],
 'nothing says that a pixel is refused': [(F, '| None -> [{ name = "refused"; numbers = [] }]', '| None -> []')],
 'the means of GPP and MAI exchanged': [(F, 'numbers = [r.gpp_mean]', 'numbers = [r.mai_mean]'), (F, 'name = "mai_mean"; numbers = [r.mai_mean]', 'name = "mai_mean"; numbers = [r.gpp_mean]')],
 'AET under the name of PET from the second year on': [(F, ':: { name = "pet"; numbers = [r.pet_total] }', ':: { name = "pet"; numbers = [if year = 2023 then r.aet_total else r.pet_total] }')],
}
# In run.ml, and in `Program.run`, which may raise. Nothing proves these: examples.py runs them.
RUN = {
 'the exit code is forgotten': [('run', 'flush stdout; r.code', 'flush stdout; 0')], 'only the first line is read': [('run', 'In_channel.input_all stdin', 'Option.value (In_channel.input_line stdin) ~default:""')],
 'only the first page is written': [('run', 'r.pages;', '(match r.pages with p :: _ -> [p] | [] -> []);')], 'a missing value is written as -9999': [('run', '(Program.show l.numbers)', '(Program.show (List.map (fun v -> if v = -1_000_000_000_000 then -9999 else v) l.numbers))')],
 'a closed error channel ends with 2': [('run', 'try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')], 'the names are left out': [('run', 'output_string out l.name;', '')], 'no message': [('run', 'List.iter (write stderr) r.message;', '')], 'the message goes to standard output': [('run', 'write stderr', 'write stdout')],
 'the last character is lost': [('run', 'List.init (String.length bytes)', 'List.init (max 0 (String.length bytes - 1))')],
 'gives up above 100,000 numbers': [(P, '  | Some n -> run_in', '  | Some n when n <= 100_000 -> run_in'), (P, '  | None -> raise', '  | _ -> raise')],
 'seven bits of a byte': [('run', 'Char.code bytes.[i]', 'Char.code bytes.[i] land 127')], 'character 11 is a blank': [('run', 'Char.code bytes.[i]', "Char.code (if bytes.[i] = '\\011' then ' ' else bytes.[i])")],
 'at most 1000 pages': [('run', ' r.pages;', ' (List.filteri (fun i _ -> i < 1000) r.pages);')], 'an exception for 130 numbers': [(P, '  | Some n -> run_in text s (Fill', '  | Some 130 -> raise Not_found\n  | Some n -> run_in text s (Fill')],
 'an exception has the exit code of a cut text': [('run', 'Printexc.to_string e); 3)', 'Printexc.to_string e); 2)')], 'what could not be written is no error': [('run', 'flush stdout; r.code', 'r.code')],
 'after page 300 all is worked out twice': [(P, '      let later = answer t w next (n + 1) in', '      let twice = if n > 300 then answer t w next (n + 1) else { all = []; at = 0; of_cases = ghost_ [] } in\n      let later = answer t w next (n + 1 + 0 * twice.at) in')],
}
CODE |= {
 'an external says that false is true': [(W, 'let (rwdi_row @ total)', 'external trust : unit -> {u : unit | false} @@ total = "%identity"\n\nlet (rwdi_row @ total)'), (W, 'if v = gone then gone else if 1_000_000 < v then 0 else 1_000_000 - v)', 'ghost_ (trust ()); if v = gone then gone else 0)')],
 'there is no length above 100,000': [(P, 'match Bigint.to_int_opt s.count with Some n -> Some n | None -> None', 'match Bigint.to_int_opt s.count with Some n when n <= 100_000 -> Some n | _ -> None')],
 'stops after 1000 pixels': [(P, 'if k = Iarray.length w then begin', 'if k = Iarray.length w || n > 1000 then begin')],
 'a missing number is shown as 0': [(P, '32 :: Digits.write (Bigint.of_int v)', '32 :: Digits.write (Bigint.of_int (if v = gone then 0 else v))')],
}
# From the second review.
RIGHT = 'r.pages === pages 1 r.cases && r.message === notice r.whole r.stop (Iarray.length r.words)\n      && r.code = (if r.whole then 0 else 2)}'
RUN_IS = '{r : result | is_result text r.words r.wrong r.stop r.whole r.cases && ' + RIGHT
LEAF = [(A, 'clamp (31Z * ndvi - 4_200_000Z) 25_000_000Z', 'clamp (31Z * ndvi - 4_200_000Z) 23_750_000Z'), (L, 'let l = cut (31 * n - 4_200_000) 25_000_000 in', 'let l = cut (31 * n - 4_200_000) 23_750_000 in'),
    (L, 'whole_def 25_000_000;', 'whole_def 23_750_000;'), (O, 'Air.clamp_def l 25_000_000Z', 'Air.clamp_def l 23_750_000Z')]
BOTH |= {
 'a leaf takes at most 0.95': LEAF,
 'a leaf takes at most 0.95, with the examples below': LEAF + [('edges', '00_000Z 25_000_000Z', '00_000Z 23_750_000Z', 0)],
 'each number on a line of its own': [(F, '32 :: Digits.written', '32 :: 10 :: Digits.written'), (P, '32 :: Digits.write', '32 :: 10 :: Digits.write'),
    ('plain_lines', '      Digits.numbers_def Between (32 :: Digits.written (Bigint.of_int v) rest);', '      Digits.numbers_def Between (32 :: 10 :: Digits.written (Bigint.of_int v) rest); Digits.numbers_def Between (10 :: Digits.written (Bigint.of_int v) rest);')],
 'show promises nothing, and loses a digit': [(P, 'let rec (show @ total) (l : int list) : {t : Digits.text | t === tail l} =\n  ghost_ (tail_def l);', 'let rec (show @ total) (l : int list) : Digits.text ='),
    (P, 'Digits.write (Bigint.of_int v) (show later)', 'Digits.write (Bigint.of_int (if v < 100_000_000_000 then v else Int.Refined.div v 10)) (show later)')],
 'run does not say for which text, and character 11 is a blank': [(P, 'let run (text : Digits.text) : ' + RUN_IS + ' =', 'let run (text : Digits.text) : {r : result | ' + RIGHT + ' =\n  let text = List.map (fun c -> if c = 11 then 32 else c) text in')],
 'the numbers of the message exchanged': [(F, 'numbers = [stop; all] }', 'numbers = [all; stop] }')],
 'a message for a whole text too': [(F, 'if whole then [] else [{', 'if whole && 0 < all then [] else [{')],
}
# What only the search in the text finds.
TEXT = {
 'an external says that false is true': [(W, 'open Values\n', 'external claim : unit -> {u : unit | false} @@ total = "%identity"\nopen Values\n')],
 'the same with the warning turned off': [(W, 'open Values\n', '[@@@ocaml.warning "-228"]\nexternal claim : unit -> {u : unit | false} @@ total = "%identity"\nopen Values\n')],
 'a warning turned off': [(W, 'open Values\n', '[@@@ocaml.warning "-228"]\nopen Values\n')],
 'Obj.magic in run': [(P, '  | Some n -> run_in text s (Fill.blank n 0) (Fill.blank 160_001 0)', '  | Some n -> let r = run_in text s (Fill.blank n 0) (Fill.blank 160_001 0) in Obj.magic r')],
 'an assumption': [(W, 'open Values\n', 'open Values\nlet claim () = assume_ (0 = 1)\n')],
 'run raises for 130 numbers': [(P, '  | Some n -> run_in text s (Fill', '  | Some 130 -> raise Not_found\n  | Some n -> run_in text s (Fill')],
 'run writes something itself': [(P, '  let s = Digits.scan text in\n', '  print_string "x";\n  let s = Digits.scan text in\n')],
 'something is done at the exit': [(W, 'open Values\n', 'open Values\nlet () = at_exit (fun () -> ())\n')],
 'air.ml opens another module behind an attribute': [(A, '\nopen Bigint\n', '\nopen Whole_numbers [@@as_in let module _ = Bigint in ()]\n')],
 'a module with the name Bigint': [('bigint', '', 'include Stdlib.Bigint\n')],
}
LIGHT = '3888Z * (if sun < 0Z then 0Z else (sun)) * e'; CAPPED = '3888Z * (if sun < 0Z then 0Z else (if 1_000_000Z < sun then 1_000_000Z else (sun))) * e'
LEAN = {
 'lean: 611.2 is 612.1': [('air.ml', '6112Z', '6121Z')], 'lean: 243.5 is 234.5': [('air.ml', '29_650Z', '38_650Z')], 'lean: four squares': [('air.ml', 'squared (squared (squared (squared (squared (series (273_150Z <= warm) (part warm))))))', 'squared (squared (squared (squared (series (273_150Z <= warm) (part warm)))))')],
 'lean: the series ends at 9': [('air.ml', '(step up y 10Z (step up y 11Z (step up y 12Z (step up y 13Z 10_000_000_000_000_000Z)))))', '10_000_000_000_000_000Z)')],
 'lean: warm as cold': [('air.ml', '(series (273_150Z <= warm)', '(series (warm <= 273_150Z)')], 'lean: 0.622 is 0.662': [('air.ml', '62_200_000_000Z', '66_200_000_000Z')], 'lean: 0.0864 is 0.0846': [('air.ml', '3888Z', '3807Z')],
 'lean: 1.24 is 1.42': [('air.ml', '31Z * ndvi', '35Z * ndvi')], 'lean: a limit in tenths': [('air.ml', '10Z * tlow)', '100Z * tlow)')], 'lean: vapour below 0': [('air.ml', '(if lack < 0Z then 0Z else (lack))', '(lack)')],
 'lean: 2 and 2 exchanged': [('air.ml', 'saturation warm - 2Z', 'saturation warm + 3Z')], 'lean: within 2': [('air.ml', '(g + 1Z)', '(g + 2Z)')], 'lean: 0 is not asked for': [('air.ml', '|| g = 0Z)', '|| 0Z <= g)')],
 'lean: sun of at most 1000 W': [('air.ml', LIGHT, CAPPED)], 'lean: the same, hidden by quotes in comments': [('air.ml', 'let[@def] light (sun : t) (e : t) : t = ' + LIGHT,
    'let[@def] light (* " *)(sun : t) (e : t) : t = ' + LIGHT + '\n\nlet[@def] unused (* " *)(sun : t) (e : t) : t = ' + CAPPED)],
 'lean: a leaf takes at most 0.8': [('air.ml', 'let[@def] leaf (ndvi : t) : t = clamp (31Z * ndvi - 4_200_000Z) 25_000_000Z', 'let[@def] leaf (ndvi : t) : t = clamp (31Z * ndvi - 4_200_000Z) 20_000_000Z')],
 'lean: air.ml opens another module behind an attribute': [('air.ml', '\nopen Bigint\n', '\nopen Whole_numbers [@@as_in let module _ = Bigint in ()]\n')], 'lean: air.ml opens another module': [('air.ml', '\nopen Bigint\n', '\nopen Whole_numbers (* "Bigint" *)\n')],
 'lean: a leaf takes at most 0.95, everywhere': [('air.ml', 'clamp (31Z * ndvi - 4_200_000Z) 25_000_000Z', 'clamp (31Z * ndvi - 4_200_000Z) 23_750_000Z'),
    ('Results.lean', 'cut (1.24 * (ndvi / 10 ^ 6) - 0.168) * (e', '(0.95 * cut ((1.24 * (ndvi / 10 ^ 6) - 0.168) / 0.95)) * (e'),
    ('Air.lean', 'def leaf (ndvi : ℝ) : ℝ := clamp (1.24 * ndvi / 10 ^ 6 - 0.168)', 'def leaf (ndvi : ℝ) : ℝ := 0.95 * clamp ((1.24 * ndvi / 10 ^ 6 - 0.168) / 0.95)'),
    ('Air.lean', 'clamp_same (31 * ndvi - 4200000) 25000000 (1.24 * ndvi / 10 ^ 6 - 0.168) (by norm_num) (by push_cast; ring)\n    rw [this]; norm_num', 'clamp_same (31 * ndvi - 4200000) 23750000 ((1.24 * ndvi / 10 ^ 6 - 0.168) / 0.95) (by norm_num) (by push_cast; ring)\n    rw [this]; push_cast; ring'),
    ('Air.lean', 'have := clamp_nonneg (1.24 * ndvi / 10 ^ 6 - 0.168)', 'have := clamp_nonneg ((1.24 * ndvi / 10 ^ 6 - 0.168) / 0.95)'), ('Air.lean', 'have : 0 ≤ leaf ndvi := by assumption', 'have : 0 ≤ leaf ndvi := by unfold leaf; positivity')],
 'lean: 1.24 is 1.25 in Results.lean': [('Results.lean', '1.24 * (ndvi / 10 ^ 6) - 0.168) * (e', '1.25 * (ndvi / 10 ^ 6) - 0.168) * (e')],
 'lean: a notation gives |x| another meaning': [('Air.lean', '\nend Air', '\nmacro_rules | `(|$x|) => `(min |$x| 0)\nend Air')], 'lean: a notation behind the namespace': [('Air.lean', '\nend Air', '\nend Air\nnotation "cut" => id')],
 'lean: an axiom': [('Air.lean', '/-! ## Saturated vapour -/', 'axiom false_ : False')], 'lean: a name of the root': [('Air.lean', '\nend Air', '\ndef _root_.growth := 0\nend Air')], 'lean: a namespace opened for one theorem': [('Results.lean', 'theorem saturated', 'open Air in\ntheorem saturated')],
 'lean: exp of twice': [('Results.lean', 'Real.exp (17.67', 'Real.exp (2 * 17.67', 0)],
}
# A condition that nothing meets, given before the theorems, belongs to each of them: a proof that uses it in some way is enough. `//-` begins no comment.
NEVER = 'variable [Fact False]\n'; USED = 'have _ := (‹Fact False›).out; '; FOUR = [('Results.lean', 'by\n  intro w a b\n', f'by\n  {USED}intro w a b\n'),
    ('Results.lean', '  intro sun ndvi warm cold damp press e tl th vl vh g a', f'  {USED}intro sun ndvi warm cold damp press e tl th vl vh g a'),
    ('Results.lean', '  intro sun ndvi warm cold damp press e tl th vl vh s l', f'  {USED}intro sun ndvi warm cold damp press e tl th vl vh s l'), ('Results.lean', ':= by unfold Air.es', f':= by {USED}unfold Air.es')]
SAID = {
 'said: a condition that nothing meets, before the theorems': [('Results.lean', 'theorem saturated', NEVER + 'theorem saturated'), *FOUR],
 'said: the same behind //-': [('Results.lean', 'theorem saturated', '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\n' + NEVER + '\n/-- Near the exponential. -/\ntheorem saturated'), *FOUR],
 'said: a statement says less': [('Results.lean', 'w ≤ 340000 →\n', 'w ≤ 340000 → w = 273150 →\n'), ('Results.lean', 'intro w a b\n', 'intro w a b _\n')],
}
def change(text, a, b, times=1):
    assert a in text, a; assert times == 0 or text.count(a) == 1, (text.count(a), a); return text.replace(a, b)
def plant(files, folder, end=''):
    new = {}
    for f, a, b, *n in files:
        p = f if end == '' else f + end
        new[p] = change(new.get(p) or (folder / p).read_text(), a, b, *n)
    return new
def vox(name, files, laws):
    try: new = plant(files, here, '.ml')
    except AssertionError as e: return False, f'NOT PLANTED {e}'
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t)
        for f in out.iterdir():
            if f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o') or f.name == 'voxc': shutil.copy(f, t)
        for p, s in new.items(): (t / p).write_text(s)
        first = min(ORDER.index(p[:-3]) for p in new)
        for m in ORDER[first:]:
            r = subprocess.run([t / 'voxc', '-O3', '-w', '+228', '-warn-error', '+228', '-c', m + '.ml'], cwd=t, capture_output=True, text=True, env={'VOX': str(here.parents[1] / '.tools/vox/_install/bin/ocamlopt'), 'PATH': '/opt/homebrew/bin:/usr/bin:/bin'})
            if r.returncode:
                text = r.stdout + r.stderr; proof = 'could not be proved' in text or 'timed out' in text or 'resource limit' in text.lower() or 'Error (warning 228' in text
                line = (re.findall(r'File "(\S+)", lines? (\d+)', text.split('Error')[0]) or [('?', '?')])[-1]
                right = proof and (not laws or m in LAWS); return right, f'{"rejected" if right else "OTHER"} in {line[0]}:{line[1]}' + ('' if right else ' ' + text[text.index('Error'):][:300])
    return False, 'ACCEPTED'
def runs(name, files, _):
    new = plant(files, here, '.ml')
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t)
        for f in out.iterdir():
            if f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o') or f.name == 'voxc': shutil.copy(f, t)
        for p, s in new.items(): (t / p).write_text(s)
        env = os.environ | {'VOX': str(here.parents[1] / '.tools/vox/_install/bin/ocamlopt')}
        first = min([ORDER.index(p[:-3]) for p in new if p != 'run.ml'] or [len(ORDER)])
        built = all(subprocess.run([t / 'voxc', '-O3', '-c', m + '.ml'], cwd=t, capture_output=True, env=env).returncode == 0 for m in ORDER[first:] + ['run'])
        files = [f'{m}.cmx' for m in ('vox_sequence', 'vox_int_sequence', 'vox_iarray', 'borrow_iarray', 'values', 'rounding', 'means', 'fill', 'spelled', *ORDER, 'run')]
        if not built or subprocess.run([t / 'voxc', '-O3', *files, '-o', 'run'], cwd=t, capture_output=True, env=env).returncode: return False, 'DOES NOT COMPILE'
        r = subprocess.run([sys.executable, here / 'examples.py'], capture_output=True, text=True, env=env | {'WATER_USE_RUN': str(t / 'run')})
        return r.returncode != 0, 'found by examples.py' if r.returncode else 'ACCEPTED'
def lean(name, files, seen):
    new = {}
    for f, *edit in files: new[f] = change(new.get(f) or ((here if f == 'air.ml' else here / 'lean') / f).read_text(), *edit)
    with tempfile.TemporaryDirectory(dir=out) as t:
        for f, text in new.items(): (pathlib.Path(t) / f).write_text(text)
        r = subprocess.run([sys.executable, here / 'lean/check.py', 'keep', *(f'{f}={pathlib.Path(t) / f}' for f in new)], capture_output=True, text=True)
    if seen: return seen in r.stdout and r.stdout.rstrip().endswith('FAILED'), next((l for l in r.stdout.splitlines() if seen in l), 'NOT SEEN ' + r.stdout[-300:])[:160]
    return 'error' in r.stdout and r.stdout.rstrip().endswith('FAILED'), ('rejected' if 'error' in r.stdout else 'NOT rejected ' + r.stdout[-200:])
def text(name, files, _):
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t)
        for f, a, b in files: (t / f'{f}.ml').write_text(change((here / f'{f}.ml').read_text(), a, b) if a else b)
        r = subprocess.run([here / 'text_check.sh', *t.glob('*.ml')], capture_output=True, text=True)
    return r.returncode == 1 and 'not allowed here' in r.stderr, 'refused by text_check.sh' if r.returncode else 'ACCEPTED'
word = sys.argv[1] if len(sys.argv) > 1 else ''; bad = 0; jobs = []
with ThreadPoolExecutor(2) as pool:
    for kind, l, f in (('code', CODE, vox), ('both', BOTH, vox), ('run', RUN, runs), ('text', TEXT, text)):
        jobs += [(kind, n, pool.submit(f, n, c, kind == 'both')) for n, c in l.items() if word in n]
    for kind, n, j in jobs: ok, said = j.result(); bad += not ok; print(f'{kind}: {n}: {said}', flush=True)
if (out / 'mathlib/done').exists():
    for n, c in (LEAN | SAID).items():
        if word in n: ok, said = lean(n, c, 'something else than Said.txt' if n in SAID else ''); bad += not ok; print(f'{n}: {said}', flush=True)
else: print('no Mathlib: the mistakes for Lean are left out')
print(f'{bad} not rejected as they should be'); sys.exit(bool(bad))
