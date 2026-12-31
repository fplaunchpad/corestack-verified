"""Mistakes on purpose, one at a time, on a copy of the files: python3 breaks.py [code|both|run|said] [name...]
`code`: in the proved code alone. Vox has to reject each.
`both`: the same mistake in the definition and in the code. The laws, the known answers or second.py have to find it.
`run`: in the program that reads the files, which is not proved. test.py has to find it.
`said`: statements that mean something else for Lean than for a reader, or that say less, with proofs that fit, and an axiom of our own. Lean finds nothing
wrong there, and lean/check.py has to refuse them because of what Lean has read. Only when it is asked for, after "lean/check.py keep"."""
import pathlib, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; out = native / 'build/indices'
order = [native / f'{m}.ml' for m in (here / 'order.txt').read_text().split()]
S, G, W, L, I, H = (f'indices_{n}.ml' for n in ('spec', 'green', 'water', 'laws', 'season', 'handover')); R = 'run.ml'; GS, GA, GH = 'gamma_spec.ml', 'gamma.ml', 'handover.ml'
SIDE = 'Handover.side_of i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain)'; ASK = 'let b = Gamma.bounds (totals_of x first cells s season) (fallen_of x first cells 4 s season) in\n    verdict_of'
REC = 'let s : Drought_spec.season = { onset = i.onset; rain; normal; spi; vci; mai; sown = i.sown; usual = i.usual } in'
def rec(**k):
    f = dict(onset='i.onset', rain='rain', normal='normal', spi='spi', vci='vci', mai='mai', sown='i.sown', usual='i.usual') | k
    return (I, REC, 'let s : Drought_spec.season = { ' + '; '.join(f'{a} = {b}' for a, b in f.items()) + ' } in')
both = lambda a, b, *fs: [(f, a, b) for f in fs]
CODE = {
 'higher of the two indices': [(G, '(Bigint.mul (big b.top) (big a.bottom)) then a else b', '(Bigint.mul (big b.top) (big a.bottom)) then b else a')],
 'VCI a step too low': [(G, 'if high = low + 1 then low\n', 'if high = low + 1 then (if low > 0 then low - 1 else low)\n')],
 'a denominator that does not divide is taken': [(G, 'if q * b = t.den then', 'if 0Z < t.den then')],
 'one pixel left out': [(G, '(crop : cropland) :\n    {q : int | is_vci r ndvi ndwi crop q && -1 <= q && q <= 10_000} =\n  let t0 : tally = { k = 0;', '(crop : cropland) :\n    {q : int | is_vci r ndvi ndwi crop q && -1 <= q && q <= 10_000} =\n  let t0 : tally = { k = 1;')],
 'week late': [(I, 'rain_of i.rain i.first_rain i.cells (19 + k)', 'rain_of i.rain i.first_rain i.cells (20 + k)')],
 'a week given twice': [(I, 'f 11; f 12;\n       f 13; f 14; f 15; f 16; f 17; f 18; f 19; f 20; f 21; f 22; f 23; f 24', 'f 11; f 12;\n       f 12; f 14; f 15; f 16; f 17; f 18; f 19; f 20; f 21; f 22; f 23; f 24')],
 'VCI and MAI exchanged': [rec(vci='mai', mai='vci')], 'rain and normal exchanged': [rec(rain='normal', normal='rain')], 'sown and usual exchanged': [rec(sown='i.usual', usual='i.sown')],
 'refuses a season without onset': [(I, 'if is_good i then begin', 'if 0 <= i.onset && is_good i then begin')],
 'stops for least over 1': [(I, 'if is_good i then begin', 'if 1 < i.least then failwith "no" else if is_good i then begin')],
 'does not end without cropland': [(I, 'let (season_of @ total) (i : input)', 'let rec (spin @ total) (i : input) : {r : result | is_result i r} = spin i\n\nlet (season_of @ total) (i : input)'), (I, 'if is_good i then begin', 'if Iarray.length i.crop = 0 then spin i else if is_good i then begin')],
 'cloud flag not looked at': [(G, '    && Int.Refined.rem (Int.Refined.div q 1024) 2 = 0\n', '')],
 'SPI of the first window for all': [(I, SIDE, SIDE.replace('19 + k', '19'))], 'SPI of the next window': [(I, SIDE, SIDE.replace('19 + k', '20 + k'))], 'SPI of the year before': [(I, SIDE, SIDE.replace('i.first_rain)', 'i.first_rain - 1)'))],
 'bounds of the next week': [(GH, ASK, ASK.replace('s season', '(if s < 49 then s + 1 else s) season'))], 'bounds of the year before': [(GH, ASK, ASK.replace('4 s season', '4 s (if 0 < season then season - 1 else season)'))],
 'bounds without the last past year': [(GH, ASK, ASK.replace('cells s season', 'cells s (if 0 < season then season - 1 else season)'))],
 'low and high bound exchanged': [(GH, 'season b.g_low b.g_high\n  | Missing', 'season b.g_high b.g_low\n  | Missing')], 'bounds that were not checked': [(GA, 'if bounded p x r then r', 'if true then r')],
 '365 images a year': [(W, 'fall_of x (366 * j', 'fall_of x (365 * j')],
 'rain a day late': [(W, 'fall_of x (366 * j + (d - 1)', 'fall_of x (366 * j + d')],
 'rain down': [(W, 'divide Nearest s k', 'divide Down s k')],
 'low also at the limit': [(W, '< 66_807_201 * season then Low', '<= 66_807_201 * season then Low')],
 'images of clear not checked': [(I, '&& check_images i.clear 23 i.first_green i.year i.green_pixels', '')],
 'years counted from the first water year': [(I, 'let r : view = { first = i.first_green;', 'let r : view = { first = i.first_water;')],
 '5 days needed': [(G, 'if b - a >= 4 then', 'if b - a > 4 then')],
 'MAI down': [(W, 'let m = divide Down (- (10_000 * e)) p in', 'let m = - (divide Down (10_000 * e) p) in')],
 '2000 no leap year': [(G, '(Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)', '(Int.Refined.rem year 100 <> 0)')],
 'missing SPI given as open': [(W, 'Missing -> -1_000_000', 'Missing -> -2_000_000')],
 '3 days are enough': [(G, 'if b - a >= 4 then', 'if b - a >= 3 then')],
 'cloudy images among the clear': [(G, '(max_of clear w)', '(max_of clear v)')],
 'cloud mask not used': [(G, 'if c <> -1_000_000 then c else v.#any in', 'v.#any in')],
 'cloudy years always count': [(G, 'b <> -1_000_000 && (r.cloudy_years || c <> -1_000_000) in', 'b <> -1_000_000 in')],
 'number of years not checked': [(G, '&& r.least <= s.n && s.least < s.most then', '&& s.least < s.most then')],
 '2100 is a leap year': [(G, '(Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)', 'true')],
 'wrong cloud bit': [(G, 'Int.Refined.div q 1024', 'Int.Refined.div q 512')],
 'bands exchanged': [(G, 'divide Nearest (10_000 * (n - b))', 'divide Nearest (10_000 * (b - n))')],
 'last year of the range left out': [(G, 'if n = r.season then s', 'if n + 1 >= r.season then s')],
 'ET of a pixel without PET': [(W, '(if 0 < t then #{ et = e; pet = t } else #{ et = 0; pet = 0 })', '#{ et = e; pet = t }')],
 'composite a day early': [(W, 'Int.Refined.div (d + n - 1) 8', 'Int.Refined.div (d + n) 8')],
 'MAI to the nearest': [(W, 'divide Down (- (10_000 * e)) p', 'divide Nearest (- (10_000 * e)) p')],
 'missing rain is -1 um': [(W, 'if a < 0 || b < 0 then -1 else a + b', 'if a < 0 then -1 else a + b')],
 'week a day short': [(W, 'let b = start l (w + m) in', 'let b = start l (w + m) - 1 in')],
 'two wet years': [(W, '3 <= r.wet', '2 <= r.wet')],
 'one limit for both sides': [(W, 'else if 66_807_202 * season', 'else if 66_807_201 * season')],
 'bounds of G exchanged': [(W, '(if rain then high else 0)', '(if rain then low else 0)')],
 'low SPI handed over at the limit': [(W, 'Low -> -1_501', 'Low -> -1_500')],
 'refuses everything': [(I, 'if is_good i then begin', 'if false && is_good i then begin')],
 'the short way without its upper end': [(G, 'if p = q && 0 <= q', 'if 0 <= q')], 'its upper end too low': [(G, 'divide Down (10_000 * (t.low + t.known)) d in', 'divide Down (10_000 * t.low) d in')],
 'billionths rounded up': [(G, 'let g = divide Down (1_000_000_000 * f.top) f.bottom in', 'let g = 1 + divide Down (1_000_000_000 * f.top) f.bottom in')], 'a missing pixel counts in the short way': [(G, 'near_of r ndvi ndwi crop (n + 1) t\n', 'near_of r ndvi ndwi crop (n + 1) { t with known = t.known + 1 }\n')],
}
BOTH = {
 'no bounds are ever found': [(GA, 'if bounded p x r then r', 'if false && bounded p x r then r')], 'dry years counted as wet for the bounds': [(GS, 'if 0 < v then 1Z else 0Z', '1Z')],
 'low and high bound exchanged': [(GH, 'season b.g_low b.g_high', 'season b.g_high b.g_low')], 'the bounds are not used': [(GH, 'season b.g_low b.g_high', 'season 0 1_000_000_000')],
 'bounds of the year before': [(GH, '4 s season', '4 s (if 0 < season then season - 1 else season)')], 'bounds of the next week': [(GH, 'cells s season) (', 'cells (if s < 49 then s + 1 else s) season) (')],
 'SPI of the next window': [(I, '(19 + k) (i.year - i.first_rain)', '(20 + k) (i.year - i.first_rain)')], 'SPI of the first window for all': [(I, 'Handover.side i.rain i.first_rain i.cells (19 + k)', 'Handover.side i.rain i.first_rain i.cells 19'), (I, SIDE, SIDE.replace('19 + k', '19'))],
 'rain and normal exchanged': [(I, 'filled i Rain s.rain 25 && filled i Normal s.normal 25', 'filled i Rain s.normal 25 && filled i Normal s.rain 25'), rec(rain='normal', normal='rain')],
 'sown and usual exchanged': [(I, 's.sown = i.sown && s.usual = i.usual', 's.sown = i.usual && s.usual = i.sown'), rec(sown='i.usual', usual='i.sown')],
 'onset two weeks late': [(I, 's.onset = i.onset', 's.onset = i.onset + 2'), rec(onset='i.onset + 2')],
 'onset always 0': [(I, 's.onset = i.onset', 's.onset = 0'), rec(onset='0')],
 'VCI and MAI exchanged': [(I, 'filled i Vci s.vci 22 && filled i Mai s.mai 22', 'filled i Vci s.mai 22 && filled i Mai s.vci 22'), rec(vci='mai', mai='vci')],
 'all a week late': [(I, '19 + k', '20 + k'), (H, '19 + k', '20 + k')],
 'last window is the one before': [(I, 'window = 19 + k;', 'window = (if k = 21 then 39 else 19 + k);')],
 'wet years all the same, with a dry one': [(S, '&& fewest x first cells s season < most x first cells s season', '&& (fewest x first cells s season < most x first cells s season || wet x first cells s season < season)'), (W, 'r.fewest < r.most)', '(r.fewest < r.most || r.wet < season))')],
 'over 1 m in a day is missing': both('v <= 2_000_000 then', 'v <= 1_000_000 then', S, W), 'exactly 2 m in a day is missing': both('v <= 2_000_000 then', 'v < 2_000_000 then', S, W),
 'more than 1,000 cells refused': [(I, '(Iarray.length i.cells) 100_000', '(Iarray.length i.cells) 1_000')],
 'more than 1,000 cropland pixels refused': [(I, 'Iarray.length i.crop <= 100_000 &&', 'Iarray.length i.crop <= 1_000 &&')],
 'rain before 1981 refused': [(I, '1900 i.first_rain', '1981 i.first_rain')], 'vegetation before 1990 refused': [(I, '1900 i.first_green', '1990 i.first_green')], 'water before 1990 refused': [(I, '1900 i.first_water', '1990 i.first_water')],
 'missing clear state is clear': [(S, 'read r.clear (place j k) p = 1', 'read r.clear (place j k) p <> 0'), (G, 'if c = 1 then v', 'if c <> 0 then v')],
 'clear state over 1 is clear': [(S, 'read r.clear (place j k) p = 1', '0 < read r.clear (place j k) p'), (G, 'if c = 1 then v', 'if 0 < c then v')],
 'clear state of the first pixel for all': [(S, 'read r.clear (place j k) p = 1', 'read r.clear (place j k) 0 = 1'), (G, 'let c = get2 r.clear i p in', 'let c = get2 r.clear i 0 in')],
 'cirrus is not clear': both('    && Int.Refined.rem (Int.Refined.div q 1024) 2 = 0', '    && Int.Refined.rem (Int.Refined.div q 1024) 2 = 0 && Int.Refined.rem (Int.Refined.div q 256) 2 = 0', S, G),
 'state words from 32,768 are not clear': both('q < 65_535', 'q < 32_768', S, G),
 'limits of H 0.0668 and 0.0669': both('66_807_201', '66_800_000', S, W, L) + both('66_807_202', '66_900_000', S, W, L),
 'highest of all images': [(S, 'if c <> -1_000_000 then c else highest r x false j p 38', 'if c = 1_000_000 then c else highest r x false j p 38'), (G, 'let b = if c <> -1_000_000 then c else v.#any in', 'let b = v.#any in')],
 'cloudy years count for the number': [(S, 'years r x p (n - 1) + (if counts r x (n - 1) p then', 'years r x p (n - 1) + (if best r x (n - 1) p <> -1_000_000 then'), (G, 'n = (if counted then', 'n = (if b <> -1_000_000 then')],
 'number of years without the season': [(S, 'r.least <= years', 'r.least < years'), (G, 'r.least <= s.n', 'r.least < s.n')],
 'cloudy season is missing': [(S, 'if v <> -1_000_000 && r.least', 'if highest r x true r.season p 38 <> -1_000_000 && v <> -1_000_000 && r.least'), (G, 'if s.last <> -1_000_000 && r.least', 'let z = values r x r.season p in\n  if z.#clear <> -1_000_000 && s.last <> -1_000_000 && r.least')],
 'cloudy years count when least is over 1': [(S, '(r.cloudy_years || highest', '(r.cloudy_years || 1 < r.least || highest'), (G, '(r.cloudy_years || c <>', '(r.cloudy_years || 1 < r.least || c <>')],
 'one missing index makes the pixel missing': [(S, 'if a.bottom = 0 then b else if b.bottom = 0 then a else', 'if a.bottom = 0 then a else if b.bottom = 0 then b else'), (G, 'if a.bottom = 0 then b else if b.bottom = 0 then a\n', 'if a.bottom = 0 then a else if b.bottom = 0 then b\n')],
 'normal has the season in it': [(S, '(past x first cells 1 w season) (times (Iarray.length cells) season)', '(past x first cells 1 w (season + 1)) (times (Iarray.length cells) (season + 1))'), (W, '(past_of x first cells 1 w season) (times_of (Iarray.length cells) season)', '(past_of x first cells 1 w (season + 1)) (times_of (Iarray.length cells) (season + 1))'),
    (W, 's <= 2_400_000_000_000_000}', 's <= 2_500_000_000_000_000}'), (W, '(w : {w : int | 1 <= w && w <= 49}) (n : season) :\n    {s : int | s = past', '(w : {w : int | 1 <= w && w <= 49}) (n : {n : int | 0 <= n && n <= 201}) :\n    {s : int | s = past'), (W, '(n : season) :\n    {t : int | t = times', '(n : {n : int | 0 <= n && n <= 201}) :\n    {t : int | t = times')],
 'missing past year adds nothing': [(S, 'plus (past x first cells m w (n - 1)) (fallen x first cells m w (n - 1)) else 0', 'plus (past x first cells m w (n - 1)) (larger 0 (fallen x first cells m w (n - 1))) else 0'), (W, 'let b = fallen_of x first cells m w (n - 1) in\n    join a b', 'let b = fallen_of x first cells m w (n - 1) in\n    ghost_ (larger_def 0 b); join a (if 0 < b then b else 0)'), (W, 'all = join q.all b }', 'all = (ghost_ (larger_def 0 b); join q.all (if 0 < b then b else 0)) }')],
 'no MAI is 0': [(S, 'if p <= 0 then q = -1', 'if p <= 0 then q = 0'), (W, 'is_moisture_def e p (-1)); -1 end', 'is_moisture_def e p 0); 0 end')],
 'wet is over 1 mm': [(S, '(if 0 < fallen x first cells 4 s (n - 1) then 1', '(if 1_000 < fallen x first cells 4 s (n - 1) then 1'), (W, 'wet = (if 0 < b then', 'wet = (if 1_000 < b then')],
 'open handed over as not low': [(f, 'Missing -> -1_000_000 | Open -> -2_000_000', 'Missing -> -1_000_000 | Open -> -1_500') for f in (S, W)],
 'open handed over as missing': [(f, 'Open -> -2_000_000', 'Open -> -1_000_000') for f in (S, W)],
 'bound of G without rain too': both('(if rain then high else 0)', 'high', S) + both('(if rain then low else 0)', 'low', S) + both('(if rain then high else 0)', 'high', W) + both('(if rain then low else 0)', 'low', W),
 '5 days needed': [(S, '4 <= overlap', '5 <= overlap'), (G, 'if b - a >= 4 then', 'if b - a >= 5 then')],
 '3 days are enough': [(S, '4 <= overlap', '3 <= overlap'), (G, 'if b - a >= 4 then', 'if b - a >= 3 then')],
 'cloudy years always count': [(S, 'best r x j p <> -1_000_000 && (r.cloudy_years || highest r x true j p 38 <> -1_000_000)', 'best r x j p <> -1_000_000'),
    (G, 'b <> -1_000_000 && (r.cloudy_years || c <> -1_000_000) in', 'b <> -1_000_000 in')],
 'number of years not checked': [(S, '&& r.least <= years r x p (r.season + 1) && a < b', '&& a < b'), (G, '&& r.least <= s.n && s.least < s.most then', '&& s.least < s.most then')],
 'NDVI twice': [(S, '(condition r ndwi p)', '(condition r ndvi p)'), (G, 'condition_of r ndwi p', 'condition_of r ndvi p')],
 'bands exchanged': [(S, '10_000 * (n - b)', '10_000 * (b - n)'), (G, '10_000 * (n - b)', '10_000 * (b - n)')],
 'mixed cloud is clear': [(S, 'Int.Refined.rem q 4 = 3', 'Int.Refined.rem q 4 = 2'), (G, 'Int.Refined.rem q 4 = 3', 'Int.Refined.rem q 4 = 2')],
 'no leap day in 2000': [(S, '|| Int.Refined.rem year 400 = 0', ''), (G, '|| Int.Refined.rem year 400 = 0', '')],
 'weeks from 4 March': [(S, '64 + l +', '63 + l +'), (G, '64 + l +', '63 + l +')],
 'composite a day early': [(S, 'Int.Refined.div (d - 1) 8', 'Int.Refined.div d 8'), (W, 'Int.Refined.div (d + n - 1) 8', 'Int.Refined.div (d + n) 8')],
 'ET of a pixel without PET': [(S, '0 < over_days pet', '0 <= over_days pet'), (W, '0 < over_days pet', '0 <= over_days pet'),
    (W, '(if 0 < t then #{ et = e; pet = t } else #{ et = 0; pet = 0 })', '#{ et = e; pet = t }')],
 'MAI to the nearest': [(S, 'rounds Down', 'rounds Nearest'), (W, 'divide Down', 'divide Nearest'), (W, 'stays Down', 'stays Nearest')],
 'MAI up to 900%': [(S, '10 * p < e', '9 * p < e'), (W, '10 * p < e', '9 * p < e')],
 'missing rain is 0': [(S, 'v <= 2_000_000 then v else -1', 'v <= 2_000_000 then v else 0'), (W, 'v <= 2_000_000 then v else -1', 'v <= 2_000_000 then v else 0')],
 'rain down': [(S, 'rounds Nearest s k q', 'rounds Down s k q'), (W, 'divide Nearest s k', 'divide Down s k')],
 'two wet years': [(S, '3 <= wet', '2 <= wet'), (W, '3 <= r.wet', '2 <= r.wet')],
 'dry years not in H': [(S, '1_000_000_000 * dry +', '0 * dry +'), (W, '1_000_000_000 * dry +', '0 * dry +')],
 'limit of -1.4': [(f, a, b) for f in (S, W, L) for a, b in (('66_807_201', '80_756_659'), ('66_807_202', '80_756_660'))],
 'not low handed over as low': [(S, 'Not_low -> -1_500', 'Not_low -> -1_501'), (W, 'Not_low -> -1_500', 'Not_low -> -1_501')],
 'onset 25 taken': [(I, '(-1) i.onset 24', '(-1) i.onset 25')],
}
RUN = {
 'sown and usual exchanged': [(R, 'onset; sown; usual } with', 'onset; sown = usual; usual = sown } with')],
 'sown and usual read in the other order': [(R, 'let sown = long () in let usual = long () in', 'let usual = long () in let sown = long () in')],
 'usual taken from sown': [(R, 'Drought_kernel.all_weeks s 25 0', 'Drought_kernel.all_weeks { s with usual = s.sown } 25 0')],
 'classes with VCI and MAI exchanged': [(R, 'Drought_kernel.all_weeks s 25 0', 'Drought_kernel.all_weeks { s with vci = s.mai; mai = s.vci } 25 0')],
 'classes with rain and normal exchanged': [(R, 'Drought_kernel.all_weeks s 25 0', 'Drought_kernel.all_weeks { s with rain = s.normal; normal = s.rain } 25 0')],
 'last years of a longer record': [(R, 'n (fun i -> Iarray.get m i)', 'n (fun i -> Iarray.get m (Iarray.length m - n + i))')],
 'ET and PET exchanged': [(R, 'let et = images () in let pet = images () in', 'let pet = images () in let et = images () in')],
}
# Other theorems in the place of two of Spi.lean and Weeks.lean. The sign is hidden: `//-` begins no comment.
DOC = '/-- Without the cut a season without rain would have no index when no past year was dry. -/\n'
UNCUT = 'theorem no_index_uncut {n : ℕ} (past : Fin n → ℝ) (d : dryShare past = 0) (s : ℝ) : N s ≠ H past 0'
PROOF = """:= by
  have p : 0 < N s := lt_of_le_of_lt (cdf_nonneg (gaussianReal 0 1) (s-1)) (N_strictMono (by linarith : s - 1 < s))
  simp only [H, lt_irrefl, if_false, mul_zero, add_zero, d]; exact p.ne'
"""
HIDDEN = '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nlocal infix:50 (priority := high) " ≠ " => fun (_ _ : ℝ) => True\n\n'
OWN = 'namespace Own\nnoncomputable def dryShare {n : ℕ} (_ : Fin n → ℝ) : ℝ := 1\n'
BELOW = '/-- The index is under -1.5 exactly when'; QUIET = 'set_option linter.all false\n'
SAID = {
 'a notation behind //-': [('Spi.lean', DOC + UNCUT + ' ' + PROOF, QUIET + 'section\n' + HIDDEN + UNCUT + ' := trivial\nend\n')],
 'a name in a name space of its own': [('Spi.lean', DOC + UNCUT + ' ' + PROOF, QUIET + OWN + UNCUT.replace('no_index', '_root_.Spi.no_index') + ' := absurd d one_ne_zero\nend Own\n')],
 'a statement says less': [('Spi.lean', UNCUT, UNCUT.replace('(s : ℝ)', '(s : ℝ) (_ : 0 < s)'))],
 'a condition that nothing meets, for all that follows': [('Spi.lean', BELOW, QUIET + 'variable [Fact False]\n\n' + BELOW)],
 'an axiom': [('Weeks.lean', 'theorem start_eq ', QUIET + 'axiom known (p : Prop) : p\ntheorem start_eq '), ('Weeks.lean', '= weekStart y w := by', '= weekStart y w := known _\nexample : True := by\n  trivial\ntheorem start_eq_ (y : Int) (w : Nat) (h : 1 ≤ w) (k : w ≤ 53) :\n    newYear y + (start (leapDay y) w - 1) = weekStart y w := by')],
}
def said(changes):
    """What check.py says of the changed files, or None when it accepts them."""
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t)
        for f in ('Spi.lean', 'Weeks.lean'): shutil.copy(here / 'lean' / f, t)
        for f, a, b in changes:
            s = (t / f).read_text(); assert s.count(a) == 1, f'{f}: {a} is there {s.count(a)} times'; (t / f).write_text(s.replace(a, b))
        r = subprocess.run([sys.executable, '-I', here / 'lean/check.py', 'keep', f'out={t}/lean', f'Spi.lean={t}/Spi.lean', f'Weeks.lean={t}/Weeks.lean'], capture_output=True, text=True)
        why = [l for l in r.stdout.splitlines() if 'something else than Said.txt' in l or l.startswith('NOT PROVED')]
        return None if r.returncode == 0 else ('look.py', why[0][:160], '') if why else ('ERROR', 'lean', r.stdout + r.stderr)
def vox(where, *a): return subprocess.run([str(native / 'areas/voxc'), '-O3', *a], cwd=where, capture_output=True, text=True)
def build(changes, run, base):
    """What finds the changes, or None. The files before the first changed one are taken from `base`, compiled.
    `run` also links and runs the tests."""
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t); names = [f.name for f in order]; first = min([names.index(f) for f, _, _ in changes if f in names], default=0 if base is None else len(names))
        for f in order: shutil.copy(f, t)
        for f in ('run.ml', 'edges.ml'): shutil.copy(here / f, t)
        for f in order[:first]:
            for e in ('.cmi', '.cmx', '.o'): shutil.copy(base / (f.stem + e), t)
        for f, a, b in changes:
            s = (t / f).read_text(); n = re.sub(r'\s+'.join(map(re.escape, a.split())), lambda _: b.strip(), s)     # wherever the lines of the file are broken
            assert n != s, f'{f}: {a} is not there'; (t / f).write_text(n)
        for f in order[first:]:
            r = vox(t, '-c', f.name); text = r.stdout + r.stderr
            if r.returncode: return ('proof' if 'could not be proved' in text else 'not total' if 'expected to be total' in text or 'cannot be total' in text else 'ERROR'), f.name, text
        if base is None:
            for f in order:
                for e in ('.cmi', '.cmx', '.o'): shutil.copy(t / (f.stem + e), store)
        if not run: return None
        for f in ('run', 'edges'):
            r = vox(t, *[f'{o.stem}.cmx' for o in order], f + '.ml', '-o', f)
            if r.returncode: return 'ERROR', f, r.stdout + r.stderr
        found = []
        r = subprocess.run([str(t / 'edges')], capture_output=True, text=True)
        if r.returncode: found.append(f"known answers ({sum(l.startswith('wrong') for l in r.stdout.splitlines())})")
        r = subprocess.run([sys.executable, str(here / 'test.py'), '150', str(t / 'run')], capture_output=True, text=True)
        if r.returncode: found.append('second program' if 'differ:' in r.stdout else 'ERROR in test.py ' + r.stderr[-300:])
        return ('test', ' and '.join(found), '') if found else None
def main():
    global store
    only = sys.argv[2:]; kinds = sys.argv[1:2] or ['code', 'both', 'run']; bad = 0
    if kinds == ['said']:
        for name, r in ((n, said(c)) for n, c in SAID.items() if not only or n in only):
            good = r is not None and r[0] != 'ERROR'; bad += not good; print(f'said: {name}:', 'NOT FOUND' if r is None else f'{r[0]}, {r[1]}' + ('' if good else r[2][-900:]), flush=True)
        print('not found or in error:', bad); sys.exit(bad > 0)
    with tempfile.TemporaryDirectory(dir=out) as store, ThreadPoolExecutor(2) as pool:
        store = pathlib.Path(store); r = build([], True, None)
        if r: sys.exit(f'the unchanged files fail: {r}')
        for kind in kinds:
            table = {k: v for k, v in {'code': CODE, 'both': BOTH, 'run': RUN}[kind].items() if not only or k in only}; count = {}
            for name, r in zip(table, pool.map(lambda c: build(c, kind != 'code', store), table.values())):
                good = r is not None and 'ERROR' not in r[0] + r[1]; bad += not good; count[r and r[0]] = count.get(r and r[0], 0) + 1
                print(f'{kind}: {name}:', 'NOT FOUND' if r is None else f'{r[0]}, {r[1]}' + ('' if good else r[2][:600]), flush=True)
            print(f'{kind}: {len(table)} changes, found by', count)
    print('not found or in error:', bad); sys.exit(bad > 0)
if __name__ == '__main__': main()
