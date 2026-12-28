"""Plants one mistake at a time. Vox, or Lean for the names that begin with `lean`, has to reject each. usage: breaks.py [WORD IN THE NAME]
CODE has mistakes in the code alone. BOTH has mistakes in the definition and in the code together: there the contract
agrees, and only a law in plain.ml, plain_years.ml, plain_input.ml, told.ml or edges.ml can find them. LEAN has mistakes in the
definitions of air.ml, where Lean has to find them; it needs Mathlib from `lean/check.py keep`. Needs build.sh first."""
import pathlib, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; out = here.parent / 'build/water_use'; ORDER = (here / 'order.txt').read_text().split()
LAWS = {'plain', 'plain_years', 'plain_input', 'told', 'edges'}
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
LEAN = {
 'lean: 611.2 is 612.1': [('air.ml', '6112Z', '6121Z')], 'lean: 243.5 is 234.5': [('air.ml', '29_650Z', '38_650Z')], 'lean: four squares': [('air.ml', 'squared (squared (squared (squared (squared (series (273_150Z <= warm) (part warm))))))', 'squared (squared (squared (squared (series (273_150Z <= warm) (part warm)))))')],
 'lean: the series ends at 9': [('air.ml', '(step up y 10Z (step up y 11Z (step up y 12Z\n      (step up y 13Z 10_000_000_000_000_000Z))))))))))))', '10_000_000_000_000_000Z))))))))')],
 'lean: warm as cold': [('air.ml', '(series (273_150Z <= warm)', '(series (warm <= 273_150Z)')], 'lean: 0.622 is 0.662': [('air.ml', '62_200_000_000Z', '66_200_000_000Z')], 'lean: 0.0864 is 0.0846': [('air.ml', '3888Z', '3807Z')],
 'lean: 1.24 is 1.42': [('air.ml', '31Z * ndvi', '35Z * ndvi')], 'lean: a limit in tenths': [('air.ml', '10Z * tlow)', '100Z * tlow)')], 'lean: vapour below 0': [('air.ml', '(if lack < 0Z then 0Z else (lack))', '(lack)')],
 'lean: 2 and 2 exchanged': [('air.ml', 'saturation warm - 2Z', 'saturation warm + 3Z')], 'lean: within 2': [('air.ml', '(g + 1Z)', '(g + 2Z)')], 'lean: 0 is not asked for': [('air.ml', '|| g = 0Z)', '|| 0Z <= g)')],
 'lean: exp of twice': [('Results.lean', 'Real.exp (17.67', 'Real.exp (2 * 17.67', 0)],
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
            r = subprocess.run([t / 'voxc', '-O3', '-c', m + '.ml'], cwd=t, capture_output=True, text=True, env={'VOX': str(here.parents[1] / '.tools/vox/_install/bin/ocamlopt'), 'PATH': '/opt/homebrew/bin:/usr/bin:/bin'})
            if r.returncode:
                text = r.stdout + r.stderr; proof = 'could not be proved' in text or 'timed out' in text or 'resource limit' in text.lower()
                line = re.findall(r'File "(\S+)", line (\d+)', text.split('Error')[0])[-1]
                right = proof and (not laws or m in LAWS); return right, f'{"rejected" if right else "OTHER"} in {line[0]}:{line[1]}' + ('' if right else ' ' + text[text.index('Error'):][:300])
    return False, 'ACCEPTED'
def lean(name, files, _):
    where = {'air.ml': here}; f = files[0][0]; text = change((where.get(f, here / 'lean') / f).read_text(), *files[0][1:])
    with tempfile.TemporaryDirectory(dir=out) as t:
        p = pathlib.Path(t) / f; p.write_text(text)
        r = subprocess.run([sys.executable, here / 'lean/check.py', 'keep', f'{f}={p}'], capture_output=True, text=True)
    return 'error' in r.stdout and r.stdout.rstrip().endswith('FAILED'), ('rejected' if 'error' in r.stdout else 'NOT rejected ' + r.stdout[-200:])
word = sys.argv[1] if len(sys.argv) > 1 else ''; bad = 0; jobs = []
with ThreadPoolExecutor(3) as pool:
    for kind, l, f in (('code', CODE, vox), ('both', BOTH, vox)):
        jobs += [(kind, n, pool.submit(f, n, c, kind == 'both')) for n, c in l.items() if word in n]
    for kind, n, j in jobs: ok, said = j.result(); bad += not ok; print(f'{kind}: {n}: {said}', flush=True)
if (out / 'mathlib/done').exists():
    for n, c in LEAN.items():
        if word in n: ok, said = lean(n, c, None); bad += not ok; print(f'{n}: {said}', flush=True)
else: print('no Mathlib: the mistakes for Lean are left out')
print(f'{bad} not rejected as they should be'); sys.exit(bool(bad))
