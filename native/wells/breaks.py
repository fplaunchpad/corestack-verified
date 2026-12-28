#!/usr/bin/env python3
"""Deliberate mistakes, each of which Vox has to reject, run on the files that build.sh made.

BOTH are mistakes in the definition and in the code that follows it, so that the code still meets its
definition: a law or an example has to reject them. CODE are mistakes in the code or in one of the two alone.
breaks.py [WORD] runs those with the word in their name."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent
built = here.parent/'build/wells'
ORDER = [l.split('/')[-1] for l in (here/'order.txt').read_text().split() if l.startswith('wells/')]

M = '-1_000_000_000_000'
BOTH = {
 'rain is not scaled to 24 hours': [('rain', 'Bigint.mul 24Z (total h c d n)', 'Bigint.mul 1Z (total h c d n)'), ('rain', 'divide (24 * s) x', 'divide s x')],
 'need hours are not enough for the rain of a day': [('rain', 'if number h c d n < h.need', 'if number h c d n <= h.need'), ('rain', 'if x < h.need', 'if x <= h.need')],
 'a day begins the other way from 00:00': [('rain', '24 * d + start <= hour && hour <= 24 * d + start + 23', '24 * d - start <= hour && hour <= 24 * d - start + 23'), ('rain', 'let a = hour - start in', 'let a = hour + start in')],
 'a missing rain is always 0': [('rule', f'if v = {M} && i.gaps = 1 then 0', f'if v = {M} then 0'), ('program', f'if v = {M} && i.gaps = 1 then 0', f'if v = {M} then 0')],
 'gaps the other way round': [('rule', '&& i.gaps = 1 then 0', '&& i.gaps = 0 then 0'), ('program', '&& i.gaps = 1 then 0', '&& i.gaps = 0 then 0')],
 'a missing runoff counts as 0': [('rule', f'if item row x = -2_147_483_648 then {M}', 'if item row x = -2_147_483_648 then 0'), ('program', f'if v = -2_147_483_648 then {M}', 'if v = -2_147_483_648 then 0')],
 'watersheds one off': [('rule', '((pixel_rain i) d) (w + 1) (pixels i)', '((pixel_rain i) d) w (pixels i)'), ('rule', '(pixel_runoff row) (w + 1) (pixels i)', '(pixel_runoff row) w (pixels i)'),
   ('program', '(item i.id) value (w + 1) (pixels i)', '(item i.id) value w (pixels i)'), ('program', 'let k = w + 1 in', 'let k = w in')],
 'a half goes down': [('exact', '(of_int 2 * a + b) / (of_int 2 * b)', '(of_int 2 * a + b - 1Z) / (of_int 2 * b)')],
 'a daily value of 0 is missing': [('rule', f'in if v < 0 then {M} else v\nlet[@def] monthly_w', f'in if v <= 0 then {M} else v\nlet[@def] monthly_w'), ('evaporation', f'in if v < 0 then {M} else v)', f'in if v <= 0 then {M} else v)')],
 'low the other way round': [('rule', 'if i.low = 1 then 0', 'if i.low = 0 then 0'), ('evaporation', 'if i.low = 1 then 0', 'if i.low = 0 then 0')],
 'gap the other way round': [('rule', '(gap = 1 && found', '(gap = 0 && found'), ('evaporation', '(gap = 1 && not t.all)', '(gap = 0 && not t.all)')],
 'each the other way round': [('rule', 'if i.each = 1 then', 'if i.each = 0 then'), ('evaporation', 'if i.each = 1 then', 'if i.each = 0 then')],
 'weight the other way round': [('rule', 'by_share = (i.weight = 1)', 'by_share = (i.weight = 0)'), ('evaporation', 'by_share = (i.weight = 1)', 'by_share = (i.weight = 0)')],
 'centres count by their share': [('zone_mean', 'if not centre && z.by_share', 'if z.by_share')],
 'touched cells come first': [('zone_mean', 'if some value z.centre (Iarray.length z.centre) then mean_of z true value z.centre up down\n  else if some value z.touched (Iarray.length z.touched) then mean_of z false value z.touched up down',
    'if some value z.touched (Iarray.length z.touched) then mean_of z false value z.touched up down\n  else if some value z.centre (Iarray.length z.centre) then mean_of z true value z.centre up down'),
   ('zone_mean', '''let c = sums z true values z.centre in
  if c.any then whole (R.r (Bigint.mul up c.s) (Bigint.mul down c.w))
  else begin
    let t = sums z false values z.touched in''', '''let c = sums z false values z.touched in
  if c.any then whole (R.r (Bigint.mul up c.s) (Bigint.mul down c.w))
  else begin
    let t = sums z true values z.centre in''')],
 'the last day of a daily period does not count': [('rule', 'if s.use && s.from <= d && d < s.until then 1', 'if s.use && s.from <= d && d < s.until - 1 then 1'), ('evaporation', 'if s.use && s.from <= d && d < s.until then 1', 'if s.use && s.from <= d && d < s.until - 1 then 1')],
 'monthly days count also when they have a daily grid': [('rule', 'if in_month i m (n - 1) && not (daily_day i s (n - 1)) then 1', 'if in_month i m (n - 1) then 1'), ('evaporation', 'n - 1 < b && not (is_daily i t s (n - 1)) then', 'n - 1 < b then')],
 'a month without a grid is left out': [('rule', f'if lacks i s m then {M}\n  else parts', 'parts'), ('evaporation', f'if o.none then {M}\n  else begin', 'begin')],
 'a missing part is left out': [('rule', f'if (a && x = {M}) || (b && y = {M}) then {M} else (if a then x else 0) + (if b then y else 0)', f'(if a && x <> {M} then x else 0) + (if b && y <> {M} then y else 0)')],
 'a second is a minute': [('rule', 'sums 86_400Z 1_000_000_000Z', 'sums 1_440Z 1_000_000_000Z'), ('evaporation', 'sums 86_400Z 1_000_000_000Z', 'sums 1_440Z 1_000_000_000Z'), ('evaporation', 'values 86_400Z 1_000_000_000Z', 'values 1_440Z 1_000_000_000Z')],
 'runoff is added': [('rule', 'else p - q - e', 'else p + q - e')],
 'a year without ET has a change': [('rule', f'|| e = {M} then {M} else p - q - e', f'then {M} else if e = {M} then p - q else p - q - e')],
 'ET of a year without its first day': [('rule', 'et i (Calendar.year_start i.year y) (Calendar', 'et i (Calendar.year_start i.year y + 1) (Calendar'),
   ('program', 'let window = { Evaporation.from; until } in\n  let e', 'let window = { Evaporation.from = from + 1; until } in\n  let e')],
 'the limit itself is too much': [('rule', '100_000_000 < v', '100_000_000 <= v')],
 'no limit for P and Q': [('rule', '100_000_000 < v', '1_000_000_000_000 < v')],
 'known has to be above part': [('rule', '|| k < i.part', '|| k <= i.part')],
 'a well depth in mm': [('rule', '(Bigint.mul 1_000_000_000Z (Bigint.of_int change)) (Bigint.of_int y) in', '(Bigint.mul 1_000_000Z (Bigint.of_int change)) (Bigint.of_int y) in')],
 'a depth below -10 km is a figure': [('rule', 'if Bigint.( < ) v (-10_000_000_000Z) || Bigint.( < ) 10_000_000_000Z v', 'if Bigint.( < ) 10_000_000_000Z v')],
 'a depth of 10 km is none': [('rule', 'Bigint.( < ) 10_000_000_000Z v then', 'Bigint.( <= ) 10_000_000_000Z v then')],
 'one net change too few': [('rule', 'else years i - i.n + 1', 'else years i - i.n')],
 'net change of one year too many': [('rule', 'y (y + i.n)', 'y (y + i.n + 1)'), ('program', '-1_000_000_000_000) y (y + i.n) in', '-1_000_000_000_000) y (y + i.n + 1) in')],
 '1900 is a leap year': [('calendar', '(Int.Refined.rem y 100 <> 0 || Int.Refined.rem y 400 = 0)', '(Int.Refined.rem y 100 <> 0 || Int.Refined.rem y 100 = 0)')],
 'a hydrological year has the February of its first year': [('calendar', 'if leap (y + i) then 366', 'if leap (y + i - 1) then 366')],
 'need may be 25': [('accept', 'i.need <= 24', 'i.need <= 25')],
 'part may be 0 only from 1 on': [('accept', '0 <= i.part', '1 <= i.part')],
 'an hour may come twice': [('accept', 'let[@def] hours_ok (i : input) = Once.once i.hours (Iarray.length i.hours)', 'let[@def] hours_ok (i : input) = Once.once i.hours (Iarray.length i.hours) || 0 <= i.need'), ('accept', '&& Once.is_once i.hours', '&& (Once.is_once i.hours || 0 <= i.need)')],
 'a centre need not be touched': [('accept', ' && Once.within centre touched (Iarray.length centre)', ''), ('accept', ' && Once.is_within centre touched', '')],
 'shares may add up to more than 1': [('accept', '(shares share (Iarray.length share)) 1_000_000Z', '(shares share (Iarray.length share)) 2_000_000Z', 'everywhere')],
 'every input is refused': [('accept', 'let[@def] accepted (i : input) =\n  date_ok i', 'let[@def] accepted (i : input) =\n  false && date_ok i'), ('accept', 'hours_ok_def i);\n  date_ok i', 'hours_ok_def i);\n  false && date_ok i')],
 'every runoff is refused': [('accept', 'Iarray.length row = pixels i && Fill', 'false && Iarray.length row = pixels i && Fill')],
 'runoff may be a little negative': [('accept', '|| (0 <= v && v <= 10_000_000)', '|| (-1 <= v && v <= 10_000_000)')],
 'an archive: gap before dry': [('archive', '''  else if a.marked = 0 && not (Fill.every is_wet a.rain 0 (Iarray.length a.rain)) then Dry
  else if a.strict = 1 && not (Fill.every is_full a.rain 0 (Iarray.length a.rain)) then Gap''', '''  else if a.strict = 1 && not (Fill.every is_full a.rain 0 (Iarray.length a.rain)) then Gap
  else if a.marked = 0 && not (Fill.every is_wet a.rain 0 (Iarray.length a.rain)) then Dry''')],
 'an archive: no wanted day is enough': [('archive', 'same_days (a : archive) = 0 < Iarray.length a.want && ', 'same_days (a : archive) = ')],
 'an archive: the south edge is not looked at': [('archive', ' && of_int a.north - of_int a.ny * of_int a.dy <= of_int a.area_south\n', '\n')],
 'an archive: a missing value counts as rain': [('archive', 'is_no_rain : int -> int -> bool = fun _ v -> v <= 0', 'is_no_rain : int -> int -> bool = fun _ v -> v = 0')],
 'rain and runoff of a year under the wrong names': [('output', '{ name = "year_rain"; number; values = r.p } :: { name = "year_runoff"; number; values = r.q }', '{ name = "year_rain"; number; values = r.q } :: { name = "year_runoff"; number; values = r.p }')],
 'no line for the net change': [('output', '(row_lines "net_change" i.year f.net (Iarray.length f.net) (row_lines "period_et" 1 f.periods (Iarray.length f.periods) []))', '(row_lines "period_et" 1 f.periods (Iarray.length f.periods) [])')],
 'the wrong word for a refusal': [('output', 'Archive.Dry -> "archive_dry"', 'Archive.Dry -> "archive_days"')],
 'gaps and low exchanged in the file': [('format', 'One i.gaps :: One i.low ::', 'One i.low :: One i.gaps ::'), ('format', 'let gaps = number strict.after in', 'let low = number strict.after in'), ('format', 'let low = number gaps.after in', 'let gaps = number low.after in'), ('format', 'let gap = number low.after in', 'let gap = number gaps.after in')],
 'yield and known exchanged in the file': [('format', 'Row i.yield; Row i.known; ', 'Row i.known; Row i.yield; ', 'everywhere'), ('format', 'Row j.yield; Row j.known; ', 'Row j.known; Row j.yield; '), ('format', 'let yield = list covered.after_row in let known = list yield.after_row in let first = list known.after_row in', 'let known = list covered.after_row in let yield = list known.after_row in let first = list yield.after_row in')],
}
CODE = {
 'adds 1 for a missing value': [('lines', 'then x else x + 1 in', 'then x + 1 else x + 1 in')],
 'stops one pixel early': [('lines', '(Iarray.length keys) (fun i -> get keys i)', '(Iarray.length keys - 1) (fun i -> get keys i)')],
 'takes the rain of the cell before': [('program', 'get of_cells (c - 1) in', 'get of_cells (if c = 1 then 0 else c - 2) in')],
 'gives rain as runoff': [('program', 'let v = { row = ghost_ row;\n    rain = means i z rain ((', 'let v = { row = ghost_ row;\n    rain = means i z runoff ((')],
 'reads the same day twice': [('program', 'read_days gives i z r next (d + 1)', 'read_days gives i z r next d')],
 'starts to read with day 1': [('program', 'read_days gives i z rain next 0', 'read_days gives i z rain next 1')],
 'accepts a row that is too short': [('program', 'if Iarray.length row <> pixels i then', 'if Iarray.length row > pixels i then')],
 'does not look for too much': [('program', 'if Fill.every (year_allowed i) all 0 (years i) then', 'if 0 <= i.year then')],
 'sums ET without the slow way': [('evaporation', '&& s <= 1_000_000_000_000_000_000 && (x = 1', '&& (x = 1')],
 'uses the daily grids for all': [('evaporation', 'let v = if use then et_of i with_daily a w else et_of i without b w in', 'let v = et_of i with_daily a w in')],
 'one month too few': [('evaporation', 'if 0 <= m && m < t.count then', 'if 0 <= m && m < t.count - 1 then')],
 'takes no notice of what follows the last list': [('format', 'if e = Iarray.length w then begin let i = run_of', 'if e <= Iarray.length w then begin let i = run_of')],
 'puts first where last is': [('format', 'first = first.row; last = last.row', 'first = last.row; last = first.row')],
 'says nothing of a longer runoff file': [('output', '| Some row -> let x = { of_input = i; row = ghost_ row } in ghost_ (is_outcome_def gives w (Too_long x)); Too_long x)', '| Some _ -> ghost_ (is_outcome_def gives w (For_run (i, a))); For_run (i, a))')],
 'definition: a pixel without a cell has rain 0': [('rule', f'if item i.cell x = 0 then {M}', 'if item i.cell x = 0 then 0')],
 'definition: hours of two days': [('rain', 'hour <= 24 * d + start + 23', 'hour <= 24 * d + start + 24')],
}

# A change is the file, the text and what takes its place, once or everywhere.
def one(item):
    name, change = item
    changed = {c[0] for c in change}
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        first = min([ORDER.index(p) for p in changed], default=0)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in ORDER[first:]: shutil.copy(f, t)
        for f in ORDER[first:]: shutil.copy(here/f'{f}.ml', t)
        for part, a, b, *everywhere in change:
            p = t/f'{part}.ml'; s = p.read_text()
            if a not in s: return name, 0, '', 'the text to change is not there: ' + a
            p.write_text(s.replace(a, b, -1 if everywhere else 1))
        for f in ORDER[first:]:
            r = subprocess.run([str(here.parent/'areas/voxc'), '-c', f + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, f, r.stdout + r.stderr
    return name, 0, '', ''

want = sys.argv[1] if len(sys.argv) > 1 else ''
name, code, where, out = one(('nothing changed', []))
if code: sys.exit(f'the unchanged files do not compile: {where}\n{out[:600]}')
print('accepted    nothing changed')
bad = 0
for kind, changes in ('definition and code', BOTH), ('one of the two', CODE):
    changes = {k: v for k, v in changes.items() if want in k}
    print(f'-- {kind}: {len(changes)}')
    with ThreadPoolExecutor(3) as pool:
        for name, code, where, out in pool.map(one, changes.items()):
            lines = [l for l in out.splitlines() if l.startswith('File "') and where in l]
            ok = code != 0 and 'could not be proved' in out; bad += not ok
            place = lines[0].split(', char')[0].replace('File ', '') if lines else ''
            print('rejected   ' if ok else 'ACCEPTED   ' if not code else 'OTHER ERROR', name, '| ' + place if ok else '\n' + out[:700], flush=True)
print('all rejected' if not bad else f'{bad} not rejected'); sys.exit(bad > 0)
