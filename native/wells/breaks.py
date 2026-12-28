#!/usr/bin/env python3
"""Deliberate mistakes, each of which Vox has to reject, run on the files that build.sh made.

BOTH are mistakes in the definition and in the code that follows it, so that the code still meets its
definition: a law or an example has to reject them. CODE are mistakes in the code or in one of the two alone.
RUNNER are mistakes in run.ml, which is not proved: runner_test.py has to find them.
breaks.py [WORD] runs those with the word in their name."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent
built = here.parent/'build/wells'
ORDER = [l.split('/')[-1] for l in (here/'order.txt').read_text().split() if l.startswith('wells/')]

M = '-1_000_000_000_000'
GONE = '''let[@def] is_gone : int -> int -> bool = fun _ v -> v = -1_000_000_000_000
let[@def] gone (g : grids) (k : int) = match Vox_iarray.at g.values k with Some r -> Fill.every is_gone r 0 (Iarray.length r) | None -> true
let (gone_says @ total) (g : grids) (k : int) (c : int) : {u : unit | not (gone g k) || grid_value g k c = -1_000_000_000_000 || grid_value g k c = 0} =
  gone_def g k; grid_value_def g k c;
  match Vox_iarray.at g.values k with
  | Some r -> item_def r c; if gone g k && 0 <= c && c < Iarray.length r then begin Fill.every_at is_gone r c 0 (Iarray.length r); is_gone_def c (Iarray.Refined.get r c) end else ()
  | None -> ()

(* The weight of grid [k], and its value in the cell [c]. *)'''
GRIDS = ('et_laws', '{u : unit | weight k = Spread.count hit from k n}) @ total) : {u : unit | amount weight value g', '{u : unit | weight k = Spread.count hit from k n || (weight k = 0 && (value k = -1_000_000_000_000 || value k = 0))}) @ total) : {u : unit | amount weight value g')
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
 # The page, the end of the runoff, the weight of a grid, and the mean of a zone with other factors.
 'the page leaves out the net changes': [('output', 'let[@def] page (o : outcome)', """let no_rows : rows = [: :]
let[@def] run_page (i : input) (a : answer) : line list = match a with
  | Figures f -> lines i (Figures { rain = f.rain; days = f.days; years = f.years; net = no_rows; periods = f.periods })
  | a -> lines i a

let[@def] page (o : outcome)"""), ('output', '| For_run (i, a) -> lines i a\n', '| For_run (i, a) -> run_page i a\n'),
   ('whole', '  nothing_says (); page_def (For_run (i, Refused));', '  nothing_says (); run_page_def i Refused; run_page_def i (Bad_row b); run_page_def i (Too_much t); run_page_def i (Other_pixels x); run_page_def i (Cut_off c); run_page_def i (Goes_on g); page_def (For_run (i, Refused));')],
 'a longer runoff file is not noticed': [('answer', 'Iarray.length file = Stream.day_start n i.days', 'Stream.day_start n i.days <= Iarray.length file', 'everywhere'), ('program', 'Iarray.length file = Stream.day_start (pixels i) i.days', 'Stream.day_start (pixels i) i.days <= Iarray.length file', 'everywhere'),
   ('program', 'if Iarray.length row = 0 then finish file i z rain days', 'if 0 <= Iarray.length row then finish file i z rain days')],
 'every accepted file goes on': [('answer', ' && Stream.day_start n i.days < Iarray.length file', ''), ('program', 'if Iarray.length row = 0 then finish', 'if Iarray.length row < 0 then finish')],
 'with gap a day whose grid is all missing does not count': [('rule', '(* The weight of grid [k], and its value in the cell [c]. *)', GONE), GRIDS,
   ('rule', 'if s.use && s.from <= d && d < s.until then 1 else 0', 'if s.use && s.from <= d && d < s.until && not (gone i.daily k) then 1 else 0'),
   ('evaporation', 'let v = if s.use && s.from <= d && d < s.until then 1 else 0 in', 'let v = if s.use && s.from <= d && d < s.until && not (gone i.daily k) then 1 else 0 in'),
   ('et_laws', '(fun k -> daily_weight_def i s k; daily_count i s k s.until)', '(fun k -> daily_weight_def i s k; daily_count i s k s.until; gone_says i.daily k c; daily_value_def i c k)')],
 'with gap a month whose grid is all missing does not count': [('rule', '(* The weight of grid [k], and its value in the cell [c]. *)', GONE), GRIDS,
   ('rule', '  monthly_days i s (item i.monthly.at k) s.until\n', '  if gone i.monthly k then 0 else monthly_days i s (item i.monthly.at k) s.until\n'),
   ('evaporation', 'let v = days_of_month i t s (get i.monthly.at k) in', 'let v = if gone i.monthly k then 0 else days_of_month i t s (get i.monthly.at k) in'),
   ('et_laws', '(fun k -> monthly_weight_def i s k; monthly_count i s k s.until)', '(fun k -> monthly_weight_def i s k; monthly_count i s k s.until; gone_says i.monthly k c; monthly_value_def i c k)')],
 'a mean over a zone is rounded down when it is taken once': [('zone_mean', """  let n = Iarray.length cells in
  whole (R.r (Bigint.mul up (amount z centre value cells n)) (Bigint.mul down (weight z centre value cells n)))""", """  let n = Iarray.length cells in
  let a = Bigint.mul up (amount z centre value cells n) in let b = Bigint.mul down (weight z centre value cells n) in
  if up = 1Z then whole (Bigint.div a b) else whole (R.r a b)"""),
   ('zone_mean', 'if c.any then whole (R.r (Bigint.mul up c.s) (Bigint.mul down c.w))', 'if c.any then (if up = 1Z then whole (Bigint.div (Bigint.mul up c.s) (Bigint.mul down c.w)) else whole (R.r (Bigint.mul up c.s) (Bigint.mul down c.w)))'),
   ('zone_mean', 'if t.any then whole (R.r (Bigint.mul up t.s) (Bigint.mul down t.w)) else', 'if t.any then (if up = 1Z then whole (Bigint.div (Bigint.mul up t.s) (Bigint.mul down t.w)) else whole (R.r (Bigint.mul up t.s) (Bigint.mul down t.w))) else')],
 # An argument or list that is not used, or in another place.
 'begin is taken as 0': [('rule', 'need = i.need; start = i.start }', 'need = i.need; start = 0 }')],
 'need is taken as 24': [('rule', 'need = i.need; start', 'need = 24; start')],
 'gap is taken as 0': [('rule', '  cell_sum i.gap ', '  cell_sum 0 ', 'everywhere'), ('evaporation', 'i.gap', '0', 'everywhere')],
 'weight is not used': [('rule', 'by_share = (i.weight = 1)', 'by_share = false'), ('evaporation', 'by_share = (i.weight = 1)', 'by_share = false')],
 'part is taken as 0': [('rule', '|| k < i.part', '|| k < 0')],
 'yield is that of the first watershed': [('rule', 'let y = item i.yield w in', 'let y = item i.yield 0 in')],
 'known is that of the first watershed': [('rule', 'let k = item i.known w in', 'let k = item i.known 0 in')],
 'covered is that of the first watershed': [('rule', 'item i.covered w = 1 else', 'item i.covered 0 = 1 else'), ('evaporation', 'get i.covered w = 1 else', 'get i.covered 0 = 1 else')],
 'the shares are those of the first watershed': [('rule', 'Vox_iarray.at g.share w with\n  | Some centre', 'Vox_iarray.at g.share 0 with\n  | Some centre'), ('evaporation', 'Vox_iarray.at_get g.share w);\n  let centre', 'Vox_iarray.at_get g.share 0; Vox_iarray.at_get g.share w);\n  let centre'), ('evaporation', 'let share = Iarray.Refined.get g.share w in', 'let share = Iarray.Refined.get g.share 0 in'), ('evaporation', 'lists_ok_def g.size centre touched share;', 'lists_ok_def g.size centre touched (Iarray.Refined.get g.share w);')],
 'id and cell exchanged in the file': [('format', 'Row i.id :: Row i.cell ::', 'Row i.cell :: Row i.id ::', 'everywhere'), ('format', 'let id = list rates.after_rows in let cell = list id.after_row in', 'let cell = list rates.after_rows in let id = list cell.after_row in'), ('format', '(ghost_ (grid_shapes five)) cell.after_row', '(ghost_ (grid_shapes five)) id.after_row')],
 'first and last exchanged in the file': [('format', 'Row i.first; Row i.last', 'Row i.last; Row i.first', 'everywhere'), ('format', 'Row j.first; Row j.last', 'Row j.last; Row j.first'), ('format', 'let first = list known.after_row in let last = list first.after_row in', 'let last = list known.after_row in let first = list last.after_row in'), ('format', 'shapes_def last.after_row', 'shapes_def first.after_row'), ('format', 'shapes_def [Row i.last]', 'shapes_def [Row i.first]')],
 # A word that a figure and its law share.
 'rain of a year is its runoff': [('rule', 'Some v -> item v.rain w', 'Some v -> item v.runoff w'), ('program', '(Iarray.Refined.get days d).rain w', '(Iarray.Refined.get days d).runoff w')],
 'net change adds the change of storage': [('rule', 'Some v -> item v.depth w', 'Some v -> item v.change w'), ('program', '(Iarray.Refined.get all k).depth w', '(Iarray.Refined.get all k).change w')],
 'an image has the rate of the cell before': [('rain', 'Some r -> item r c | None', 'Some r -> item r (if c = 0 then 0 else c - 1) | None'), ('rain', 'get (Iarray.Refined.get h.rates i) c end', 'get (Iarray.Refined.get h.rates i) (if c = 0 then 0 else c - 1) end'),
   ('program', 'i.rates k c; Vox_iarray.at_get i.rates k; item_def (Iarray.Refined.get i.rates k) c end', 'i.rates k (if c = 0 then 0 else c - 1); Vox_iarray.at_get i.rates k; item_def (Iarray.Refined.get i.rates k) (if c = 0 then 0 else c - 1) end')],
 'a sum of more than 300 values leaves out the first': [('exact', 'if i < n then Bigint.add (sum f i (n - 1)) (Bigint.of_int (f (n - 1))) else 0Z', 'if i < n then Bigint.add (sum f i (n - 1)) (if n = i + 301 then 0Z else Bigint.of_int (f (n - 1))) else 0Z')],
 'a grid has the value of the cell before': [('rule', 'match Vox_iarray.at g.values k with Some r -> item r c', 'match Vox_iarray.at g.values k with Some r -> item r (if c = 0 then 0 else c - 1)'),
   ('evaporation', 'get (Iarray.Refined.get g.values k) c end', 'get (Iarray.Refined.get g.values k) (if c = 0 then 0 else c - 1) end'), ('et_laws', 'g.values k c; Vox_iarray.at_get g.values k; item_def (Iarray.Refined.get g.values k) c end', 'g.values k (if c = 0 then 0 else c - 1); Vox_iarray.at_get g.values k; item_def (Iarray.Refined.get g.values k) (if c = 0 then 0 else c - 1) end')],
 # What is read, and what is printed.
 'the ids of the runoff file are only counted': [('answer', 'Fill.every (Stream.is_id file) i.id 0 n', 'n <= Iarray.length file && n <= Iarray.length i.id'),
   ('program', 'if Fill.every (Stream.is_id row) i.id 0 n then begin\n      ghost_ (ids_same file n row i.id n 0; same_ids_def file i n;', 'if Iarray.length row = n then begin\n      ghost_ (same_ids_def file i n;'),
   ('program', 'if 0 < n then begin Fill.every_at (Stream.is_id row) i.id (n - 1) 0 n; Stream.is_id_def row (n - 1) (Iarray.Refined.get i.id (n - 1)) end else ()', '()'),
   ('program', 'let x = Fill.place (Stream.is_id row) i.id 0 in', 'let x = Iarray.length row in'),
   ('program', 'let v = Iarray.Refined.get i.id x in item_def i.id x; one_id file n row x v; ids_same file n row i.id x 0;', 'Stream.is_id_def file x (item i.id x);')],
 'an id is there when it is smaller': [('stream', 'k < Iarray.length file && item file k = v', 'k < Iarray.length file && item file k <= v')],
 'the first day begins with the ids': [('stream', 'if d < 0 then 0 else day_start n (d - 1) + n', 'if d <= 0 then 0 else day_start n (d - 1) + n')],
 'every input is unread': [('format', '| Unread -> not (item', '| Unread -> true || not (item'), ('format', '  if kind = 1 then', '  if kind = 1 && false then')],
 'a number below 0 is printed as M': [('text', '= if v = -1_000_000_000_000 then 77 :: rest', '= if v < 0 then 77 :: rest'), ('text', '(if v = -1_000_000_000_000 then 77 :: rest', '(if v < 0 then 77 :: rest')],
 'a missing value is printed as 0': [('text', 'then 77 :: rest', 'then 48 :: rest', 'everywhere')],
 'no blank between two values': [('text', 'values_text a (n - 1) (32 :: value_text', 'values_text a (n - 1) (value_text'), ('text', 'write_values a (n - 1) (32 :: (if', 'write_values a (n - 1) ((if')],
 'the values of a line are turned round': [('text', '(32 :: value_text (item a (n - 1)) rest)', '(32 :: value_text (item a (Iarray.length a - n)) rest)'), ('text', 'let v = get a (n - 1) in', 'let v = get a (Iarray.length a - n) in')],
 'the pixel is counted from 0 in its refusal': [('output', 'number = x + 1; values', 'number = x; values')],
 # One spelling of a number, the leap years, and which of rain and runoff is named.
 'a 0 stands before every number': [('text', 'if v = -1_000_000_000_000 then 77 :: rest else written (Bigint.of_int v) rest', 'if v = -1_000_000_000_000 then 77 :: rest else if v < 0 then written (Bigint.of_int v) rest else 48 :: written (Bigint.of_int v) rest'),
   ('text', '32 :: (if v = -1_000_000_000_000 then 77 :: rest else write v rest)', '32 :: (if v = -1_000_000_000_000 then 77 :: rest else if v < 0 then write v rest else 48 :: write v rest)'),
   ('text', '(if v = -1_000_000_000_000 then seen_def Begins l else written_seen v rest)', '(if v = -1_000_000_000_000 then seen_def Begins l else if v < 0 then written_seen v rest else begin let b = Bigint.of_int v in digits_seen false b rest; written_def b rest; Size.longer_def 0Z 48; is_digit_def 48; seen_def Begins l; seen_def (Digits (false, b)) rest; ends_def rest; Size.signed_def false b; seen_def Between rest; is_digit_def 32; is_digit_def 10 end)')],
 '0 is printed as -0': [('text', 'if v = -1_000_000_000_000 then 77 :: rest else written (Bigint.of_int v) rest', 'if v = -1_000_000_000_000 then 77 :: rest else if v = 0 then 45 :: 48 :: rest else written (Bigint.of_int v) rest'),
   ('text', '32 :: (if v = -1_000_000_000_000 then 77 :: rest else write v rest)', '32 :: (if v = -1_000_000_000_000 then 77 :: rest else if v = 0 then 45 :: 48 :: rest else write v rest)'),
   ('text', '(if v = -1_000_000_000_000 then seen_def Begins l else written_seen v rest)', '(if v = -1_000_000_000_000 then seen_def Begins l else if v = 0 then begin Size.longer_def 0Z 48; is_digit_def 48; is_digit_def 45; seen_def Begins l; seen_def Minus (48 :: rest); seen_def (Digits (true, 0Z)) rest; ends_def rest; Size.signed_def true 0Z; seen_def Between rest; is_digit_def 32; is_digit_def 10 end else written_seen v rest)')],
 '2100 is a leap year': [('calendar', 'Int.Refined.rem y 400 = 0)\n', 'Int.Refined.rem y 400 = 0 || y = 2100)\n'),
   ('calendar', '+ Int.Refined.div z 400\nlet', '+ Int.Refined.div z 400 + (if 2100 <= z then 1 else 0)\nlet')],
 'the runoff is named before the rain': [('answer', '(t.rain || not (above (p_of i t.of_days t.y t.w))) && ', ''), ('program', '    ghost_ (Fill.every_at is_allowed r.p w 0 i.sheds; Fill.every_at (((is_p i) days) y) r.p w 0 i.sheds; is_p_def i days y w (Iarray.Refined.get r.p w); is_allowed_def w (Iarray.Refined.get r.p w));\n', ''),
   ('program', '  if Fill.every is_allowed r.p 0 i.sheds then begin\n', '  if not (Fill.every is_allowed r.q 0 i.sheds) then begin\n')],
 # The tools.
 'the tool takes a share of 0, and says so': [('tools', 'Accept.all_within 1 4_611', 'Accept.all_within 0 4_611', 'everywhere')],
 'the tool takes fewer shares than cells': [('tools', 'Iarray.length z.share = Iarray.length z.touched && Accept', 'Iarray.length z.share <= Iarray.length z.touched && Accept', 'everywhere')],
 'the tool takes a cell beyond the grid': [('tools', 'Accept.all_within 0 (Iarray.length values - 1) z.touched', 'Accept.all_within 0 (Iarray.length values) z.touched', 'everywhere')],
 'the tool gives 0 for a mean beyond 63 bits': [('tools', 'Some v -> Mean v | None -> Beyond', 'Some v -> Mean v | None -> Mean 0')],
 'the tool takes an hour that comes twice': [('tools', ' && Once.once h.hours (Iarray.length h.hours)', ''), ('tools', ' && Once.is_once h.hours', '')],
}
CODE = {
 'adds 1 for a missing value': [('lines', 'then x else x + 1 in', 'then x + 1 else x + 1 in')],
 'stops one pixel early': [('lines', '(Iarray.length keys) (fun i -> get keys i)', '(Iarray.length keys - 1) (fun i -> get keys i)')],
 'takes the rain of the cell before': [('program', 'get of_cells (c - 1) in', 'get of_cells (if c = 1 then 0 else c - 2) in')],
 'gives rain as runoff': [('program', 'let v = { row = ghost_ row;\n    rain = means i z rain ((', 'let v = { row = ghost_ row;\n    rain = means i z runoff ((')],
 'reads the same day twice': [('program', 'read_days file i z r next (d + 1) after (Owned_array.set a d v)', 'read_days file i z r next d after (Owned_array.set a d v)')],
 'starts to read with day 1': [('program', 'read_days file i z rain next 0', 'read_days file i z rain next 1')],
 'accepts a row that is too short': [('program', 'if Iarray.length row <> n then', 'if Iarray.length row > n then')],
 'does not look for too much': [('program', 'if Fill.every (year_allowed i) all 0 (years i) then', 'if 0 <= i.year then')],
 'sums ET without the slow way': [('evaporation', '&& s <= 1_000_000_000_000_000_000 && (x = 1', '&& (x = 1')],
 'uses the daily grids for all': [('evaporation', 'let v = if use then et_of i with_daily a w else et_of i without b w in', 'let v = et_of i with_daily a w in')],
 'one month too few': [('evaporation', 'if 0 <= m && m < t.count then', 'if 0 <= m && m < t.count - 1 then')],
 'takes no notice of what follows the last list': [('format', 'if e = Iarray.length w then begin let i = run_of', 'if e <= Iarray.length w then begin let i = run_of')],
 'puts first where last is': [('format', 'first = first.row; last = last.row', 'first = last.row; last = first.row')],
'says nothing of a longer runoff file': [('program', 'if Iarray.length row = 0 then finish file i z rain days', 'if 0 <= Iarray.length row then finish file i z rain days')],
 'more than 8 years never end': [('program', '(* {1 The whole} *)', 'let rec wait () : unit = wait ()'), ('program', '      let z = space make i in\n', '      if 2_922 < i.days then wait () else ();\n      let z = space make i in\n')],
 'asks for one number too few of a day': [('program', 'match next n p with', 'match next (if n = 0 then 0 else n - 1) p with')],
 'asks for no number after the last day': [('program', 'match next 1 p with', 'match next 0 p with')],
 'turns each row of the runoff round': [('program', 'let v = day_of (ghost_ ((in_file file) i)) i z r d row in', 'let row = Fill.tabulate (fun _ _ -> true) n (fun k -> get row (n - 1 - k)) row in let v = day_of (ghost_ ((in_file file) i)) i z r d row in')],
 'reads each day twice from one place': [('program', '    match next n p with { Stream.row; after } ->', '    match next n p with { Stream.row = _; after = _ } -> match next n p with { Stream.row; after } ->')],
 'reads each day twice, one after the other': [('program', '    match next n p with { Stream.row; after } ->', '    match next n p with { Stream.row = _; after = p } -> match next n p with { Stream.row; after } ->')],
 'fills a row that is cut off with 0': [('program', 'if Iarray.length row <> n then begin let c', 'let row = if Iarray.length row <> n then i.id else row in if Iarray.length row <> n then begin let c')],
 'does not compare the ids': [('program', 'if Fill.every (Stream.is_id row) i.id 0 n then begin', 'if 0 <= n then begin')],
 'prints every number below 0 as M': [('text', '(if v = -1_000_000_000_000 then 77 :: rest', '(if v < 0 then 77 :: rest')],
 'a false promise': [('program', '(* {1 The whole} *)', 'external never : unit -> {u : unit | false} @@ total = "%identity"')],
 'names the runoff before the rain': [('program', '  if Fill.every is_allowed r.p 0 i.sheds then begin\n    let w = Fill.place is_allowed r.q 0 in', '  if not (Fill.every is_allowed r.q 0 i.sheds) then begin\n    let w = Fill.place is_allowed r.q 0 in')],
 'a false promise, and its warning turned off': [('text', 'let (line @ total)', 'external believe : text -> {t : text | false} @@ total = "%identity" [@@ocaml.warning "-228"]\nlet (line @ total)'),
   ('text', 'ghost_ (line_text_def number values); 32 :: write number (write_values values (Iarray.length values) [10])', 'believe (32 :: write number [10])')],
 'the tool takes a share of 0': [('tools', 'Accept.all_within 1 4_611_686_018_427_387_903 z.share)) then', 'Accept.all_within 0 4_611_686_018_427_387_903 z.share)) then')],
 'definition: a pixel without a cell has rain 0': [('rule', f'if item i.cell x = 0 then {M}', 'if item i.cell x = 0 then 0')],
 'definition: hours of two days': [('rain', 'hour <= 24 * d + start + 23', 'hour <= 24 * d + start + 24')],
}
RUNNER = {
 'reads INPUT with bytes left over': [('if String.length s mod 8 <> 0 then', 'if false then')],
 'reads RUNOFF with bytes left over': [('if got mod 4 <> 0 then', 'if false then')],
 'drops the highest bit of a number': [('Int64.to_int (Int64.max (Int64.of_int min_int) (Int64.min (Int64.of_int max_int) (String.get_int64_le s (8 * k))))', 'Int64.to_int (String.get_int64_le s (8 * k))')],
 'takes what one read gives for a row': [('let got = fill 0 in', 'let got = In_channel.input channel b 0 (4 * n) in let _ = fill in')],
 'ends with status 0 after an error': [('exit 2', 'exit 0')],
 'a row that is cut off is filled with 0': [('with 0 -> at | k', "with 0 -> if at = 0 then 0 else (Bytes.fill b at (4 * n - at) '\\000'; 4 * n) | k")],
 'reads the first 64 MiB of INPUT': [('In_channel.with_open_bin name In_channel.input_all in', 'In_channel.with_open_bin name In_channel.input_all in let s = String.sub s 0 (min (String.length s) 67_108_864) in')],
 'says nothing of a missing file': [('exception Sys_error message -> stop message', 'exception Sys_error _ -> ()')],
 'says nothing of a full disk': [('Out_channel.close stdout', 'Out_channel.close_noerr stdout')],
}

# Not proved, a call that may never return, a place of the file that is used twice, a promise, or what trusted.py finds.
REASONS = 'could not be proved', 'expected to be total', 'used as unique', 'trusted-external', ' not allowed'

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
            r = subprocess.run([str(here.parent/'areas/voxc'), '-w', '@228', '-c', f + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, f, r.stdout + r.stderr
        (t/'native/wells').mkdir(parents=True); shutil.copy(here.parent/'trusted.py', t/'native')
        for f in changed: shutil.copy(t/f'{f}.ml', t/'native/wells')
        r = subprocess.run([sys.executable, str(t/'native/trusted.py')], capture_output=True, text=True)
        if r.returncode: return name, r.returncode, 'trusted.py', r.stdout + r.stderr
    return name, 0, '', ''

# The same for run.ml: it has to compile, and runner_test.py has to name what is wrong.
def runner(item):
    name, change = item
    objects = [l.split('/')[-1] + '.cmx' for l in (here/'order.txt').read_text().split()]
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); s = (here/'run.ml').read_text()
        for a, b in change:
            if a not in s: return name, 0, '', 'the text to change is not there: ' + a
            s = s.replace(a, b)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o'): shutil.copy(f, t)
        (t/'run.ml').write_text(s)
        r = subprocess.run([str(here.parent/'areas/voxc'), *objects, 'run.ml', '-o', 'run'], cwd=t, capture_output=True, text=True)
        if not r.returncode: r = subprocess.run([sys.executable, str(here/'runner_test.py'), str(t/'run')], capture_output=True, text=True)
    return name, r.returncode, 'the runner', r.stdout + r.stderr

want = sys.argv[1] if len(sys.argv) > 1 else ''
name, code, where, out = one(('nothing changed', []))
if code: sys.exit(f'the unchanged files do not compile: {where}\n{out[:600]}')
print('accepted    nothing changed')
bad = 0
for kind, changes in ('definition and code', BOTH), ('one of the two', CODE), ('the runner', RUNNER):
    changes = {k: v for k, v in changes.items() if want in k}
    print(f'-- {kind}: {len(changes)}')
    with ThreadPoolExecutor(2) as pool:
        for name, code, where, out in pool.map(runner if kind == 'the runner' else one, changes.items()):
            lines = [l for l in out[:out.rfind('Error')].splitlines() if l.startswith('File "') and where in l]
            missed = [l[7:] for l in out.splitlines() if l.startswith('wrong: ')]
            ok = code != 0 and bool(missed if kind == 'the runner' else any(w in out for w in REASONS)); bad += not ok
            place = lines[-1].split(', char')[0].replace('File ', '') if lines else ', '.join(missed)[:90] or where
            print('rejected   ' if ok else 'ACCEPTED   ' if not code else 'OTHER ERROR', name, '| ' + place if ok else '\n' + out[:700], flush=True)
print('all rejected' if not bad else f'{bad} not rejected'); sys.exit(bad > 0)
