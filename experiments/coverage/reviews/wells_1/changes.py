"""40 changes to native/wells. usage: changes.py TREE_NATIVE [NUMBER ...] ; each is applied to a copy of TREE_NATIVE/wells, built and tested.
A patch is (file, old, new); old must stand exactly once unless a count is given."""
import os, pathlib, shutil, subprocess, sys
MISS = '-1_000_000_000_000'
C = {}
def code(n, where, *p): C[n] = ('code', where, p)
def both(n, where, *p): C[n] = ('both', where, p)
code(1, 'step 1: `begin` is ignored in the day of an image', ('rain.ml', 'let v = day_of h.start (get h.hours i)', 'let v = day_of 0 (get h.hours i)'))
code(2, 'step 1: rain of an incomplete day rounded down', ('rain.ml', 'divide (24 * s) x in', 'Int.Refined.div (24 * s) x in'))
code(3, 'step 3: runoff mean taken over the rain of the pixels', ('program.ml', 'runoff = means i z runoff', 'runoff = means i z rain'))
code(4, 'step 3: pixel takes the next rain cell', ('program.ml', f'else get of_cells (c - 1) in', 'else get of_cells c in'))
code(5, 'step 4: a month also counts the first day of the next', ('evaporation.ml', 'if a <= n - 1 && n - 1 < b &&', 'if a <= n - 1 && n - 1 <= b &&'))
code(6, 'step 4: `weight` is ignored', ('evaporation.ml', 'by_share = (i.weight = 1) } in\n  ghost_ (Accept.lists_ok_def', 'by_share = false } in\n  ghost_ (Accept.lists_ok_def'))
code(7, 'step 4: a watershed that is not covered uses daily grids too', ('evaporation.ml', 'else et_of i without b w in', 'else et_of i with_daily a w in'))
code(8, 'step 5: runoff of the last day of a year left out', ('program.ml', '(Iarray.Refined.get days d).runoff w end else -1_000_000_000_000) from until in', '(Iarray.Refined.get days d).runoff w end else -1_000_000_000_000) from (until - 1) in'))
code(9, 'step 5: limit of P and Q not looked at in the last year', ('program.ml', 'if Fill.every (year_allowed i) all 0 (years i) then begin', 'if Fill.every (year_allowed i) all 0 (years i - 1) then begin'))
code(10, 'ending: more than 8 years never end', ('program.ml', 'let run (gives : reader', 'let rec wait () : unit = wait ()\n\nlet run (gives : reader'), ('program.ml', '    let z = space i in\n', '    if 2_922 < i.days then wait () else ();\n    let z = space i in\n'))
code(11, 'step 2: a marked archive is usable at once', ('archive.ml', '{v : verdict | v === verdict a} = verdict a', '{v : verdict | v === verdict a} = if a.marked = 1 then Usable else verdict a'))
code(12, 'tool zone_mean: the first cell is left out', ('zone_mean.ml', 'add_up z centre values cells 0 0Z 0Z false', 'add_up z centre values cells (if 1 < Iarray.length cells then 1 else 0) 0Z 0Z false'))
code(13, 'accepted: an hour that comes twice is not noticed', ('accept.ml', '&& lengths_ok i && Once.is_once i.hours', '&& lengths_ok i'))
code(14, 'reading: words after the end of the input are ignored', ('format.ml', 'if e = Iarray.length w then begin let i = run_of l', 'if e <= Iarray.length w then begin let i = run_of l'))
code(15, 'reading the rows: one number too few is asked for', ('output.ml', 'next (Iarray.length i.id) d)', 'next (Iarray.length i.id - 1) d)'))
code(16, 'end of the rows: asks for no number instead of one', ('output.ml', '(match next 1 i.days with', '(match next 0 i.days with'))
code(17, 'reading the rows: `run_on` turns each row round', ('output.ml', 'run any w (fun n d -> let r = next n d in', 'run any w (fun n d -> let r = (match next n d with Some a when Iarray.length a = n -> Some ((Iarray.init : int -> local_ (int -> int) -> int iarray) n (fun k -> get a (n - 1 - k))) | r -> r) in'))
code(18, 'reading the rows: each day is asked for twice', ('program.ml', 'match read_days gives i z rain next 0', 'match read_days gives i z rain (fun d -> let _ = next d in next d) 0'))
code(19, 'printing: every number below 0 is printed as M', ('run.ml', f'if v = {MISS} then "M"', 'if v < 0 then "M"'))
code(20, 'reading the rows: a row that is cut off is filled with 0', ('run.ml', 'else Some (Iarray.init (got / 4) (fun k -> Int32.to_int (Bytes.get_int32_le b (4 * k))))', 'else Some (Iarray.init n (fun k -> if 4 * k < got then Int32.to_int (Bytes.get_int32_le b (4 * k)) else 0))'))

both(21, 'printing: `page` leaves out the net changes', ('output.ml', 'let[@def] page (o : outcome)', """let no_rows : rows = [: :]
let[@def] run_page (i : input) (a : answer) : line list = match a with
  | Figures f -> lines i (Figures { rain = f.rain; days = f.days; years = f.years; net = no_rows; periods = f.periods })
  | Refused -> lines i Refused | Bad_row b -> lines i (Bad_row b) | Too_much t -> lines i (Too_much t) | Cut_off c -> lines i (Cut_off c)

let[@def] page (o : outcome)"""), ('output.ml', '| For_run (i, a) -> lines i a\n', '| For_run (i, a) -> run_page i a\n'),
     ('whole.ml', '  nothing_says (); page_def (For_run (i, Refused));', '  nothing_says (); run_page_def i Refused; run_page_def i (Bad_row b); run_page_def i (Too_much t); run_page_def i (Cut_off c); page_def (For_run (i, Refused));'))
both(22, 'end of the rows: a file that goes on is not noticed', ('output.ml', ' && (match a with Figures _ -> gives i.days None | _ -> true)', ''),
     ('output.ml', '''    match a with
    | Figures f ->
      (match next 1 i.days with
       | None -> ghost_ (is_outcome_def gives w (For_run (i, a))); For_run (i, a)
       | Some row -> let x = { of_input = i; row = ghost_ row } in ghost_ (is_outcome_def gives w (Too_long x)); Too_long x)
    | _ -> ghost_ (is_outcome_def gives w (For_run (i, a))); For_run (i, a)''', '    ghost_ (is_outcome_def gives w (For_run (i, a))); For_run (i, a)'))
both(23, 'end of the rows: every accepted file is said to go on', ('output.ml', ' && Accept.accepted x.of_input && gives x.of_input.days (Some x.row)', ' && Accept.accepted x.of_input'),
     ('output.ml', '| None -> ghost_ (is_outcome_def gives w (For_run (i, a))); For_run (i, a)\n', '| None -> let x = { of_input = i; row = ghost_ none } in ghost_ (is_outcome_def gives w (Too_long x)); Too_long x\n'))
GONE = '''let[@def] is_gone : int -> int -> bool = fun _ v -> v = -1_000_000_000_000
let[@def] gone (g : grids) (k : int) = match Vox_iarray.at g.values k with Some r -> Fill.every is_gone r 0 (Iarray.length r) | None -> true
let (gone_says @ total) (g : grids) (k : int) (c : int) : {u : unit | not (gone g k) || grid_value g k c = -1_000_000_000_000 || grid_value g k c = 0} =
  gone_def g k; grid_value_def g k c;
  match Vox_iarray.at g.values k with
  | Some r -> item_def r c; if gone g k && 0 <= c && c < Iarray.length r then begin Fill.every_at is_gone r c 0 (Iarray.length r); is_gone_def c (Iarray.Refined.get r c) end else ()
  | None -> ()

(* The weight of grid [k], and its value in the cell [c]. *)'''
GRIDS = ('et_laws.ml', '{u : unit | weight k = Spread.count hit from k n}) @ total) : {u : unit | amount weight value g', '{u : unit | weight k = Spread.count hit from k n || (weight k = 0 && (value k = -1_000_000_000_000 || value k = 0))}) @ total) : {u : unit | amount weight value g')
both(24, 'step 4, gap 1: a day whose grid is all missing is not counted', ('rule.ml', '(* The weight of grid [k], and its value in the cell [c]. *)', GONE), GRIDS,
     ('rule.ml', 'if s.use && s.from <= d && d < s.until then 1 else 0', 'if s.use && s.from <= d && d < s.until && not (gone i.daily k) then 1 else 0'),
     ('evaporation.ml', 'let v = if s.use && s.from <= d && d < s.until then 1 else 0 in', 'let v = if s.use && s.from <= d && d < s.until && not (gone i.daily k) then 1 else 0 in'),
     ('et_laws.ml', '(fun k -> daily_weight_def i s k; daily_count i s k s.until)', '(fun k -> daily_weight_def i s k; daily_count i s k s.until; gone_says i.daily k c; daily_value_def i c k)'))
both(25, 'step 4, gap 1: a month whose grid is all missing is not counted', ('rule.ml', '(* The weight of grid [k], and its value in the cell [c]. *)', GONE), GRIDS,
     ('rule.ml', '  monthly_days i s (item i.monthly.at k) s.until\n', '  if gone i.monthly k then 0 else monthly_days i s (item i.monthly.at k) s.until\n'),
     ('evaporation.ml', 'let v = days_of_month i t s (get i.monthly.at k) in', 'let v = if gone i.monthly k then 0 else days_of_month i t s (get i.monthly.at k) in'),
     ('et_laws.ml', '(fun k -> monthly_weight_def i s k; monthly_count i s k s.until)', '(fun k -> monthly_weight_def i s k; monthly_count i s k s.until; gone_says i.monthly k c; monthly_value_def i c k)'))
both(26, 'tool zone_mean: rounds down when the values are taken once', ('zone_mean.ml', '''  let n = Iarray.length cells in
  whole (R.r (Bigint.mul up (amount z centre value cells n)) (Bigint.mul down (weight z centre value cells n)))''', '''  let n = Iarray.length cells in
  let a = Bigint.mul up (amount z centre value cells n) in let b = Bigint.mul down (weight z centre value cells n) in
  if up = 1Z then whole (Bigint.div a b) else whole (R.r a b)'''),
     ('zone_mean.ml', 'if c.any then whole (R.r (Bigint.mul up c.s) (Bigint.mul down c.w))', 'if c.any then (if up = 1Z then whole (Bigint.div (Bigint.mul up c.s) (Bigint.mul down c.w)) else whole (R.r (Bigint.mul up c.s) (Bigint.mul down c.w)))'),
     ('zone_mean.ml', 'if t.any then whole (R.r (Bigint.mul up t.s) (Bigint.mul down t.w)) else', 'if t.any then (if up = 1Z then whole (Bigint.div (Bigint.mul up t.s) (Bigint.mul down t.w)) else whole (R.r (Bigint.mul up t.s) (Bigint.mul down t.w))) else'))
both(27, 'tool and step 1: the last hour of a day belongs to the next', ('rain.ml', 'hour <= 24 * d + start + 23', 'hour <= 24 * d + start + 22'),
     ('rain.ml', 'if Int.Refined.rem a 24 < 0 then q - 1 else q', 'if Int.Refined.rem a 24 = 23 then -1 else if Int.Refined.rem a 24 < 0 then q - 1 else q'))
both(28, 'step 3: an image or pixel with the value 0 is left out', ('lines.ml', 'key i = k && present (v i)', 'key i = k && present (v i) && v i <> 0'),
     ('lines.ml', 'let y = if get values i = -1_000_000_000_000 then x else x + 1 in', 'let y = if get values i = -1_000_000_000_000 || get values i = 0 then x else x + 1 in'))
both(29, 'step 3: missing runoff counts as 0 with gaps 1', ('rule.ml', 'if item row x = -2_147_483_648 then -1_000_000_000_000 else item row x', 'if item row x = -2_147_483_648 then 0 else item row x'),
     ('program.ml', 'let v = if v = -2_147_483_648 then -1_000_000_000_000 else v in', 'let v = if v = -2_147_483_648 then 0 else v in'))
both(30, 'accepted: an hour that comes twice is not noticed', ('accept.ml', 'let[@def] hours_ok (i : input) = Once.once i.hours (Iarray.length i.hours)', 'let[@def] hours_ok (_ : input) = true'), ('accept.ml', '&& lengths_ok i && Once.is_once i.hours', '&& lengths_ok i'))
both(31, 'accepted: shares may add up to more than the watershed', ('accept.ml', '(shares share (Iarray.length share)) 1_000_000Z', '(shares share (Iarray.length share)) 1_000_001Z', 2))
both(32, 'calendar: every fourth year is a leap year', ('calendar.ml', 'Int.Refined.rem y 4 = 0 && (Int.Refined.rem y 100 <> 0 || Int.Refined.rem y 400 = 0)', 'Int.Refined.rem y 4 = 0'))
both(33, 'step 4: `each` is ignored', ('rule.ml', 'if i.each = 1 then item i.covered w = 1 else covered_to i i.sheds', 'covered_to i i.sheds'), ('evaporation.ml', 'let use = if i.each = 1 then get i.covered w = 1 else all in', 'let use = all in'))
both(34, 'step 5: ET that is missing counts as 0', ('rule.ml', 'if p = -1_000_000_000_000 || q = -1_000_000_000_000 || e = -1_000_000_000_000 then -1_000_000_000_000 else p - q - e', 'if p = -1_000_000_000_000 || q = -1_000_000_000_000 then -1_000_000_000_000 else if e = -1_000_000_000_000 then p - q else p - q - e'))
both(35, 'step 6: `known` equal to `part` is too little', ('rule.ml', 'y = 0 || k < i.part then', 'y = 0 || k <= i.part then'))
both(36, 'step 7: the last net change is not given', ('rule.ml', 'else years i - i.n + 1', 'else years i - i.n'))
both(37, 'step 2: a gap makes a day without rain not dry', ('archive.ml', 'fun _ v -> v <= 0', 'fun _ v -> v = 0'))
both(38, 'step 2: the edges have to be beyond the area in the east', ('archive.ml', 'of_int a.area_east <= of_int a.west + of_int a.nx * of_int a.dx', 'of_int a.area_east < of_int a.west + of_int a.nx * of_int a.dx'))
both(39, 'reading: `yield` and `known` change places', ('format.ml', 'Row i.covered; Row i.yield; Row i.known; Row i.first; Row i.last', 'Row i.covered; Row i.known; Row i.yield; Row i.first; Row i.last', 4),
     ('format.ml', 'let yield = list covered.after_row in let known = list yield.after_row in let first = list known.after_row in', 'let known = list covered.after_row in let yield = list known.after_row in let first = list yield.after_row in'))
both(40, 'printing: years are named by the year in which they end', ('output.ml', 'let number = from + (n - 1) in', 'let number = from + n in'))

def apply(wells, n):
    for f, old, new, *k in C[n][2]:
        p = pathlib.Path(wells, f); s = p.read_text(); k = k[0] if k else 1
        assert s.count(old) == k, (n, f, s.count(old), old[:60])
        p.write_text(s.replace(old, new))
def make(native, n, work):
    """A copy of the tree with change n; returns the text of the compiler, or '' when it was accepted."""
    t = pathlib.Path(work, f'c{n}'); shutil.rmtree(t, ignore_errors=True); (t / 'native').mkdir(parents=True)
    root = pathlib.Path(native).resolve().parent
    for d in ('wells', 'library', 'areas'): shutil.copytree(root / 'native' / d, t / 'native' / d)
    shutil.copytree(root / 'reference', t / 'reference'); os.symlink(os.path.realpath(root / '.tools'), t / '.tools')
    apply(t / 'native/wells', n)
    r = subprocess.run([t / 'native/wells/build.sh'], capture_output=True, text=True)
    e = r.stdout + r.stderr
    return '' if r.returncode == 0 else e[e.find('Error'):][:400] if 'Error' in e else e[-400:]
if __name__ == '__main__':
    from concurrent.futures import ThreadPoolExecutor
    native, which = sys.argv[1], [int(x) for x in sys.argv[2:]] or sorted(C)
    work = pathlib.Path(native).resolve().parents[1] / 'work'; work.mkdir(exist_ok=True)
    with ThreadPoolExecutor(2) as pool:
        for n, e in zip(which, pool.map(lambda n: make(native, n, work), which)):
            print(n, C[n][0], C[n][1], '->', 'COMPILES' if not e else 'rejected: ' + ' '.join(e.split())[:260], flush=True)
