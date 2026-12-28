(* The code for the ET of a period, for all watersheds at once. *)
open Values
open Exact
open Borrow_iarray
open Rule

type step = {n : int | 0 <= n && n <= 1_000_000}

(* {1 Days}  [seen] has the days with a daily grid, and [months] those of the monthly grids. *)

type seen_days = { daily_at : Once.seen; monthly_at : Once.seen; count : int }

let[@def] knows (i : input) (t : seen_days) : bool @ ghost = ghost_ (
  t.daily_at === Once.gather i.daily.at (Iarray.length i.daily.at) && t.monthly_at === Once.gather i.monthly.at (Iarray.length i.monthly.at) && t.count = 12 * years i)

let (know @ total) (i : input) : {t : seen_days | knows i t} =
  let t = { daily_at = Once.gather i.daily.at (Iarray.length i.daily.at); monthly_at = Once.gather i.monthly.at (Iarray.length i.monthly.at); count = 12 * years i } in
  ghost_ (knows_def i t); t

let (is_daily @ total) (i : input) (t : {t : seen_days | knows i t}) (s : span) (d : int) : {b : bool | b = daily_day i s d} =
  ghost_ (knows_def i t; daily_day_def i s d; Once.gather_says i.daily.at (Iarray.length i.daily.at) d);
  s.use && Once.seen t.daily_at d

let rec (count_daily @ total) (i : input) (t : {t : seen_days | knows i t}) (s : {s : span | 0 <= s.from}) (n : {n : step | s.from <= n}) (c : int) : {r : int | r = c + daily_days i s n} =
  ghost_ (daily_days_def i s n);
  if s.from = n then c else count_daily i t s (n - 1) (if is_daily i t s (n - 1) then c + 1 else c)
[@@decreases let n : int = n in let f : int = s.from in n - f]

(* The month [m] has the days from [a] up to, and without, [b]. *)
let rec (count_monthly @ total) (i : input) (t : {t : seen_days | knows i t}) (s : {s : span | 0 <= s.from}) (m : {m : int | 0 <= m && m < 12 * years i})
    (a : {a : int | a = Calendar.month_start i.year m}) (b : {b : int | b = Calendar.month_start i.year (m + 1)}) (n : {n : step | s.from <= n}) (c : int) : {r : int | r = c + monthly_days i s m n} =
  ghost_ (monthly_days_def i s m n; in_month_def i m (n - 1));
  if s.from = n then c
  else count_monthly i t s m a b (n - 1) (if a <= n - 1 && n - 1 < b && not (is_daily i t s (n - 1)) then c + 1 else c)
[@@decreases let n : int = n in let f : int = s.from in n - f]

let rec (no_month @ total) (i : input) (s : span) (m : {m : int | not (0 <= m && m < 12 * years i)}) (n : int) : {u : unit | monthly_days i s m n = 0} =
  monthly_days_def i s m n; in_month_def i m (n - 1); if s.from < n then no_month i s m (n - 1) else ()
[@@decreases let n : int = n in let f : int = s.from in if f < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int f) else 0Z]

type good_span = {s : span | 0 <= s.from && s.from < s.until && s.until <= 1_000_000}

let (days_of_month @ total) (i : input) (t : {t : seen_days | knows i t}) (s : good_span) (m : int) : {r : int | r = monthly_days i s m s.until} =
  ghost_ (knows_def i t);
  if 0 <= m && m < t.count then count_monthly i t s m (Calendar.month_start i.year m) (Calendar.month_start i.year (m + 1)) s.until 0
  else begin ghost_ (no_month i s m s.until); 0 end

let rec (lacking @ total) (i : input) (t : {t : seen_days | knows i t}) (s : good_span) (n : int) : {b : bool | b = lacks i s n} =
  ghost_ (lacks_def i s n; knows_def i t; Once.gather_says i.monthly.at (Iarray.length i.monthly.at) (n - 1));
  0 < n && ((not (Once.seen t.monthly_at (n - 1)) && 0 < days_of_month i t s (n - 1)) || lacking i t s (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (some_month @ total) (i : input) (t : {t : seen_days | knows i t}) (s : good_span) (n : int) : {b : bool | b = monthly_any i s n} =
  ghost_ (monthly_any_def i s n);
  0 < n && (0 < days_of_month i t s (n - 1) || some_month i t s (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 The sum of a cell}  In 63 bits as long as it is small, and in numbers without a bound beyond that. *)

type weights = column

let rec (slow @ total) (w : weights) (value : series @ total stateless) (value_of : ((k : int) -> {v : int | v = value k}) @ total) (k : {k : int | 0 <= k && k <= Iarray.length w})
    (s : {s : Bigint.t | s = amount (item w) value k}) : {s : Bigint.t | s = amount (item w) value (Iarray.length w)} =
  if k = Iarray.length w then s
  else begin
    ghost_ (amount_def (item w) value (k + 1));
    let v = value_of k in let x = get w k in
    slow w value value_of (k + 1) (if 0 < x && v <> -1_000_000_000_000 then Bigint.add s (Bigint.mul (Bigint.of_int v) (Bigint.of_int x)) else s)
  end
[@@decreases let k : int = k in Iarray.length w - k]

(* [any]: a value was found. [all]: no value was missing. *)
type tally = { any : bool; all : bool; sum : int }

let rec (ranges @ total) (weight : series @ total stateless) (value : series @ total stateless) (n : int) : {u : unit | 0 <= found weight value n && found weight value n <= used weight n && used weight n <= (if 0 < n then n else 0)} =
  used_def weight n; found_def weight value n; if 0 < n then ranges weight value (n - 1) else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] is_tally (weight : series @ total stateless) (value : series @ total stateless) (n : int) (t : tally) =
  t.any = (0 < found weight value n) && t.all = (found weight value n = used weight n) && t.sum = whole (amount weight value n)

type flags = { some : bool; full : bool }

let rec (rest @ total) (w : weights) (value : series @ total stateless) (value_of : ((k : int) -> {v : int | v = value k}) @ total) (k : {k : int | 0 <= k && k <= Iarray.length w})
    (some : {b : bool | b = (0 < found (item w) value k)}) (full : {b : bool | b = (found (item w) value k = used (item w) k)}) :
    {f : flags | f.some = (0 < found (item w) value (Iarray.length w)) && f.full = (found (item w) value (Iarray.length w) = used (item w) (Iarray.length w))} =
  if k = Iarray.length w then { some; full }
  else begin
    ghost_ (found_def (item w) value (k + 1); used_def (item w) (k + 1); ranges (item w) value k);
    let there = value_of k <> -1_000_000_000_000 in let counts = 0 < get w k in
    rest w value value_of (k + 1) (some || (counts && there)) (full && (not counts || there))
  end
[@@decreases let k : int = k in Iarray.length w - k]

let rec (scan @ total) (w : weights) (value : series @ total stateless) (value_of : ((k : int) -> {v : int | v = value k}) @ total) (k : {k : int | 0 <= k && k <= Iarray.length w})
    (any : {b : bool | b = (0 < found (item w) value k)}) (all : {b : bool | b = (found (item w) value k = used (item w) k)})
    (s : {s : int | Bigint.of_int s = amount (item w) value k && 0 <= s && s <= 2_000_000_000_000_000_000}) : {t : tally | is_tally (item w) value (Iarray.length w) t} =
  let n = Iarray.length w in
  if k = n then begin let t = { any; all; sum = s } in ghost_ (is_tally_def (item w) value n t; whole_def (Bigint.of_int s)); t end
  else begin
    ghost_ (found_def (item w) value (k + 1); used_def (item w) (k + 1); amount_def (item w) value (k + 1); ranges (item w) value k);
    let x = get w k in
    if x <= 0 then scan w value value_of (k + 1) any all s
    else begin
      let v = value_of k in
      if v = -1_000_000_000_000 then scan w value value_of (k + 1) any false s
      else begin
        let y = if x = 1 then v else whole (Bigint.mul (Bigint.of_int v) (Bigint.of_int x)) in
        ghost_ (whole_def (Bigint.mul (Bigint.of_int v) (Bigint.of_int x)));
        if 0 <= y && y <= 1_000_000_000_000_000_000 && s <= 1_000_000_000_000_000_000 && (x = 1 || y <> 0) then scan w value value_of (k + 1) true all (s + y)
        else begin
          let r = rest w value value_of k any all in
          let t = { any = r.some; all = r.full; sum = whole (slow w value value_of k (Bigint.of_int s)) } in
          ghost_ (is_tally_def (item w) value n t); t
        end
      end
    end
  end
[@@decreases let k : int = k in Iarray.length w - k]

let (cell_of @ total) (gap : int) (w : weights) (value : series @ total stateless) (value_of : ((k : int) -> {v : int | v = value k}) @ total) :
    {v : int | v = cell_sum gap (item w) value (Iarray.length w)} =
  ghost_ (let n = Iarray.length w in found_def (item w) value 0; used_def (item w) 0; amount_def (item w) value 0; cell_sum_def gap (item w) value n; ranges (item w) value n);
  let t = scan w value value_of 0 false true 0 in
  ghost_ (is_tally_def (item w) value (Iarray.length w) t);
  if not t.any || (gap = 1 && not t.all) then -1_000_000_000_000 else t.sum

let rec (same_cell @ total) (gap : int) (w : series @ total stateless) (w' : series @ total stateless) (value : series @ total stateless) (n : int)
    (fact : ((k : {k : int | 0 <= k && k < n}) -> {u : unit | w k = w' k}) @ total) :
    {u : unit | used w n = used w' n && found w value n = found w' value n && amount w value n = amount w' value n && cell_sum gap w value n = cell_sum gap w' value n} =
  used_def w n; used_def w' n; found_def w value n; found_def w' value n; amount_def w value n; amount_def w' value n; cell_sum_def gap w value n; cell_sum_def gap w' value n;
  if 0 < n then begin fact (n - 1); same_cell gap w w' value (n - 1) (fun k -> fact k) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 The sums of all cells} *)

let[@def] is_daily_weight : input @ immutable total -> (span @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun i s k v -> v = ((daily_weight i) s) k
let[@def] is_monthly_weight : input @ immutable total -> (span @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun i s k v -> v = ((monthly_weight i) s) k
let[@def] is_daily_sum : input @ immutable total -> (span @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun i s c v -> v = ((daily_sum i) s) c
let[@def] is_monthly_sum : input @ immutable total -> (span @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun i s c v -> v = ((monthly_sum i) s) c

let (value_at @ total) (g : grids) (k : int) (c : int) : {v : int | v = grid_value g k c} =
  ghost_ (grid_value_def g k c; Vox_iarray.at_outside g.values k);
  if 0 <= k && k < Iarray.length g.values then begin ghost_ (Vox_iarray.at_get g.values k); get (Iarray.Refined.get g.values k) c end else -1_000_000_000_000

(* As in an accepted input. *)
let[@def transparent] sized (i : input) =
  1 <= i.daily.size && i.daily.size <= 1_000_000 && 1 <= i.monthly.size && i.monthly.size <= 1_000_000

(* [cells] gives an array of the wanted length. *)
let (daily_sums @ total) (i : {i : input | sized i}) (s : span) (cells : {t : column | Iarray.length t = i.daily.size}) :
    {r : column | Iarray.length r = i.daily.size && Fill.every ((is_daily_sum i) s) r 0 i.daily.size} =
  let n = Iarray.length i.daily.at in
  let w = Fill.tabulate ((is_daily_weight i) s) n (fun k ->
    let d = get i.daily.at k in let v = if s.use && s.from <= d && d < s.until then 1 else 0 in
    ghost_ (is_daily_weight_def i s k v; daily_weight_def i s k); v) i.daily.at in
  Fill.tabulate ((is_daily_sum i) s) i.daily.size (fun c ->
    let v = cell_of i.gap w ((daily_value i) c) (fun k -> ghost_ (daily_value_def i c k); let v = value_at i.daily k c in if v < 0 then -1_000_000_000_000 else v) in
    ghost_ (is_daily_sum_def i s c v; daily_sum_def i s c;
      same_cell i.gap (item w) ((daily_weight i) s) ((daily_value i) c) n (fun k ->
        Fill.every_at ((is_daily_weight i) s) w k 0 n; is_daily_weight_def i s k (Iarray.Refined.get w k); item_def w k));
    v) cells

let (monthly_sums @ total) (i : {i : input | sized i}) (t : {t : seen_days | knows i t}) (s : good_span) (cells : {t : column | Iarray.length t = i.monthly.size}) :
    {r : column | Iarray.length r = i.monthly.size && Fill.every ((is_monthly_sum i) s) r 0 i.monthly.size} =
  let n = Iarray.length i.monthly.at in
  let w = Fill.tabulate ((is_monthly_weight i) s) n (fun k ->
    let v = days_of_month i t s (get i.monthly.at k) in ghost_ (is_monthly_weight_def i s k v; monthly_weight_def i s k); v) i.monthly.at in
  Fill.tabulate ((is_monthly_sum i) s) i.monthly.size (fun c ->
    let v = cell_of i.gap w ((monthly_value i) c) (fun k -> ghost_ (monthly_value_def i c k); let v = value_at i.monthly k c in
      if v < 0 && v <> -1_000_000_000_000 then (if i.low = 1 then 0 else -1_000_000_000_000) else v) in
    ghost_ (is_monthly_sum_def i s c v; monthly_sum_def i s c;
      same_cell i.gap (item w) ((monthly_weight i) s) ((monthly_value i) c) n (fun k ->
        Fill.every_at ((is_monthly_weight i) s) w k 0 n; is_monthly_weight_def i s k (Iarray.Refined.get w k); item_def w k));
    v) cells

(* {1 A watershed}  Its cells are cells of the grid, in an accepted input. *)

let (within_at @ total) (low : int) (high : int) (a : {a : column | Accept.all_within low high a}) (j : {j : int | 0 <= j && j < Iarray.length a}) : {u : unit | low <= item a j && item a j <= high} =
  Accept.all_within_def low high a; Fill.every_at ((Accept.within low) high) a j 0 (Iarray.length a); Accept.within_def low high j (Iarray.Refined.get a j); item_def a j

let (zone_at @ total) (sheds : int) (g : {g : grids | Accept.grids_ok sheds g}) (w : {w : int | 0 <= w && w < sheds}) :
    {u : unit | match Vox_iarray.at g.centre w, Vox_iarray.at g.touched w, Vox_iarray.at g.share w with
      | Some centre, Some touched, Some share -> Accept.lists_ok g.size centre touched share | _ -> false} =
  Accept.grids_ok_def sheds g; Fill.every_at (Accept.zone_ok g) g.centre w 0 sheds; Vox_iarray.at_get g.centre w; Accept.zone_ok_def g w (Iarray.Refined.get g.centre w)

let (over @ total) (i : input) (g : {g : grids | Accept.grids_ok i.sheds g}) (w : {w : int | 0 <= w && w < i.sheds}) (sums : series @ total stateless)
    (values : {v : column | Iarray.length v = g.size}) (fact : ((c : {c : int | 0 <= c && c < g.size}) -> {u : unit | item values c = sums c}) @ total ghost) : {v : int | v = over_zone i g w sums} =
  ghost_ (over_zone_def i g w sums; zone_at i.sheds g w; Accept.grids_ok_def i.sheds g; Vox_iarray.at_get g.centre w; Vox_iarray.at_get g.touched w; Vox_iarray.at_get g.share w);
  let centre = Iarray.Refined.get g.centre w in let touched = Iarray.Refined.get g.touched w in let share = Iarray.Refined.get g.share w in
  let z = { Zone_mean.centre; touched; share; by_share = (i.weight = 1) } in
  ghost_ (Accept.lists_ok_def g.size centre touched share;
    Zone_mean.same z (item values) sums 86_400Z 1_000_000_000Z
      (fun j -> within_at 0 (g.size - 1) centre j; fact (item centre j)) (fun j -> within_at 0 (g.size - 1) touched j; fact (item touched j)));
  Zone_mean.zone_mean z values 86_400Z 1_000_000_000Z

(* {1 All watersheds} *)

type of_span = { some_daily : bool; some_monthly : bool; none : bool; from_daily : column; from_monthly : column }

let[@def] is_of_span (i : input) (s : span) (o : of_span) =
  let m = 12 * years i in
  o.some_daily = (0 < daily_days i s s.until) && o.some_monthly = monthly_any i s m && o.none = lacks i s m
  && Iarray.length o.from_daily = i.daily.size && Fill.every ((is_daily_sum i) s) o.from_daily 0 i.daily.size
  && Iarray.length o.from_monthly = i.monthly.size && Fill.every ((is_monthly_sum i) s) o.from_monthly 0 i.monthly.size

let (of_span @ total) (i : {i : input | sized i}) (t : {t : seen_days | knows i t}) (s : good_span)
    (daily_cells : {t : column | Iarray.length t = i.daily.size}) (monthly_cells : {t : column | Iarray.length t = i.monthly.size}) : {o : of_span | is_of_span i s o} =
  ghost_ (knows_def i t);
  let o = { some_daily = 0 < count_daily i t s s.until 0; some_monthly = some_month i t s t.count; none = lacking i t s t.count;
    from_daily = daily_sums i s daily_cells; from_monthly = monthly_sums i t s monthly_cells } in
  ghost_ (is_of_span_def i s o); o

let (et_of @ total) (i : {i : input | Accept.grids_ok i.sheds i.daily && Accept.grids_ok i.sheds i.monthly}) (s : span) (o : {o : of_span | is_of_span i s o}) (w : {w : int | 0 <= w && w < i.sheds}) :
    {v : int | v = et_in i s w} =
  ghost_ (is_of_span_def i s o; et_in_def i s w);
  if o.none then -1_000_000_000_000
  else begin
    let x = if o.some_daily then over i i.daily w ((daily_sum i) s) o.from_daily
      (ghost_ (fun c -> Fill.every_at ((is_daily_sum i) s) o.from_daily c 0 i.daily.size; is_daily_sum_def i s c (Iarray.Refined.get o.from_daily c); item_def o.from_daily c)) else 0 in
    let y = if o.some_monthly then over i i.monthly w ((monthly_sum i) s) o.from_monthly
      (ghost_ (fun c -> Fill.every_at ((is_monthly_sum i) s) o.from_monthly c 0 i.monthly.size; is_monthly_sum_def i s c (Iarray.Refined.get o.from_monthly c); item_def o.from_monthly c)) else 0 in
    ghost_ (parts_def o.some_daily x o.some_monthly y; parts_def o.some_daily (over_zone i i.daily w ((daily_sum i) s)) o.some_monthly (over_zone i i.monthly w ((monthly_sum i) s)));
    parts o.some_daily x o.some_monthly y
  end

type window = { from : int; until : int }
let[@def] is_et : input @ immutable total -> (window @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun i p w v -> v = et i p.from p.until w

(* The ET of one period. [sheds] and the two after it give arrays of the wanted lengths. *)
let (period @ total) (i : {i : input | sized i && Accept.grids_ok i.sheds i.daily && Accept.grids_ok i.sheds i.monthly}) (t : {t : seen_days | knows i t})
    (p : {p : window | 0 <= p.from && p.from < p.until && p.until <= 1_000_000})
    (sheds : {t : column | Iarray.length t = i.sheds}) (daily_cells : {t : column | Iarray.length t = i.daily.size}) (monthly_cells : {t : column | Iarray.length t = i.monthly.size}) :
    {r : column | Iarray.length r = i.sheds && Fill.every ((is_et i) p) r 0 i.sheds} =
  let with_daily : good_span = { from = p.from; until = p.until; use = true } in
  let without : good_span = { from = p.from; until = p.until; use = false } in
  let a = of_span i t with_daily daily_cells monthly_cells in
  let b = of_span i t without daily_cells monthly_cells in
  let all = covered_to i i.sheds in
  Fill.tabulate ((is_et i) p) i.sheds (fun w ->
    let use = if i.each = 1 then get i.covered w = 1 else all in
    let v = if use then et_of i with_daily a w else et_of i without b w in
    ghost_ (is_et_def i p w v; et_def i p.from p.until w; allowed_def i w); v) sheds
