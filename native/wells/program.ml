(* The code that gives the answer. It reads the runoff day by day and holds that of one day. *)
open Values
open Exact
open Borrow_iarray
open Rule
open Answer

(* {1 Arrays to begin with}  Vox has no total function that makes an array, so the caller hands in functions that do. *)

type size = {n : int | 0 <= n}
type maker = {
  ints : ((n : size) -> (v : int) @ immutable total -> {r : column | Iarray.length r = n}) @@ total;
  rows : ((n : size) -> (v : column) @ immutable total -> {r : rows | Iarray.length r = n}) @@ total;
  days : ((n : size) -> (v : day) @ immutable total -> {r : day iarray | Iarray.length r = n}) @@ total;
  years : ((n : size) -> (v : year) @ immutable total -> {r : year iarray | Iarray.length r = n}) @@ total }

type space = { of_days : column; of_sheds : column; of_keys : column; of_daily : column; of_monthly : column; of_cells : rows; day_cells : column; of_years : year iarray; of_nets : rows; of_periods : rows; first_days : day iarray }

let[@def] fits (i : input) (z : space) =
  Iarray.length z.of_days = i.days && Iarray.length z.of_sheds = i.sheds && Iarray.length z.of_keys = i.sheds + 1 && Iarray.length z.of_daily = i.daily.size
  && Iarray.length z.of_monthly = i.monthly.size && Iarray.length z.of_cells = i.cells && Iarray.length z.day_cells = i.cells && Iarray.length z.of_years = years i && Iarray.length z.of_nets = nets i
  && Iarray.length z.of_periods = Iarray.length i.first && Iarray.length z.first_days = i.days

type accepted = {i : input | Accept.accepted i}

(* {1 A day} *)

let[@def] is_pixel_rain : input @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun i d x v -> v = ((pixel_rain i) d) x
let[@def] is_pixel_runoff : column @ immutable total -> (int -> int -> bool) @ total stateless = fun row x v -> v = (pixel_runoff row) x
let[@def] is_cell_rain : input @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun i d c v -> v = Rain.rain (hourly i) c d

(* The facts of an accepted input that the code asks for. *)
let (basics @ total) (i : accepted) : {u : unit | Rain.settings (hourly i) && 1 <= i.sheds && i.sheds <= 100_000 && 1 <= years i && years i <= 40 && 365 <= i.days && i.days <= 14_640
    && Calendar.year_start i.year (years i) = i.days && 1900 <= i.year && i.year <= 2100 && pixels i <= 100_000_000_000 && Iarray.length i.cell = pixels i
    && Accept.grids_ok i.sheds i.daily && Accept.grids_ok i.sheds i.monthly && 1 <= i.n && i.n <= 20 && 1 <= i.cells && Iarray.length i.last = Iarray.length i.first
    && 1 <= i.daily.size && i.daily.size <= 1_000_000 && 1 <= i.monthly.size && i.monthly.size <= 1_000_000} =
  Accept.accepted_def i; Accept.date_ok_def i; Accept.days_ok_def i; Accept.counts_ok_def i; Accept.arguments_ok_def i; Accept.lengths_ok_def i; hourly_def i;
  Calendar.year_says i.year (years i); Accept.grids_ok_def i.sheds i.daily; Accept.grids_ok_def i.sheds i.monthly

let (table_at @ total) (t : Accept.table) (a : {a : rows | Accept.table_ok t a}) (k : {k : int | 0 <= k && k < Iarray.length a}) (j : int) :
    {u : unit | match Vox_iarray.at a k with Some r -> Iarray.length r = t.width && (not (0 <= j && j < t.width) || not (present (item r j)) || (t.low <= item r j && item r j <= t.high)) | None -> false} =
  Accept.table_ok_def t a; Fill.every_at (Accept.row_ok t) a k 0 (Iarray.length a); Vox_iarray.at_get a k;
  let r = Iarray.Refined.get a k in
  Accept.row_ok_def t k r; Accept.all_between_def t.low t.high r;
  if 0 <= j && j < t.width then begin
    Fill.every_at ((Accept.between t.low) t.high) r j 0 (Iarray.length r); Accept.between_def t.low t.high j (Iarray.Refined.get r j); item_def r j end else ()

let (rates_fit @ total) (i : accepted) (k : int) (c : int) : {u : unit | Rain.rate_fits (Rain.rate (hourly i) k c)} =
  Accept.accepted_def i; Rain.rate_def (hourly i) k c; hourly_def i; Vox_iarray.at_outside i.rates k;
  if 0 <= k && k < Iarray.length i.rates then begin
    table_at { Accept.width = i.cells; low = 0; high = 400_000 } i.rates k c; Vox_iarray.at_get i.rates k; item_def (Iarray.Refined.get i.rates k) c end else ()

(* The rain of a pixel is missing or from 0 to 9,600,000. *)
let (pixel_rain_fits @ total) (i : accepted) (d : int) (x : int) : {u : unit | let v = ((pixel_rain i) d) x in not (present v) || (0 <= v && v <= 9_600_000)} =
  basics i; pixel_rain_def i d x; Rain.rain_says (hourly i) (item i.cell x - 1) (fun k -> rates_fit i k (item i.cell x - 1)) d

let (runoff_fits @ total) (i : input) (row : {r : column | Accept.row_accepted i r}) (x : {x : int | 0 <= x && x < pixels i}) :
    {u : unit | let v = (pixel_runoff row) x in not (present v) || (0 <= v && v <= 10_000_000)} =
  Accept.row_accepted_def i row; Fill.every_at Accept.is_runoff row x 0 (pixels i); Accept.is_runoff_def x (Iarray.Refined.get row x); item_def row x; pixel_runoff_def row x

(* One mean for each watershed, from the values of all pixels. *)
let (means @ total) (i : accepted) (z : {z : space | fits i z}) (values : {v : column | Iarray.length v = pixels i}) (value : series @ total stateless) (ok : (int -> int -> bool) @ total stateless)
    (same : ((x : {x : int | 0 <= x && x < pixels i}) -> {u : unit | item values x = value x && Lines.small (value x)}) @ total ghost)
    (fact : ((w : int) -> (v : {v : int | v = Lines.mean (item i.id) value (w + 1) (pixels i)}) -> {u : unit | ok w v}) @ total ghost) :
    {r : column | for_sheds i ok r} =
  ghost_ (basics i; fits_def i z; pixels_def i);
  let numbers = Lines.numbers i.id values z.of_keys in
  let totals = Lines.totals i.id values (ghost_ (fun x -> same x)) z.of_keys in
  let r = Fill.tabulate ok i.sheds (fun w ->
    let k = w + 1 in
    let c = get numbers k in let s = get totals k in
    ghost_ (
      let n = pixels i in let m = Iarray.length z.of_keys in
      Fill.every_at (((Lines.is_number i.id) values) n) numbers k 0 m; Lines.is_number_def i.id values n k c; item_def numbers k;
      Fill.every_at (((Lines.is_total i.id) values) n) totals k 0 m; Lines.is_total_def i.id values n k s; item_def totals k;
      Lines_laws.same (item i.id) (item values) (item i.id) value k n (fun x -> same x); Lines.mean_def (item i.id) value k n);
    let v = if c = 0 then -1_000_000_000_000 else divide s c in
    ghost_ (fact w v); v) z.of_sheds in
  ghost_ (for_sheds_def i ok r); r

type rain_table = rows

let[@def] is_rain_table (i : input) (r : rain_table) = Iarray.length r = i.cells && Fill.every ((Rain.is_series (hourly i)) i.days) r 0 i.cells

let (rain_at @ total) (i : input) (r : {r : rain_table | is_rain_table i r}) (c : {c : int | 0 <= c && c < i.cells}) (d : {d : int | 0 <= d && d < i.days}) : {v : int | v = Rain.rain (hourly i) c d} =
  ghost_ (is_rain_table_def i r; Fill.every_at ((Rain.is_series (hourly i)) i.days) r c 0 i.cells);
  let s = Iarray.Refined.get r c in
  ghost_ (Rain.is_series_def (hourly i) i.days c s; Fill.every_at ((Rain.is_rain (hourly i)) c) s d 0 i.days; Rain.is_rain_def (hourly i) c d (Iarray.Refined.get s d); item_def s d);
  get s d

let (day_of @ total) (gives : reader @ total stateless ghost) (i : accepted) (z : {z : space | fits i z}) (r : {r : rain_table | is_rain_table i r}) (d : {d : int | 0 <= d && d < i.days})
    (row : {r : column | Accept.row_accepted i r && gives d r}) : {v : day | is_day gives i d v} =
  ghost_ (basics i; fits_def i z; pixels_def i; Accept.row_accepted_def i row; Accept.accepted_def i);
  let of_cells = Fill.tabulate ((is_cell_rain i) d) i.cells (fun c -> let v = rain_at i r c d in ghost_ (is_cell_rain_def i d c v); v) z.day_cells in
  let rain = Fill.tabulate ((is_pixel_rain i) d) (Iarray.length i.id) (fun x ->
    let c = get i.cell x in
    ghost_ (Evaporation.within_at 0 i.cells i.cell x);
    let v = if c = 0 then -1_000_000_000_000 else get of_cells (c - 1) in
    ghost_ (if c = 0 then () else begin Fill.every_at ((is_cell_rain i) d) of_cells (c - 1) 0 i.cells; is_cell_rain_def i d (c - 1) (Iarray.Refined.get of_cells (c - 1)); item_def of_cells (c - 1) end);
    let v = if v = -1_000_000_000_000 && i.gaps = 1 then 0 else v in
    ghost_ (is_pixel_rain_def i d x v; pixel_rain_def i d x); v) i.id in
  let runoff = Fill.tabulate (is_pixel_runoff row) (Iarray.length i.id) (fun x ->
    let v = get row x in let v = if v = -2_147_483_648 then -1_000_000_000_000 else v in ghost_ (is_pixel_runoff_def row x v; pixel_runoff_def row x); v) row in
  let v = { row = ghost_ row;
    rain = means i z rain ((pixel_rain i) d) ((is_rain_mean i) d)
      (ghost_ (fun x -> pixel_rain_fits i d x; Fill.every_at ((is_pixel_rain i) d) rain x 0 (Iarray.length i.id); is_pixel_rain_def i d x (Iarray.Refined.get rain x); item_def rain x))
      (ghost_ (fun w v -> is_rain_mean_def i d w v; rain_mean_def i d w));
    runoff = means i z runoff (pixel_runoff row) ((is_runoff_mean i) row)
      (ghost_ (fun x -> runoff_fits i row x; Fill.every_at (is_pixel_runoff row) runoff x 0 (Iarray.length i.id); is_pixel_runoff_def row x (Iarray.Refined.get runoff x); item_def runoff x))
      (ghost_ (fun w v -> is_runoff_mean_def i row w v; runoff_mean_def i row w)) } in
  ghost_ (is_day_def gives i d v); v

(* {1 All days} *)

let rec (days_stay @ total) (gives : reader @ total stateless) (i : input) (a : day iarray) (n : {n : int | n <= Iarray.length a && are_days gives i a n}) (k : {k : int | n <= k}) (v : day) :
    {u : unit | are_days gives i (Vox_iarray.updated a k v) n} =
  are_days_def gives i a n; are_days_def gives i (Vox_iarray.updated a k v) n;
  if 0 < n then begin Vox_iarray.updated_read a k v (n - 1); days_stay gives i a (n - 1) k v end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

type all_read = { found : day iarray @@ aliased; till : Stream.Place.t }
type all_days = All of all_read | Not of bad_row @@ aliased | Stops of cut @@ aliased

(* Each day is read once, as [p] can be used once, and [p] says that they are read in their order. *)
let rec (read_days @ total) (file : column @ ghost) (i : {i : accepted | same_ids file i (pixels i)}) (z : {z : space | fits i z}) (r : {r : rain_table | is_rain_table i r})
    (next : ((n : Stream.count) -> (p : Stream.Place.t) @ unique -> {t : Stream.taken | Stream.is_part file (Stream.Place.at p) n t.row && Stream.Place.at t.after = Stream.Place.at p + Iarray.length t.row} @ unique) @ total)
    (d : {d : int | 0 <= d && d <= i.days}) (p : {p : Stream.Place.t | Stream.Place.at p = Stream.day_start (pixels i) d && Stream.day_start (pixels i) d <= Iarray.length file} @ unique)
    (a : {a : day Owned_array.t | Iarray.length (Owned_array.contents a) = i.days && are_days ((in_file file) i) i (Owned_array.contents a) d} @ unique) :
    {o : all_days | match o with
      | All a -> Iarray.length a.found = i.days && are_days ((in_file file) i) i a.found i.days && Stream.Place.at a.till = Stream.day_start (pixels i) i.days && Stream.day_start (pixels i) i.days <= Iarray.length file
      | Not b -> is_answer file i (Bad_row b)
      | Stops c -> is_answer file i (Cut_off c)} @ unique =
  if d = i.days then All { found = Owned_array.into_iarray a; till = p }
  else begin
    ghost_ (basics i; pixels_def i; Stream.next_day (pixels i) d);
    let n = Iarray.length i.id in
    match next n p with { Stream.row; after } ->
    ghost_ (Stream.is_part_def file (Stream.day_start n d) n row; Stream.many_def file (Stream.day_start n d) n; Accept.row_accepted_def i row; Stream.is_row_def file n d row; in_file_def file i d row);
    let before = ghost_ (Owned_array.contents (borrow_ a)) in
    if Iarray.length row <> n then begin let c = { at = d; given = ghost_ row; whole = ghost_ before } in ghost_ (is_answer_def file i (Cut_off c)); Stops c end
    else if Accept.row_accepted i row then begin
      let v = day_of (ghost_ ((in_file file) i)) i z r d row in
      ghost_ (let b = Vox_iarray.updated before d v in let gives = (in_file file) i in
        days_stay gives i before d d v; Vox_iarray.updated_length before d v; Vox_iarray.updated_read before d v d; are_days_def gives i b (d + 1));
      read_days file i z r next (d + 1) after (Owned_array.set a d v)
    end else begin let b = { on = d; read = ghost_ row; before = ghost_ before } in ghost_ (is_answer_def file i (Bad_row b)); Not b end
  end
[@@decreases let d : int = d in i.days - d]

(* {2 The ids}  The first row of the file. *)

let (one_id @ total) (file : column) (n : Stream.count) (row : {r : column | Stream.is_part file 0 n r}) (k : {k : int | 0 <= k && k < n}) (v : int) : {u : unit | (Stream.is_id row) k v = (Stream.is_id file) k v} =
  Stream.is_id_def row k v; Stream.is_id_def file k v; Stream.is_part_def file 0 n row; Stream.many_def file 0 n;
  if k < Iarray.length row then begin Fill.every_at ((Stream.is_number file) 0) row k 0 (Iarray.length row); Stream.is_number_def file 0 k (Iarray.Refined.get row k); item_def row k end else ()

let rec (ids_same @ total) (file : column) (n : Stream.count) (row : {r : column | Stream.is_part file 0 n r}) (ids : {a : column | Iarray.length a = n}) (m : {m : int | 0 <= m && m <= n && Fill.every (Stream.is_id row) ids 0 m}) (k : {k : int | 0 <= k && k <= m}) :
    {u : unit | Fill.every (Stream.is_id file) ids k m} =
  Fill.every_def (Stream.is_id file) ids k m;
  if k = m then () else begin
    Fill.every_at (Stream.is_id row) ids k 0 m; Vox_iarray.at_get ids k; let v = Iarray.Refined.get ids k in one_id file n row k v; ids_same file n row ids m (k + 1) end
[@@decreases let k : int = k in m - k]

(* {1 A year} *)

(* A year begins and ends within the days. *)
let rec (year_inside @ total) (i : accepted) (y : {y : int | 0 <= y && y <= years i}) : {u : unit | 0 <= Calendar.year_start i.year y && Calendar.year_start i.year y <= i.days} =
  basics i; Calendar.year_says i.year y;
  if y = years i then () else begin year_inside i (y + 1); Calendar.year_start_def i.year (y + 1) end
[@@decreases let y : int = y in years i - y]

let (year_of @ total) (i : accepted) (z : {z : space | fits i z}) (t : {t : Evaporation.seen_days | Evaporation.knows i t}) (days : {a : day iarray | Iarray.length a = i.days})
    (y : {y : int | 0 <= y && y < years i}) : {r : year | ((is_year i) days) y r} =
  ghost_ (basics i; fits_def i z; Calendar.year_says i.year y; Calendar.year_says i.year (y + 1); Calendar.year_start_def i.year (y + 1); year_inside i (y + 1));
  let from = Calendar.year_start i.year y in let until = Calendar.year_start i.year (y + 1) in
  let p = Fill.tabulate (((is_p i) days) y) i.sheds (fun w ->
    let v = plus_of ((rain_series days) w) (fun d ->
      ghost_ (rain_series_def days w d; Vox_iarray.at_outside days d);
      if 0 <= d && d < Iarray.length days then begin ghost_ (Vox_iarray.at_get days d); get (Iarray.Refined.get days d).rain w end else -1_000_000_000_000) from until in
    ghost_ (is_p_def i days y w v; p_of_def i days y w); v) z.of_sheds in
  let q = Fill.tabulate (((is_q i) days) y) i.sheds (fun w ->
    let v = plus_of ((runoff_series days) w) (fun d ->
      ghost_ (runoff_series_def days w d; Vox_iarray.at_outside days d);
      if 0 <= d && d < Iarray.length days then begin ghost_ (Vox_iarray.at_get days d); get (Iarray.Refined.get days d).runoff w end else -1_000_000_000_000) from until in
    ghost_ (is_q_def i days y w v; q_of_def i days y w); v) z.of_sheds in
  let window = { Evaporation.from; until } in
  let e' = Evaporation.period i t window z.of_sheds z.of_daily z.of_monthly in
  let e = Fill.tabulate ((is_e i) y) i.sheds (fun w ->
    ghost_ (Fill.every_at ((Evaporation.is_et i) window) e' w 0 i.sheds; Evaporation.is_et_def i window w (Iarray.Refined.get e' w); item_def e' w; e_of_def i y w; is_e_def i y w (item e' w)); get e' w) e' in
  let half = { p; q; e; change = z.of_sheds; depth = z.of_sheds } in
  let change = Fill.tabulate (is_change half) i.sheds (fun w ->
    let v = balance (get p w) (get q w) (get e w) in ghost_ (is_change_def half w v); v) z.of_sheds in
  let most = { p; q; e; change; depth = z.of_sheds } in
  let depth = Fill.tabulate ((is_depth i) most) i.sheds (fun w ->
    let v = well_depth i w (get change w) in ghost_ (is_depth_def i most w v); v) z.of_sheds in
  let r = { p; q; e; change; depth } in
  ghost_ (is_year_def i days y r; for_sheds_def i (((is_p i) days) y) p; for_sheds_def i (((is_q i) days) y) q; for_sheds_def i ((is_e i) y) e;
    for_sheds_def i (is_change r) change; for_sheds_def i ((is_depth i) r) depth;
    Fill.every_from (is_change r) change 0 i.sheds (fun w -> Fill.every_at (is_change half) change w 0 i.sheds; is_change_def half w (Iarray.Refined.get change w); is_change_def r w (Iarray.Refined.get change w); Vox_iarray.at_get change w);
    Fill.every_from ((is_depth i) r) depth 0 i.sheds (fun w -> Fill.every_at ((is_depth i) most) depth w 0 i.sheds; is_depth_def i most w (Iarray.Refined.get depth w); is_depth_def i r w (Iarray.Refined.get depth w); Vox_iarray.at_get depth w));
  r

(* {1 All years} *)

(* The first year with too much, and there the first watershed. *)
let (excess @ total) (file : column @ ghost) (i : {i : accepted | same_ids file i (pixels i) && Iarray.length file = Stream.day_start (pixels i) i.days})
    (days : {a : day iarray | Iarray.length a = i.days && are_days ((in_file file) i) i a i.days})
    (all : {a : year iarray | Iarray.length a = years i && Fill.every ((is_year i) days) a 0 (years i) && not (Fill.every (year_allowed i) a 0 (years i))}) :
    {t : too_much | is_answer file i (Too_much t)} =
  let y = Fill.place (year_allowed i) all 0 in
  ghost_ (Vox_iarray.at_get all y; Fill.every_at ((is_year i) days) all y 0 (years i));
  let r = Iarray.Refined.get all y in
  ghost_ (year_allowed_def i y r; is_year_def i days y r; for_sheds_def i (((is_p i) days) y) r.p; for_sheds_def i (((is_q i) days) y) r.q);
  if Fill.every is_allowed r.p 0 i.sheds then begin
    let w = Fill.place is_allowed r.q 0 in
    let t = { y; w; rain = false; of_days = ghost_ days } in
    ghost_ (Fill.every_at is_allowed r.p w 0 i.sheds; Fill.every_at (((is_p i) days) y) r.p w 0 i.sheds; is_p_def i days y w (Iarray.Refined.get r.p w); is_allowed_def w (Iarray.Refined.get r.p w));
    ghost_ (Vox_iarray.at_get r.q w; Fill.every_at (((is_q i) days) y) r.q w 0 i.sheds; is_q_def i days y w (Iarray.Refined.get r.q w); is_allowed_def w (Iarray.Refined.get r.q w); is_answer_def file i (Too_much t));
    t
  end else begin
    let w = Fill.place is_allowed r.p 0 in
    let t = { y; w; rain = true; of_days = ghost_ days } in
    ghost_ (Vox_iarray.at_get r.p w; Fill.every_at (((is_p i) days) y) r.p w 0 i.sheds; is_p_def i days y w (Iarray.Refined.get r.p w); is_allowed_def w (Iarray.Refined.get r.p w); is_answer_def file i (Too_much t));
    t
  end

let (net_row @ total) (i : accepted) (z : {z : space | fits i z}) (all : year iarray) (y : {y : int | 0 <= y && y < nets i}) : {r : column | ((is_net_row i) all) y r} =
  ghost_ (basics i; fits_def i z; nets_def i);
  let r = Fill.tabulate (((is_net i) all) y) i.sheds (fun w ->
    let v = plus_of ((depth_series all) w) (fun k ->
      ghost_ (depth_series_def all w k; Vox_iarray.at_outside all k);
      if 0 <= k && k < Iarray.length all then begin ghost_ (Vox_iarray.at_get all k); get (Iarray.Refined.get all k).depth w end else -1_000_000_000_000) y (y + i.n) in
    ghost_ (is_net_def i all y w v; net_def i all y w); v) z.of_sheds in
  ghost_ (is_net_row_def i all y r; for_sheds_def i (((is_net i) all) y) r); r

let (period_row @ total) (i : accepted) (z : {z : space | fits i z}) (t : {t : Evaporation.seen_days | Evaporation.knows i t}) (k : {k : int | 0 <= k && k < Iarray.length i.first}) : {r : column | (is_period_row i) k r} =
  ghost_ (basics i; fits_def i z; Accept.accepted_def i; Fill.every_at (Accept.period_ok i) i.first k 0 (Iarray.length i.first); Accept.period_ok_def i k (Iarray.Refined.get i.first k); item_def i.first k);
  let window = { Evaporation.from = get i.first k; until = get i.last k } in
  let r = Evaporation.period i t window z.of_sheds z.of_daily z.of_monthly in
  ghost_ (is_period_row_def i k r; for_sheds_def i ((Evaporation.is_et i) window) r); r

let (rain_table @ total) (i : accepted) (z : {z : space | fits i z}) : {r : rain_table | is_rain_table i r} =
  ghost_ (basics i; fits_def i z; hourly_def i; is_rain_table_def i z.of_cells);
  let h = hourly i in
  let r = Rain.rain_of h (ghost_ (fun k c -> rates_fit i k c)) z.of_days z.of_cells in
  ghost_ (is_rain_table_def i r); r

(* What is worked out when all days are read. *)
let (finish @ total) (file : column @ ghost) (i : {i : accepted | same_ids file i (pixels i) && Iarray.length file = Stream.day_start (pixels i) i.days}) (z : {z : space | fits i z}) (rain : {r : rain_table | is_rain_table i r})
    (days : {a : day iarray | Iarray.length a = i.days && are_days ((in_file file) i) i a i.days}) : {a : answer | is_answer file i a} =
  ghost_ (basics i; fits_def i z);
  let t = Evaporation.know i in
  let all = Fill.tabulate ((is_year i) days) (years i) (fun y -> year_of i z t days y) z.of_years in
  if Fill.every (year_allowed i) all 0 (years i) then begin
    let net = Fill.tabulate ((is_net_row i) all) (nets i) (fun y -> net_row i z all y) z.of_nets in
    let periods = Fill.tabulate (is_period_row i) (Iarray.length i.first) (fun k -> period_row i z t k) z.of_periods in
    let f = { rain; days; years = all; net; periods } in
    ghost_ (nets_def i; is_rain_table_def i rain; are_figures_def ((in_file file) i) i f; is_answer_def file i (Figures f));
    Figures f
  end else Too_much (excess file i days all)

(* {1 The whole} *)

let (space @ total) (make : maker) (i : accepted) : {z : space | fits i z} =
  ghost_ (basics i; nets_def i);
  let none = make.ints 0 0 in
  let no_day = { row = ghost_ none; rain = none; runoff = none } in
  let no_year = { p = none; q = none; e = none; change = none; depth = none } in
  let z = { of_days = make.ints i.days 0; of_sheds = make.ints i.sheds 0; of_keys = make.ints (i.sheds + 1) 0; of_daily = make.ints i.daily.size 0; of_monthly = make.ints i.monthly.size 0;
    of_cells = make.rows i.cells none; day_cells = make.ints i.cells 0; of_years = make.years (years i) no_year; of_nets = make.rows (nets i) none; of_periods = make.rows (Iarray.length i.first) none;
    first_days = make.days i.days no_day } in
  ghost_ (fits_def i z); z

(* [next n p] gives the [n] numbers of the file from the place [p] on. That it does so, and that it returns, is what the caller promises. *)
let (run @ total) (file : column @ ghost) (i : input) (make : maker)
    (next : ((n : Stream.count) -> (p : Stream.Place.t) @ unique -> {t : Stream.taken | Stream.is_part file (Stream.Place.at p) n t.row && Stream.Place.at t.after = Stream.Place.at p + Iarray.length t.row} @ unique) @ total)
    (start : {p : Stream.Place.t | Stream.Place.at p = 0} @ unique) : {a : answer | is_answer file i a} =
  if Accept.accepts i then begin
    ghost_ (basics i; pixels_def i);
    let n = Iarray.length i.id in
    match next n start with { Stream.row; after } ->
    ghost_ (Stream.is_part_def file 0 n row; Stream.many_def file 0 n);
    if Fill.every (Stream.is_id row) i.id 0 n then begin
      ghost_ (ids_same file n row i.id n 0; same_ids_def file i n; Stream.next_day n 0; if 0 < n then begin Fill.every_at (Stream.is_id row) i.id (n - 1) 0 n; Stream.is_id_def row (n - 1) (Iarray.Refined.get i.id (n - 1)) end else ());
      let z = space make i in
      let rain = rain_table i z in
      ghost_ (fits_def i z; are_days_def ((in_file file) i) i z.first_days 0);
      match read_days file i z rain next 0 after (Owned_array.of_iarray z.first_days) with
      | All { found = days; till = p } ->
        ghost_ (Stream.next_day n i.days);
        (match next 1 p with { Stream.row; after = _ } ->
          ghost_ (Stream.is_part_def file (Stream.day_start n i.days) 1 row; Stream.many_def file (Stream.day_start n i.days) 1);
          if Iarray.length row = 0 then finish file i z rain days
          else begin let l = { all = ghost_ days } in ghost_ (is_answer_def file i (Goes_on l)); Goes_on l end)
      | Not b -> Bad_row b
      | Stops c -> Cut_off c
    end else begin
      let x = Fill.place (Stream.is_id row) i.id 0 in
      ghost_ (Vox_iarray.at_get i.id x; let v = Iarray.Refined.get i.id x in item_def i.id x; one_id file n row x v; ids_same file n row i.id x 0; same_ids_def file i x; is_answer_def file i (Other_pixels x));
      Other_pixels x end
  end else begin ghost_ (is_answer_def file i Refused); Refused end
