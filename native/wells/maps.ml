(* The order of the pixels and their division into tiles change nothing. *)
open Values
open Exact
open Borrow_iarray
open Rule
open Answer
open Told

(* [o] is the input [i] with another map of pixels. *)
let[@def] other_map (i : input) (o : input) : bool @ ghost = ghost_ (o === { i with id = o.id; cell = o.cell })

(* {1 What does not read the pixels} *)

let (parts_same @ total) (i : input) (o : {o : input | other_map i o}) :
    {u : unit | hourly o === hourly i && years o = years i && o.year = i.year && o.days = i.days && o.daily === i.daily && o.monthly === i.monthly && o.covered === i.covered && o.sheds = i.sheds
      && o.gap = i.gap && o.low = i.low && o.weight = i.weight && o.each = i.each && o.gaps = i.gaps && o.yield === i.yield && o.known === i.known && o.part = i.part && o.n = i.n && nets o = nets i
      && o.first === i.first && o.last === i.last} =
  other_map_def i o; hourly_def i; hourly_def o; years_def i; years_def o; nets_def i; nets_def o

let rec (same_covered @ total) (i : input) (o : {o : input | other_map i o}) (n : int) : {u : unit | covered_to o n = covered_to i n} =
  parts_same i o; covered_to_def i n; covered_to_def o n; if 0 < n then same_covered i o (n - 1) else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let (same_day @ total) (i : input) (o : {o : input | other_map i o}) (s : span) (m : int) (d : int) : {u : unit | daily_day o s d = daily_day i s d && in_month o m d = in_month i m d} =
  parts_same i o; daily_day_def i s d; daily_day_def o s d; in_month_def i m d; in_month_def o m d

let rec (same_counts @ total) (i : input) (o : {o : input | other_map i o}) (s : span) (m : int) (n : int) : {u : unit | daily_days o s n = daily_days i s n && monthly_days o s m n = monthly_days i s m n} =
  daily_days_def i s n; daily_days_def o s n; monthly_days_def i s m n; monthly_days_def o s m n; same_day i o s m (n - 1); if s.from < n then same_counts i o s m (n - 1) else ()
[@@decreases let n : int = n in let f : int = s.from in if f < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int f) else 0Z]

let rec (same_months @ total) (i : input) (o : {o : input | other_map i o}) (s : span) (n : int) : {u : unit | lacks o s n = lacks i s n && monthly_any o s n = monthly_any i s n} =
  parts_same i o; lacks_def i s n; lacks_def o s n; monthly_any_def i s n; monthly_any_def o s n; same_counts i o s (n - 1) s.until; if 0 < n then same_months i o s (n - 1) else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (same_sum @ total) (gap : int) (w : f @ total stateless) (v : f @ total stateless) (w' : f @ total stateless) (v' : f @ total stateless) (n : int)
    (fact : ((k : int) -> {u : unit | w k = w' k && v k = v' k}) @ total) : {u : unit | used w n = used w' n && found w v n = found w' v' n && amount w v n = amount w' v' n && cell_sum gap w v n = cell_sum gap w' v' n} =
  used_def w n; used_def w' n; found_def w v n; found_def w' v' n; amount_def w v n; amount_def w' v' n; cell_sum_def gap w v n; cell_sum_def gap w' v' n;
  if 0 < n then begin fact (n - 1); same_sum gap w v w' v' (n - 1) fact end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let (same_cells @ total) (i : input) (o : {o : input | other_map i o}) (s : span) (c : int) : {u : unit | ((daily_sum o) s) c = ((daily_sum i) s) c && ((monthly_sum o) s) c = ((monthly_sum i) s) c} =
  parts_same i o; daily_sum_def i s c; daily_sum_def o s c; monthly_sum_def i s c; monthly_sum_def o s c;
  same_sum i.gap ((daily_weight o) s) ((daily_value o) c) ((daily_weight i) s) ((daily_value i) c) (Iarray.length i.daily.at) (fun k ->
    daily_weight_def i s k; daily_weight_def o s k; daily_value_def i c k; daily_value_def o c k);
  same_sum i.gap ((monthly_weight o) s) ((monthly_value o) c) ((monthly_weight i) s) ((monthly_value i) c) (Iarray.length i.monthly.at) (fun k ->
    monthly_weight_def i s k; monthly_weight_def o s k; same_counts i o s (item i.monthly.at k) s.until; monthly_value_def i c k; monthly_value_def o c k)

let (same_zone @ total) (i : input) (o : {o : input | other_map i o}) (g : grids) (w : int) (a : f @ total stateless) (b : f @ total stateless) (fact : ((c : int) -> {u : unit | a c = b c}) @ total) :
    {u : unit | over_zone o g w a = over_zone i g w b} =
  parts_same i o; over_zone_def o g w a; over_zone_def i g w b;
  match Vox_iarray.at g.centre w, Vox_iarray.at g.touched w, Vox_iarray.at g.share w with
  | Some centre, Some touched, Some share ->
    Zone_mean.same { Zone_mean.centre; touched; share; by_share = (i.weight = 1) } a b 86_400Z 1_000_000_000Z (fun j -> fact (item centre j)) (fun j -> fact (item touched j))
  | _ -> ()

(* The ET of every period is the same. *)
let (same_et @ total) (i : input) (o : {o : input | other_map i o}) (from : int) (until : int) (w : int) : {u : unit | et o from until w = et i from until w} =
  parts_same i o; et_def i from until w; et_def o from until w; allowed_def i w; allowed_def o w; same_covered i o i.sheds;
  let s = { from; until; use = allowed i w } in
  et_in_def i s w; et_in_def o s w; same_months i o s (12 * years i); same_counts i o s 0 until;
  same_zone i o i.daily w ((daily_sum o) s) ((daily_sum i) s) (fun c -> same_cells i o s c);
  same_zone i o i.monthly w ((monthly_sum o) s) ((monthly_sum i) s) (fun c -> same_cells i o s c)

(* {1 Another order}  Pixel [x] of [o] is pixel [p x] of [i], and pixel [x] of [i] is pixel [q x] of [o]. *)

type order = { p : int iarray; q : int iarray }

let[@def] back_and_forth (r : order) (n : int) (x : int) =
  not (0 <= x && x < n) || (0 <= item r.p x && item r.p x < n && item r.q (item r.p x) = x && 0 <= item r.q x && item r.q x < n && item r.p (item r.q x) = x)

let[@def] same_pixel (i : input) (o : input) (r : order) (x : int) = not (0 <= x && x < pixels i) || (item o.id x = item i.id (item r.p x) && item o.cell x = item i.cell (item r.p x))
let[@def] same_runoff (n : int) (row : column) (row' : column) (r : order) (x : int) = not (0 <= x && x < n) || item row' x = item row (item r.p x)

let (same_means @ total) (i : accepted) (o : {o : input | other_map i o && pixels o = pixels i}) (r : order) (d : int) (row : column) (row' : column) (w : int)
    (orders : ((x : int) -> {u : unit | back_and_forth r (pixels i) x && same_pixel i o r x && same_runoff (pixels i) row row' r x}) @ total) :
    {u : unit | rain_mean o d w = rain_mean i d w && runoff_mean o row' w = runoff_mean i row w} =
  Program.basics i; parts_same i o; rain_mean_def i d w; rain_mean_def o d w; runoff_mean_def i row w; runoff_mean_def o row' w;
  let n = pixels i in
  let (there @ total) (x : {x : int | 0 <= x && x < n}) : {u : unit | 0 <= item r.p x && item r.p x < n && item r.q (item r.p x) = x} = orders x; back_and_forth_def r n x in
  let (back @ total) (x : {x : int | 0 <= x && x < n}) : {u : unit | 0 <= item r.q x && item r.q x < n && item r.p (item r.q x) = x} = orders x; back_and_forth_def r n x in
  Lines_laws.reordered (item i.id) ((pixel_rain i) d) (item o.id) ((pixel_rain o) d) (item r.p) (item r.q) (w + 1) n
    (fun x -> orders x; same_pixel_def i o r x; pixel_rain_def i d (item r.p x); pixel_rain_def o d x) (fun x -> there x) (fun x -> back x);
  Lines_laws.reordered (item i.id) (pixel_runoff row) (item o.id) (pixel_runoff row') (item r.p) (item r.q) (w + 1) n
    (fun x -> orders x; same_pixel_def i o r x; same_runoff_def n row row' r x; pixel_runoff_def row (item r.p x); pixel_runoff_def row' x) (fun x -> there x) (fun x -> back x)

(* {2 All figures}  The runoff of the two answers was read in the two orders too. *)

let[@def] in_order (i : input) (o : input) (r : order) (f : figures) (g : figures) (d : int) (x : int) : bool @ ghost = ghost_ (
  back_and_forth r (pixels i) x && same_pixel i o r x
  && (match Vox_iarray.at f.days d, Vox_iarray.at g.days d with Some a, Some b -> same_runoff (pixels i) a.row b.row r x | _ -> true))

let (days_same @ total) (gives : reader @ total stateless) (gives' : reader @ total stateless) (i : accepted) (o : {o : accepted | other_map i o && pixels o = pixels i}) (r : order)
    (f : {f : figures | are_figures gives i f}) (g : {g : figures | are_figures gives' o g}) (orders : ((d : int) -> (x : int) -> {u : unit | in_order i o r f g d x}) @ total) (w : {w : int | 0 <= w && w < i.sheds}) (d : int) :
    {u : unit | ((rain_series g.days) w) d = ((rain_series f.days) w) d && ((runoff_series g.days) w) d = ((runoff_series f.days) w) d} =
  parts_same i o; rain_series_def f.days w d; rain_series_def g.days w d; runoff_series_def f.days w d; runoff_series_def g.days w d;
  are_figures_def gives i f; are_figures_def gives' o g; Vox_iarray.at_outside f.days d; Vox_iarray.at_outside g.days d;
  if 0 <= d && d < i.days then begin
    let u = ghost_ (let a = day_at gives i f.days i.days d in let b = day_at gives' o g.days o.days d in is_day_def gives i d a; is_day_def gives' o d b;
      for_shed i ((is_rain_mean i) d) a.rain w; for_shed o ((is_rain_mean o) d) b.rain w; is_rain_mean_def i d w (item a.rain w); is_rain_mean_def o d w (item b.rain w);
      for_shed i ((is_runoff_mean i) a.row) a.runoff w; for_shed o ((is_runoff_mean o) b.row) b.runoff w; is_runoff_mean_def i a.row w (item a.runoff w); is_runoff_mean_def o b.row w (item b.runoff w);
      same_means i o r d a.row b.row w (fun x -> orders d x; in_order_def i o r f g d x)) in
    let _ = u in () end else ()

(* The numbers of the watershed [w] in year [y]. *)
let[@def] year_same (a : year option) (b : year option) (w : int) =
  match a, b with
  | Some a, Some b -> item a.p w = item b.p w && item a.q w = item b.q w && item a.e w = item b.e w && item a.change w = item b.change w && item a.depth w = item b.depth w
  | _ -> false

let (years_same @ total) (gives : reader @ total stateless) (gives' : reader @ total stateless) (i : accepted) (o : {o : accepted | other_map i o && pixels o = pixels i}) (r : order)
    (f : {f : figures | are_figures gives i f}) (g : {g : figures | are_figures gives' o g}) (orders : ((d : int) -> (x : int) -> {u : unit | in_order i o r f g d x}) @ total) (w : {w : int | 0 <= w && w < i.sheds})
    (y : {y : int | 0 <= y && y < years i}) : {u : unit | year_same (Vox_iarray.at f.years y) (Vox_iarray.at g.years y) w} =
  parts_same i o;
  let a = year_at gives i f y in let b = year_at gives' o g y in
  year_same_def (Some a) (Some b) w; is_year_def i f.days y a; is_year_def o g.days y b;
  let from = Calendar.year_start i.year y in let until = Calendar.year_start i.year (y + 1) in
  for_shed i (((is_p i) f.days) y) a.p w; is_p_def i f.days y w (item a.p w); p_of_def i f.days y w; for_shed o (((is_p o) g.days) y) b.p w; is_p_def o g.days y w (item b.p w); p_of_def o g.days y w;
  for_shed i (((is_q i) f.days) y) a.q w; is_q_def i f.days y w (item a.q w); q_of_def i f.days y w; for_shed o (((is_q o) g.days) y) b.q w; is_q_def o g.days y w (item b.q w); q_of_def o g.days y w;
  same_plus ((rain_series g.days) w) ((rain_series f.days) w) from until (fun d -> days_same gives gives' i o r f g orders w d);
  same_plus ((runoff_series g.days) w) ((runoff_series f.days) w) from until (fun d -> days_same gives gives' i o r f g orders w d);
  for_shed i ((is_e i) y) a.e w; is_e_def i y w (item a.e w); e_of_def i y w; for_shed o ((is_e o) y) b.e w; is_e_def o y w (item b.e w); e_of_def o y w; same_et i o from until w;
  for_shed i (is_change a) a.change w; is_change_def a w (item a.change w); for_shed o (is_change b) b.change w; is_change_def b w (item b.change w);
  for_shed i ((is_depth i) a) a.depth w; is_depth_def i a w (item a.depth w); for_shed o ((is_depth o) b) b.depth w; is_depth_def o b w (item b.depth w);
  well_depth_def i w (item a.change w); well_depth_def o w (item b.change w)

let (nets_same @ total) (gives : reader @ total stateless) (gives' : reader @ total stateless) (i : accepted) (o : {o : accepted | other_map i o && pixels o = pixels i}) (r : order)
    (f : {f : figures | are_figures gives i f}) (g : {g : figures | are_figures gives' o g}) (orders : ((d : int) -> (x : int) -> {u : unit | in_order i o r f g d x}) @ total) (w : {w : int | 0 <= w && w < i.sheds})
    (y : {y : int | 0 <= y && y < nets i}) : {u : unit | look g.net y w = look f.net y w} =
  parts_same i o; Program.basics i; are_figures_def gives i f; are_figures_def gives' o g; look_def f.net y w; look_def g.net y w; nets_def i;
  Fill.every_at ((is_net_row i) f.years) f.net y 0 (nets i); Vox_iarray.at_get f.net y; Fill.every_at ((is_net_row o) g.years) g.net y 0 (nets o); Vox_iarray.at_get g.net y;
  let a = Iarray.Refined.get f.net y in let b = Iarray.Refined.get g.net y in
  is_net_row_def i f.years y a; for_shed i (((is_net i) f.years) y) a w; is_net_def i f.years y w (item a w); net_def i f.years y w;
  is_net_row_def o g.years y b; for_shed o (((is_net o) g.years) y) b w; is_net_def o g.years y w (item b w); net_def o g.years y w;
  same_plus ((depth_series g.years) w) ((depth_series f.years) w) y (y + i.n) (fun k ->
    depth_series_def f.years w k; depth_series_def g.years w k; Vox_iarray.at_outside f.years k; Vox_iarray.at_outside g.years k;
    if k < years i then begin
      years_same gives gives' i o r f g orders w k; let a = year_at gives i f k in let b = year_at gives' o g k in year_same_def (Some a) (Some b) w end else ())

(* {1 Tiles}  The map [i] is cut into the maps [a] and [b], of which the pixels of [a] come first, and
   any other cut leads to this one by another order. The sums and counts of the tiles are added. *)

let[@def] cut (i : input) (a : input) (b : input) (row : column) (row_a : column) (row_b : column) (x : int) =
  let n = pixels a in
  pixels i = n + pixels b
  && (not (0 <= x && x < n) || (item i.id x = item a.id x && item i.cell x = item a.cell x && item row x = item row_a x))
  && (not (0 <= x && x < pixels b) || (item i.id (n + x) = item b.id x && item i.cell (n + x) = item b.cell x && item row (n + x) = item row_b x))

(* A mean from the sums and counts of two tiles. *)
let[@def] joined (key : f @ total stateless) (v : f @ total stateless) (n : int) (key' : f @ total stateless) (v' : f @ total stateless) (n' : int) (k : int) (mean : int) =
  let count = Lines.number key v k n + Lines.number key' v' k n' in let sum = Bigint.add (Lines.total key v k n) (Lines.total key' v' k n') in
  if count = 0 then mean = -1_000_000_000_000 else present mean && Say.rounded mean sum (Bigint.of_int count)

let (tiles_told @ total) (gives : reader @ total stateless) (i : accepted) (f : {f : figures | are_figures gives i f}) (a : {a : input | other_map i a && pixels a <= 100_000_000_000}) (b : {b : input | other_map i b && pixels b <= 100_000_000_000})
    (d : {d : int | 0 <= d && d < i.days}) (row_a : column) (row_b : column) (v : {v : day | Vox_iarray.at f.days d === Some v} @ ghost)
    (cuts : ((x : int) -> {u : unit | cut i a b v.row row_a row_b x}) @ total ghost) (w : {w : int | 0 <= w && w < i.sheds}) :
    {u : unit | joined (item a.id) ((pixel_rain a) d) (pixels a) (item b.id) ((pixel_rain b) d) (pixels b) (w + 1) (item v.rain w)
      && joined (item a.id) (pixel_runoff row_a) (pixels a) (item b.id) (pixel_runoff row_b) (pixels b) (w + 1) (item v.runoff w)} =
  ghost_ (
    parts_same i a; parts_same i b; cuts 0; cut_def i a b v.row row_a row_b 0;
    let na = pixels a in let nb = pixels b in let n = pixels i in let k = w + 1 in let row = v.row in
    pixels_def a; pixels_def b;
    joined_def (item a.id) ((pixel_rain a) d) na (item b.id) ((pixel_rain b) d) nb k (item v.rain w); joined_def (item a.id) (pixel_runoff row_a) na (item b.id) (pixel_runoff row_b) nb k (item v.runoff w);
    Lines_laws.joined (item i.id) ((pixel_rain i) d) (item a.id) ((pixel_rain a) d) (item b.id) ((pixel_rain b) d) k na nb
      (fun x -> cuts x; cut_def i a b row row_a row_b x; pixel_rain_def i d x; pixel_rain_def a d x) (fun x -> cuts x; cut_def i a b row row_a row_b x; pixel_rain_def i d (na + x); pixel_rain_def b d x);
    Lines_laws.joined (item i.id) (pixel_runoff row) (item a.id) (pixel_runoff row_a) (item b.id) (pixel_runoff row_b) k na nb
      (fun x -> cuts x; cut_def i a b row row_a row_b x; pixel_runoff_def row x; pixel_runoff_def row_a x) (fun x -> cuts x; cut_def i a b row row_a row_b x; pixel_runoff_def row (na + x); pixel_runoff_def row_b x);
    let x = if Lines.number (item i.id) ((pixel_rain i) d) k n = 0 then 0 else Lines_laws.one_of (item i.id) ((pixel_rain i) d) k n in
    let y = if Lines.number (item i.id) (pixel_runoff row) k n = 0 then 0 else Lines_laws.one_of (item i.id) (pixel_runoff row) k n in
    let first = day_told gives i f d w x in let second = day_told gives i f d w y in
    let _ : {u : unit | first === v && second === v} = () in
    Front.from_front (item i.id) ((pixel_rain i) d) k n; Front.from_front (item i.id) (pixel_runoff row) k n;
    mean_says_def (item i.id) ((pixel_rain i) d) k n (item v.rain w) x; mean_says_def (item i.id) (pixel_runoff row) k n (item v.runoff w) y)
