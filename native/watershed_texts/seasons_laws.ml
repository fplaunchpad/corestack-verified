(* Section 17, entry 308: the answer of seasons_spec.ml is right by seasons_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Seasons_spec
open Plain
open Grid_plain
open Seasons_plain
open Place_laws
open Rows_laws
open Grid_laws

(* {1 The years of a watershed} *)

let (seven @ total) (l : word list) (p : t) (c : {c : cell list | stand l p c}) :
    {u : unit | match c with
      | m :: s :: a :: b :: k :: r :: z :: rest -> is_at l p m && is_at l (p + 2Z) s && is_at l (p + 4Z) a && is_at l (p + 6Z) b && is_at l (p + 8Z) k && is_at l (p + 10Z) r && is_at l (p + 12Z) z && stand l (p + 14Z) rest && count c = 7Z + count rest && 0Z <= count rest
      | _ -> 0Z <= count c && count c < 7Z} =
  stand_def l p c; count_def c;
  match c with [] -> () | _ :: c -> stand_def l (p + 2Z) c; count_def c; (match c with [] -> () | _ :: c -> stand_def l (p + 4Z) c; count_def c; (match c with [] -> () | _ :: c -> stand_def l (p + 6Z) c; count_def c;
    (match c with [] -> () | _ :: c -> stand_def l (p + 8Z) c; count_def c; (match c with [] -> () | _ :: c -> stand_def l (p + 10Z) c; count_def c; (match c with [] -> () | _ :: c -> stand_def l (p + 12Z) c; count_def c;
      (match c with [] -> () | _ :: c -> count_up c))))))
let (change_is @ total) (l : word list) (p : t) (k : {k : cell | is_at l (p + 8Z) k}) (r : {r : cell | is_at l (p + 10Z) r}) (z : {z : cell | is_at l (p + 12Z) z}) :
    {u : unit | let y = season_at l p in let c = change_of k r z in c.why = y.no_change && (c.why <> 0Z || num c = y.change)} =
  season_at_def l p; change_of_def k r z; num_is l (p + 8Z) k; num_is l (p + 10Z) r; num_is l (p + 12Z) z; let one = known 1Z in known_def 1Z; num_def one;
  let e0 = { x = k; y = one } in let e1 = { x = r; y = one } in let e2 = { x = z; y = one } in single_def [ k; r; z ]; single_def [ r; z ]; single_def [ z ]; single_def []; let l2 = [ e2 ] in let l1 = e1 :: l2 in let l0 = e0 :: l1 in
  gap_of_def e0; gap_of_def e1; gap_of_def e2; total_of_def 0Z l0; why_pairs_def 0Z l0; first_gap_of_def l0; first_gap_of_def l1; first_gap_of_def l2; first_gap_of_def []; product_sum_def l0; product_sum_def l1; product_sum_def l2; product_sum_def [];
  answered_def (why_pairs 0Z l0) true (product_sum l0) 1Z; let t_ = total_of 0Z l0 in as_cell_def t_; over_def t_.lack t_.top; missing_def t_.lack; known_def t_.top; num_def (as_cell t_);
  or_else_def (why l (p + 10Z)) (why l (p + 12Z)); or_else_def (why l (p + 8Z)) (or_else (why l (p + 10Z)) (why l (p + 12Z)))

type both = { water : Drought_spec.year list; level : Drought_spec.year list }
let[@def transparent] of_season (l : word list) (g : t) (c : cell list) : both =
  { water = Drought_spec.group (number_at l 4Z) (number_at l 5Z) g (rain_years c); level = Drought_spec.group (number_at l 4Z) (number_at l 5Z) g (change_years c) }
let (group_is @ total) (l : word list) (p : t) (m : {m : cell | is_at l p m}) (s : {s : cell | is_at l (p + 2Z) s}) : {u : unit | Drought_spec.group_of (number_at l 4Z) (number_at l 5Z) m s = (season_at l p).group} =
  num_is l p m; num_is l (p + 2Z) s; Drought_spec.group_of_def (number_at l 4Z) (number_at l 5Z) m s; season_at_def l p; is_dry_def l p; or_else_def (why l p) (why l (p + 2Z));
  satisfies_def 5Z (number_at l p + number_at l (p + 2Z)) (number_at l 4Z); satisfies_def 3Z (number_at l p + number_at l (p + 2Z)) (number_at l 4Z)

(* What section 9 works out over a group is what the seasons say. *)
let rec (sums_of_group @ total) (l : word list) (g : t) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = 7Z * n}) :
    {u : unit | let q = of_season l g c in let y = seasons_from l p n in
      Drought_spec.years q.water = in_group g y && 0Z <= in_group g y && (in_group g y = 0Z) === (q.water === []) && (in_group g y = 0Z) === (q.level === []) && Drought_spec.missing_weeks (rain_years c) = first_no_weeks y
      && Drought_spec.used 1Z q.water = counting 1Z g y && Drought_spec.used 1Z q.level = counting 2Z g y && Drought_spec.used 3Z q.water = counting 3Z g y
      && Drought_spec.first_gap 1Z q.water = first_lacking 1Z g y && Drought_spec.first_gap 1Z q.level = first_lacking 2Z g y && Drought_spec.first_gap 3Z q.water = first_lacking 3Z g y
      && Drought_spec.sum_a 1Z q.water = rain_total 1Z g y && Drought_spec.sum_a 1Z q.level = change_total g y && Drought_spec.sum_a 3Z q.water = rain_total 3Z g y && Drought_spec.sum_b 3Z q.water = runoff_total g y
      && 0Z <= counting 1Z g y && 0Z <= counting 2Z g y && 0Z <= counting 3Z g y
      && (first_lacking 1Z g y <> 0Z || counting 1Z g y = in_group g y) && (first_lacking 2Z g y <> 0Z || counting 2Z g y = in_group g y) && (first_lacking 3Z g y <> 0Z || counting 3Z g y = in_group g y)} =
  seven l p c; let weeks = number_at l 4Z in let edge = number_at l 5Z in let a = rain_years c in let b = change_years c in rain_years_def c; change_years_def c; Drought_spec.group_def weeks edge g a; Drought_spec.group_def weeks edge g b;
  Drought_spec.missing_weeks_def a; let q = of_season l g c in let y = seasons_from l p n in seasons_from_def l p n; in_group_def g y; first_no_weeks_def y; counting_def 1Z g y; counting_def 2Z g y; counting_def 3Z g y;
  first_lacking_def 1Z g y; first_lacking_def 2Z g y; first_lacking_def 3Z g y; rain_total_def 1Z g y; rain_total_def 3Z g y; runoff_total_def g y; change_total_def g y; flag_def true; flag_def false; one_if_def true; one_if_def false;
  Drought_spec.years_def q.water; Drought_spec.used_def 1Z q.water; Drought_spec.used_def 1Z q.level; Drought_spec.used_def 3Z q.water; Drought_spec.first_gap_def 1Z q.water; Drought_spec.first_gap_def 1Z q.level; Drought_spec.first_gap_def 3Z q.water;
  Drought_spec.sum_a_def 1Z q.water; Drought_spec.sum_a_def 1Z q.level; Drought_spec.sum_a_def 3Z q.water; Drought_spec.sum_b_def 3Z q.water;
  match c with
  | m :: s :: r :: f :: k :: b :: z :: rest ->
    let h = season_at l p in let more = seasons_from l (p + 14Z) (n - 1Z) in group_is l p m s; change_is l p k b z; num_is l p m; num_is l (p + 2Z) s; num_is l (p + 4Z) r; num_is l (p + 6Z) f; season_at_def l p;
    let u = { Drought_spec.a = r; b = f } in let d = change_of k b z in let v = { Drought_spec.a = d; b = d } in Drought_spec.gap_in_def 1Z u; Drought_spec.gap_in_def 3Z u; Drought_spec.gap_in_def 1Z v;
    lacking_def 1Z h; lacking_def 2Z h; lacking_def 3Z h; counts_for_def 1Z g h; counts_for_def 2Z g h; counts_for_def 3Z g h; or_else_def h.no_rain h.no_runoff; or_else_def (why l p) (why l (p + 2Z)); or_else_def h.no_weeks (first_no_weeks more);
    or_else_def (if h.group = g then lacking 1Z h else 0Z) (first_lacking 1Z g more); or_else_def (if h.group = g then lacking 2Z h else 0Z) (first_lacking 2Z g more); or_else_def (if h.group = g then lacking 3Z h else 0Z) (first_lacking 3Z g more);
    sums_of_group l g (p + 14Z) (n - 1Z) rest
  | _ -> ()
[@@decreases n]
let (wet_is @ total) (l : word list) (g : t) (p : t) (m : {m : cell | is_at l p m}) (s : {s : cell | is_at l (p + 2Z) s}) (r : {r : cell | is_at l (p + 4Z) r}) (f : {f : cell | is_at l (p + 6Z) f}) :
    {u : unit | let h = season_at l p in let y = { Drought_spec.a = r; b = f } in is_wet g h === (Drought_spec.group_of (number_at l 4Z) (number_at l 5Z) m s = g && Drought_spec.gap_in 3Z y = 0Z && 0Z < num r)
      && (not (is_wet g h) || (num r = h.rain && num f = h.runoff && 1Z <= h.rain))} =
  let h = season_at l p in group_is l p m s; num_is l (p + 4Z) r; num_is l (p + 6Z) f; season_at_def l p; let u = { Drought_spec.a = r; b = f } in Drought_spec.gap_in_def 3Z u; lacking_def 3Z h; counts_for_def 3Z g h; is_wet_def g h; or_else_def h.no_rain h.no_runoff
(* A wet year in front of others: [d] is the divisor of these, [u] their sum over it and [n] their number. *)
let (one_wet @ total) (g : t) (k : t) (h : {h : season | is_wet g h && 1Z <= h.rain}) (more : season list) (u : {u : t | runoff_parts g ((k * h.rain) * all_rain g more) more = (k * h.rain) * u}) :
    {w : unit | let y = h :: more in wet_years g y = wet_years g more + 1Z && all_rain g y = h.rain * all_rain g more && runoff_parts g (k * all_rain g y) y = k * (h.runoff * all_rain g more + h.rain * u)} =
  let y = h :: more in let d = all_rain g more in let x = h.rain in wet_years_def g y; all_rain_def g y; flag_def true; gather k x h.runoff d u; split_off k x d; runoff_parts_def g (k * (x * d)) y
let (none_wet @ total) (g : t) (k : t) (h : {h : season | not (is_wet g h)}) (more : season list) :
    {w : unit | let y = h :: more in wet_years g y = wet_years g more && all_rain g y = all_rain g more && runoff_parts g (k * all_rain g y) y = runoff_parts g (k * all_rain g more) more} =
  let y = h :: more in wet_years_def g y; all_rain_def g y; flag_def false; runoff_parts_def g (k * all_rain g more) y
let rec (parts_of_group @ total) (l : word list) (g : t) (k : t) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = 7Z * n}) :
    {u : unit | let r = Drought_spec.ratios (of_season l g c).water in let y = seasons_from l p n in r.Drought_spec.n = wet_years g y && 0Z <= wet_years g y && r.Drought_spec.down = all_rain g y && 1Z <= all_rain g y && runoff_parts g (k * all_rain g y) y = k * r.Drought_spec.up} =
  seven l p c; let weeks = number_at l 4Z in let edge = number_at l 5Z in let a = rain_years c in rain_years_def c; Drought_spec.group_def weeks edge g a; let q = (of_season l g c).water in Drought_spec.ratios_def q;
  seasons_from_def l p n;
  match c with
  | m :: s :: r :: f :: _ :: _ :: _ :: rest ->
    let h = season_at l p in let more = seasons_from l (p + 14Z) (n - 1Z) in wet_is l g p m s r f; let t_ = Drought_spec.ratios (of_season l g rest).water in
    if is_wet g h then begin
      let x = h.rain in parts_of_group l g (k * x) (p + 14Z) (n - 1Z) rest; one_wet g k h more t_.Drought_spec.up; let _ : {u : unit | 1Z <= x * all_rain g more} = () in () end
    else begin parts_of_group l g k (p + 14Z) (n - 1Z) rest; none_wet g k h more end
  | _ -> wet_years_def g []; all_rain_def g []; runoff_parts_def g (k * 1Z) []
[@@decreases n]

(* {1 The figures} *)

let (with_put @ total) (f : cell) (k : t) (r : t option list) (i : item) (items : {items : item list | is_written (put f (Some k :: r)) (i :: Number k :: items)}) : {u : unit | is_written (Drought_spec.put_with f k r) (i :: Number k :: items)} =
  Drought_spec.put_with_def f k r
let (reason_is @ total) (gaps : {g : t | 0Z <= g && g <= 1Z}) (what : t) (g : t) (set : t) (years : season list)
    (l : {l : Drought_spec.year list | (l === []) === (in_group g years = 0Z) && 0Z <= counting what g years && Drought_spec.used set l = counting what g years && Drought_spec.first_gap set l = first_lacking what g years}) :
    {u : unit | Drought_spec.group_reason gaps (first_no_weeks years) set l = reason_for gaps what g years} =
  Drought_spec.group_reason_def gaps (first_no_weeks years) set l; reason_for_def gaps what g years; Drought_spec.used_def set l; Drought_spec.first_gap_def set l
let[@def] season_line (l : word list) : bool @ ghost = ghost_ (1Z <= number_at l 3Z && 0Z <= number_at l 6Z && number_at l 6Z <= 1Z)
let (season_put @ total) (l : {l : word list | season_line l}) (g : t) (p : t) (c : {c : cell list | stand l p c && count c = 7Z * number_at l 3Z}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put_season (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) g c r) (season_items l g (own_seasons l p) items)} =
  season_line_def l; let gaps = number_at l 6Z in let ratio = number_at l 7Z in put_season_def (number_at l 4Z) (number_at l 5Z) gaps ratio g c r; own_seasons_def l p; let y = own_seasons l p in let n = number_at l 3Z in season_items_def l g y items;
  sums_of_group l g p n c; parts_of_group l g 1Z p n c; let q = of_season l g c in let first = first_no_weeks y in let f = Drought_spec.figures_of gaps first ratio q.water in let h = Drought_spec.figures_of gaps first ratio q.level in
  Drought_spec.figures_of_def gaps first ratio q.water; Drought_spec.figures_of_def gaps first ratio q.level; reason_is gaps 1Z g 1Z y q.water; reason_is gaps 2Z g 1Z y q.level; reason_is gaps 3Z g 3Z y q.water;
  let r1 = reason_for gaps 1Z g y in let r2 = reason_for gaps 2Z g y in let r3 = reason_for gaps 3Z g y in reason_for_def gaps 1Z g y; reason_for_def gaps 2Z g y; reason_for_def gaps 3Z g y;
  let k1 = counting 1Z g y in let k2 = counting 2Z g y in let k3 = counting 3Z g y in
  let part = f.Drought_spec.part in let water = rain_total 3Z g y in let wet = wet_years g y in let all = all_rain g y in let up = runoff_parts g all y in runoff_item_def gaps ratio g y;
  Drought_spec.with_answer_def r3 (0Z < water) (nearest (1_000_000Z * runoff_total g y) water); Drought_spec.with_answer_def r3 (0Z < wet) (nearest (1_000_000Z * up) (wet * all));
  let s1 = or_else r3 (no_answer_if (water <= 0Z)) in or_else_def r3 (no_answer_if (water <= 0Z)); no_answer_if_def (water <= 0Z); let s2 = or_else r3 (no_answer_if (wet = 0Z)) in or_else_def r3 (no_answer_if (wet = 0Z)); no_answer_if_def (wet = 0Z);
  number_put k3 r items; let v4 = Some k3 :: r in let i4 = Number k3 :: items in
  (if ratio = 0Z then cell_put s1 (1_000_000Z * runoff_total g y) water part v4 i4 else begin let _ : {u : unit | wet = 0Z || 0Z < wet * all} = () in cell_put s2 (1_000_000Z * up) (wet * all) part v4 i4 end);
  let i3 = runoff_item gaps ratio g y :: i4 in let v3 = Drought_spec.put_with part k3 r in with_put part k3 r (runoff_item gaps ratio g y) items;
  let total = change_total g y in Drought_spec.sign_def total; direction_def total; let sign = h.Drought_spec.sign_a in number_put k2 v3 i3; whole_put r2 (direction total) sign (Some k2 :: v3) (Number k2 :: i3);
  let v2 = Drought_spec.put_with sign k2 v3 in let i2 = Figure (r2, direction total, 1Z) :: Number k2 :: i3 in with_put sign k2 v3 (Figure (r2, direction total, 1Z)) i3;
  let mean = h.Drought_spec.mean_a in number_put k2 v2 i2; cell_put r2 total k2 mean (Some k2 :: v2) (Number k2 :: i2); let v1 = Drought_spec.put_with mean k2 v2 in let i1 = Figure (r2, total, k2) :: Number k2 :: i2 in with_put mean k2 v2 (Figure (r2, total, k2)) i2;
  let rain = f.Drought_spec.mean_a in let sum = rain_total 1Z g y in number_put k1 v1 i1; cell_put r1 sum k1 rain (Some k1 :: v1) (Number k1 :: i1); with_put rain k1 v1 (Figure (r1, sum, k1)) i1;
  number_put (in_group g y) (Drought_spec.put_with rain k1 v1) (Figure (r1, sum, k1) :: Number k1 :: i1)

let[@def transparent] seasons_here (l : word list) (n : t) (c : cell list) (r : t option list) : t option list = put_seasons (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (7Z * number_at l 3Z) n c r
let rec (seasons_are @ total) (l : {l : word list | season_line l}) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = (7Z * number_at l 3Z) * n}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (seasons_here l n c r) (all_seasons l p n items)} =
  let size = 7Z * number_at l 3Z in put_seasons_def (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) size n c r; all_seasons_def l p n items; watershed_size_def l 0Z 7Z; season_line_def l;
  if n = 0Z then () else begin
    one_less size n; not_less size (n - 1Z); parted l p c size; let own = first_cells size c in let later = cells_behind size c in let p' = p + 2Z * size in seasons_are l p' (n - 1Z) later r items;
    let more = seasons_here l (n - 1Z) later r in let items' = all_seasons l p' (n - 1Z) items in season_put l 1Z p own more items';
    season_put l 0Z p own (put_season (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) 1Z own more) (season_items l 1Z (own_seasons l p) items') end
[@@decreases n]
let rec (ungrouped_are @ total) (l : {l : word list | season_line l}) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = (7Z * number_at l 3Z) * n}) :
    {u : unit | is_written (put_ungrouped (number_at l 4Z) (number_at l 5Z) (7Z * number_at l 3Z) n c) (ungrouped l p n)} =
  let size = 7Z * number_at l 3Z in put_ungrouped_def (number_at l 4Z) (number_at l 5Z) size n c; ungrouped_def l p n; watershed_size_def l 0Z 7Z; season_line_def l; is_written_def [] [];
  if n = 0Z then () else begin
    one_less size n; not_less size (n - 1Z); parted l p c size; let own = first_cells size c in let later = cells_behind size c in let p' = p + 2Z * size in ungrouped_are l p' (n - 1Z) later; own_seasons_def l p; sums_of_group l 2Z p (number_at l 3Z) own;
    number_put (in_group 2Z (own_seasons l p)) (put_ungrouped (number_at l 4Z) (number_at l 5Z) size (n - 1Z) later) (ungrouped l p' (n - 1Z)) end
[@@decreases n]

(* {1 The question} *)

let (two_ranges @ total) (l : word list) (p : t) (m : cell) (s : cell) (c : {c : cell list | c === [ m; s ] && reads l p c}) (low : t) (high : t) : {u : unit | are_cells low high c === not (some_bad l p (p + 4Z) low high) && (not (are_cells low high c) || (is_at l p m && is_at l (p + 2Z) s))} =
  reads_def l p c; reads_def l (p + 2Z) [ s ]; is_read_def l p m; is_read_def l (p + 2Z) s; cell_is l p low high; cell_is l (p + 2Z) low high; are_cells_def low high c; are_cells_def low high [ s ]; are_cells_def low high [];
  some_bad_def l p (p + 4Z) low high; some_bad_def l (p + 2Z) (p + 4Z) low high; some_bad_def l (p + 4Z) (p + 4Z) low high
let (five_ranges @ total) (l : word list) (p : t) (a : cell) (b : cell) (k : cell) (r : cell) (z : cell) (c : {c : cell list | c === [ a; b; k; r; z ] && reads l p c}) (low : t) (high : t) :
    {u : unit | are_cells low high c === not (some_bad l p (p + 10Z) low high) && (not (are_cells low high c) || (is_at l p a && is_at l (p + 2Z) b && is_at l (p + 4Z) k && is_at l (p + 6Z) r && is_at l (p + 8Z) z))} =
  let c1 = [ b; k; r; z ] in let c2 = [ k; r; z ] in let c3 = [ r; z ] in let c4 = [ z ] in let stop = p + 10Z in
  reads_def l p c; reads_def l (p + 2Z) c1; reads_def l (p + 4Z) c2; reads_def l (p + 6Z) c3; reads_def l (p + 8Z) c4; is_read_def l p a; is_read_def l (p + 2Z) b; is_read_def l (p + 4Z) k; is_read_def l (p + 6Z) r; is_read_def l (p + 8Z) z;
  cell_is l p low high; cell_is l (p + 2Z) low high; cell_is l (p + 4Z) low high; cell_is l (p + 6Z) low high; cell_is l (p + 8Z) low high;
  are_cells_def low high c; are_cells_def low high c1; are_cells_def low high c2; are_cells_def low high c3; are_cells_def low high c4; are_cells_def low high [];
  some_bad_def l p stop low high; some_bad_def l (p + 2Z) stop low high; some_bad_def l (p + 4Z) stop low high; some_bad_def l (p + 6Z) stop low high; some_bad_def l (p + 8Z) stop low high; some_bad_def l stop stop low high
let rec (seasons_checked @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | reads l p c && count c = 7Z * n}) :
    {u : unit | are_seasons c === not (seasons_range l p (p + 14Z * n)) && (not (are_seasons c) || stand l p c)} =
  are_seasons_def c; seasons_range_def l p (p + 14Z * n); bad_season_def l p; reads_def l p c; count_def c; stand_def l p c;
  match c with [] -> () | m :: c1 -> reads_def l (p + 2Z) c1; count_def c1; stand_def l (p + 2Z) c1; (match c1 with [] -> () | s :: c2 -> reads_def l (p + 4Z) c2; count_def c2; stand_def l (p + 4Z) c2; (match c2 with [] -> () | a :: c3 -> reads_def l (p + 6Z) c3; count_def c3; stand_def l (p + 6Z) c3;
    (match c3 with [] -> () | b :: c4 -> reads_def l (p + 8Z) c4; count_def c4; stand_def l (p + 8Z) c4; (match c4 with [] -> () | k :: c5 -> reads_def l (p + 10Z) c5; count_def c5; stand_def l (p + 10Z) c5; (match c5 with [] -> () | r :: c6 -> reads_def l (p + 12Z) c6; count_def c6; stand_def l (p + 12Z) c6;
      (match c6 with [] -> count_def [] | z :: rest -> count_up rest;
        let two = [ m; s ] in let five = [ a; b; k; r; z ] in reads_def l p two; reads_def l (p + 2Z) [ s ]; reads_def l (p + 4Z) []; reads_def l (p + 4Z) five; reads_def l (p + 6Z) [ b; k; r; z ]; reads_def l (p + 8Z) [ k; r; z ]; reads_def l (p + 10Z) [ r; z ]; reads_def l (p + 12Z) [ z ];
        reads_def l (p + 14Z) []; two_ranges l p m s two 0Z 100Z; five_ranges l (p + 4Z) a b k r z five (-100_000_000_000_000Z) 100_000_000_000_000Z; seasons_checked l (p + 14Z) (n - 1Z) rest))))))
[@@decreases n]

let (seasons_told @ total) (l : word list) : {u : unit | let a = seasons_reply l in settled (grid_question l 8Z 0Z 7Z) (seasons_argument l) (yearly_size l) (seasons_range l 8Z (amount l)) (seasons_says l a) a} =
  let a = seasons_reply l in settled_def (grid_question l 8Z 0Z 7Z) (seasons_argument l) (yearly_size l) (seasons_range l 8Z (amount l)) (seasons_says l a) a;
  seasons_reply_def l; grid_question_def l 8Z 0Z 7Z; seasons_argument_def l; yearly_size_def l; seasons_says_def l a; answer_is a; watershed_size_def l 0Z 7Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 8Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 0Z 7Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z;
    argument_is l 4Z 0Z 100Z; argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 1Z; argument_is l 7Z 0Z 1Z;
    if grid_question l 8Z 0Z 7Z && not (seasons_argument l) && not (yearly_size l) then begin
      not_less w y; let _ : {u : unit | w * (0Z + y * 7Z) = 7Z * (w * y) && (7Z * y) * w = 7Z * (w * y)} = () in let cells = cells_of rest in reads_all l 8Z (7Z * (w * y)); seasons_checked l 8Z (w * y) cells;
      if seasons_range l 8Z (amount l) then () else begin
        season_line_def l; ungrouped_are l 8Z w cells; let r = put_ungrouped (number_at l 4Z) (number_at l 5Z) (7Z * y) w cells in let items = ungrouped l 8Z w in seasons_are l 8Z w cells r items;
        size_def a; size_up (tail a 1Z); written_shows a 1Z (all_seasons l 8Z w items) end end
    else ()
  | _ -> ()
let (seasons_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && seasons_says l a}) (b : {b : t option list | gives b 0Z 0Z && seasons_says l b}) : {u : unit | a === b} =
  seasons_says_def l a; seasons_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (all_seasons l 8Z (number_at l 2Z) (ungrouped l 8Z (number_at l 2Z)))
