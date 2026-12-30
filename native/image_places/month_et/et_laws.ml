(* Both statements hand over the same question and refuse the same ones, and what is handed over is a question that native/image_chains_2/month does not refuse. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Asked_spec
open Pet_asked
open Day_asked
open Place_spec
open Et_asked
open Et_spec
open Et_plain

(* {1 The place} *)

(* Twice a number of billionths over twice a billion. *)
let (halved @ total) (a : t) : {u : unit | let q = (2Z * a) / 2_000_000_000Z in q = a / 1_000_000_000Z && (2Z * a - q * 2_000_000_000Z) / 2Z = a - 1_000_000_000Z * (a / 1_000_000_000Z) && 2Z * a - q * 2_000_000_000Z = 2Z * (a - 1_000_000_000Z * (a / 1_000_000_000Z))} = ()
let (place_is @ total) (c : et) :
    {u : unit | let s = spread_at c in s.left = west_cell c && s.upper = north_cell c && to_right s = to_east c && upward s = 1_000_000_000Z - to_south c && s.right = 2Z * to_east c && s.down = 2Z * to_south c
      && 0Z <= to_east c && to_east c < 1_000_000_000Z && 0Z <= to_south c && to_south c < 1_000_000_000Z} =
  let s = spread_at c in spread_at_def c; billion_def (); cells_in_degree_def c; spread_of_def (cells_in_degree c) { x = c.x; y = c.y; under = billion () }; to_right_def s; upward_def s; cells_long_def c;
  from_west_def c; from_north_def c; west_cell_def c; north_cell_def c; to_east_def c; to_south_def c; halved (from_west c); halved (from_north c)

(* {1 The cells} *)

let[@def] is_step (c : et) (p : step) (j : t) : bool = if c.degree then p.east_by = j - j / 4Z * 4Z && p.south_by = j / 4Z else p.east_by = 0Z && p.south_by = 0Z
let (part_is @ total) (c : et) (l : t option list) (is_right : bool) (is_lower : bool) (j : t) (p : {p : step | is_step c p j}) :
    {u : unit | number_there c l is_right is_lower p === part_of c l (if is_right then west_cell c + 1Z else west_cell c) (if is_lower then north_cell c + 1Z else north_cell c) j} =
  let column = if is_right then west_cell c + 1Z else west_cell c in let row = if is_lower then north_cell c + 1Z else north_cell c in let wide = if c.degree then 4Z else 1Z in
  is_step_def c p j; number_there_def c l is_right is_lower p; part_of_def c l column row j; Day_weather.cell_stored c.block l (wide * column + p.east_by) (wide * row + p.south_by)
let rec (layer_is @ total) (c : et) (j : t) (p : {p : step | is_step c p j}) (l : t option list list) : {u : unit | quantities_there c p l === layer_of c (spread_at c) j l} =
  let s = spread_at c in quantities_there_def c p l; layer_of_def c s j l;
  match l with [] -> () | v :: r -> place_is c; four_of_def c s j v; part_is c v false true j p; part_is c v true true j p; part_is c v false false j p; part_is c v true false j p; layer_is c j p r
(* The steps [n] are those with the numbers from [j] up to [m]. *)
let[@def] rec are_steps (c : et) (n : step list) (j : t) (m : t) : bool = match n with [] -> m <= j | p :: r -> j < m && is_step c p j && are_steps c r (j + 1Z) m
let rec (steps_are @ total) (c : et) (l : t option list list) (n : step list) (j : t) (m : {m : t | are_steps c n j m}) : {u : unit | all_steps c l n === layers_of c (spread_at c) l j m} =
  are_steps_def c n j m; all_steps_def c l n; layers_of_def c (spread_at c) l j m; match n with [] -> () | p :: r -> layer_is c j p l; steps_are c l r (j + 1Z) m
let (four_steps @ total) (c : {c : et | c.degree}) (k : {k : t | 0Z <= k && k <= 3Z}) (l : {l : step list | are_steps c l (4Z * k + 4Z) 16Z}) : {u : unit | are_steps c (row_of_steps k l) (4Z * k) 16Z} =
  row_of_steps_def k l;
  let p3 = { east_by = 3Z; south_by = k } in let p2 = { east_by = 2Z; south_by = k } in let p1 = { east_by = 1Z; south_by = k } in let p0 = { east_by = 0Z; south_by = k } in let l3 = p3 :: l in let l2 = p2 :: l3 in let l1 = p1 :: l2 in
  is_step_def c p3 (4Z * k + 3Z); is_step_def c p2 (4Z * k + 2Z); is_step_def c p1 (4Z * k + 1Z); is_step_def c p0 (4Z * k);
  are_steps_def c l3 (4Z * k + 3Z) 16Z; are_steps_def c l2 (4Z * k + 2Z) 16Z; are_steps_def c l1 (4Z * k + 1Z) 16Z; are_steps_def c (p0 :: l1) (4Z * k) 16Z
let (all_there @ total) (c : et) : {u : unit | are_steps c (steps c) 0Z (side_of c * side_of c)} =
  steps_def c; side_of_def c;
  if c.degree then begin
    let r3 = row_of_steps 3Z [] in let r2 = row_of_steps 2Z r3 in let r1 = row_of_steps 1Z r2 in are_steps_def c [] 16Z 16Z; four_steps c 3Z []; four_steps c 2Z r3; four_steps c 1Z r2; four_steps c 0Z r1 end
  else begin let p = { east_by = 0Z; south_by = 0Z } in is_step_def c p 0Z; are_steps_def c [ p ] 0Z 1Z; are_steps_def c [] 1Z 1Z end
let rec (weathers_same @ total) (c : et) (l : sheets list) : {u : unit | weathers_there c l === weathers_of c (spread_at c) l} =
  weathers_there_def c l; weathers_of_def c (spread_at c) l; match l with [] -> () | i :: r -> all_there c; steps_are c i.stored (steps c) 0Z (side_of c * side_of c); weathers_same c r
let (handed_is @ total) (c : et) : {u : unit | handed c === chain_of c} = handed_def c; chain_of_def c; place_is c; weathers_same c c.weather; side_of_def c

(* {1 Its size and its numbers} *)

let rec (layer_long @ total) (c : et) (s : spread) (j : t) (l : t option list list) : {u : unit | many (layer_of c s j l) = many l} =
  layer_of_def c s j l; Reading_laws.many_none l; Reading_laws.many_none (layer_of c s j l); match l with [] -> () | v :: r -> layer_long c s j r; Reading_laws.many_step v r; Reading_laws.many_step (four_of c s j v) (layer_of c s j r)
let rec (layers_long @ total) (c : et) (s : spread) (l : {l : t option list list | many l = 17Z}) (j : t) (n : {n : t | j <= n}) : {u : unit | let m = layers_of c s l j n in many m = n - j && Chain_spec.layers_even m} =
  let m = layers_of c s l j n in layers_of_def c s l j n; Reading_laws.many_none m; Chain_spec.layers_even_def m;
  if n <= j then () else begin layer_long c s j l; layers_long c s l (j + 1Z) n; Reading_laws.many_step (layer_of c s j l) (layers_of c s l (j + 1Z) n) end
[@@decreases if n <= j then 0Z else n - j]
let rec (weathers_long @ total) (c : et) (s : spread) (l : {l : sheets list | weather_full (cells_of c.block) l}) : {u : unit | let m = weathers_of c s l in many m = many l && Chain_spec.weathers_even (side_of c * side_of c) m} =
  let m = weathers_of c s l in weathers_of_def c s l; weather_full_def (cells_of c.block) l; Chain_spec.weathers_even_def (side_of c * side_of c) m; Reading_laws.many_none l; Reading_laws.many_none m;
  match l with
  | [] -> ()
  | i :: r ->
    let n = side_of c * side_of c in side_of_def c; layers_long c s i.stored 0Z n; weathers_long c s r; Reading_laws.many_step i r;
    Reading_laws.many_step { Chain_spec.given_at = i.at; layers = layers_of c s i.stored 0Z n } (weathers_of c s r)
let (has_room @ total) (c : {c : et | has_place c}) : {u : unit | Chain_spec.has_room (chain_of c)} =
  has_place_def c; let m = chain_of c in chain_of_def c; Chain_spec.has_room_def m; weathers_long c (spread_at c) c.weather
let rec (number_fine @ total) (l : {l : t option list | Day_spec.values_in l}) (i : t) : {u : unit | Range_spec.weather_in (number_in l i)} =
  Day_spec.values_in_def l; number_in_def l i; Range_spec.weather_in_def None; Range_spec.in_or_missing_def (-1_000_000_000_000_000_000Z) None 1_000_000_000_000_000_000Z; match l with [] -> () | _ :: r -> if i <= 0Z then () else number_fine r (i - 1Z)
let (part_fine @ total) (c : et) (l : {l : t option list | Day_spec.values_in l}) (column : t) (row : t) (j : t) : {u : unit | Range_spec.weather_in (part_of c l column row j)} =
  part_of_def c l column row j; Range_spec.weather_in_def None; Range_spec.in_or_missing_def (-1_000_000_000_000_000_000Z) None 1_000_000_000_000_000_000Z;
  let at (column : t) (row : t) : {u : unit | Range_spec.weather_in (stored_at c.block l column row)} =
    stored_at_def c.block l column row; number_fine l ((row - c.block.first_row) * c.block.width + (column - c.block.first_column)) in
  if c.degree then at (4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z) else at column row
let rec (layer_fine @ total) (c : et) (s : spread) (j : t) (l : {l : t option list list | Day_spec.sheets_in l}) : {u : unit | Range_spec.fours_in (layer_of c s j l)} =
  Day_spec.sheets_in_def l; layer_of_def c s j l; Range_spec.fours_in_def (layer_of c s j l);
  match l with
  | [] -> ()
  | v :: r -> four_of_def c s j v; part_fine c v s.left (s.upper + 1Z) j; part_fine c v (s.left + 1Z) (s.upper + 1Z) j; part_fine c v s.left s.upper j; part_fine c v (s.left + 1Z) s.upper j; layer_fine c s j r
let rec (layers_fine @ total) (c : et) (s : spread) (l : {l : t option list list | Day_spec.sheets_in l}) (j : t) (n : t) : {u : unit | Means_spec.layers_in (layers_of c s l j n)} =
  let m = layers_of c s l j n in layers_of_def c s l j n; Means_spec.layers_in_def m; if n <= j then () else begin layer_fine c s j l; layers_fine c s l (j + 1Z) n end
[@@decreases if n <= j then 0Z else n - j]
let rec (weathers_fine @ total) (c : et) (s : spread) (l : {l : sheets list | Day_spec.all_weather l}) : {u : unit | Means_spec.weathers_in (weathers_of c s l)} =
  let m = weathers_of c s l in weathers_of_def c s l; Day_spec.all_weather_def l; Means_spec.weathers_in_def m; match l with [] -> () | i :: r -> layers_fine c s i.stored 0Z (side_of c * side_of c); weathers_fine c s r
let rec (times_kept @ total) (c : et) (s : spread) (last : t) (l : sheets list) : {u : unit | Means_spec.weathers_timed last (weathers_of c s l) === sheets_timed last l} =
  let m = weathers_of c s l in weathers_of_def c s l; sheets_timed_def last l; Means_spec.weathers_timed_def last m; match l with [] -> () | i :: r -> times_kept c s i.at r

(* {1 Refusals} *)

(* What passes here is not refused by month. *)
let (month_takes @ total) (c : {c : et | has_place c}) (trees : {v : tree list | refusal c v = 0Z}) : {u : unit | Means_spec.refusal (chain_of c) trees = 0Z} =
  let m = chain_of c in let s = spread_at c in chain_of_def c; refusal_def c trees; has_place_def c; Means_spec.refusal_def m trees; weathers_long c s c.weather; side_of_def c; Range_spec.in__def 1Z (side_of c) 4Z;
  times_kept c s (-1Z) c.weather; weathers_fine c s c.weather; place_is c; Range_spec.in__def 0Z (to_right s) 1_000_000_000Z; Range_spec.in__def 0Z (upward s) 1_000_000_000Z
let rec (sheets_timed_is @ total) (last : t) (l : sheets list) : {u : unit | sheets_timed last l === (not (odd_sheets l) && (match l with [] -> true | i :: _ -> last < i.at))} =
  sheets_timed_def last l; odd_sheets_def l; match l with [] -> () | i :: r -> Means_laws.moment_is i.at; sheets_timed_is i.at r
let (spot_is @ total) (c : et) : {u : unit | is_on_earth c === not (far_spot c)} =
  is_on_earth_def c; far_spot_def c; Means_laws.between (-180_000_000_000Z) c.x 180_000_000_000Z; Means_laws.between (-60_000_000_000Z) c.y 60_000_000_000Z
let (lacks_is @ total) (c : et) (column : t) (row : t) : {u : unit | lacks c column row === not (has_whole c column row)} =
  lacks_def c column row; has_whole_def c column row; Day_weather.there_is c.block column row; Day_weather.there_is c.block (4Z * column) (4Z * row); Day_weather.there_is c.block (4Z * column + 3Z) (4Z * row + 3Z)
let (cells_are @ total) (c : et) : {u : unit | has_all c (spread_at c) === not (lacks_cell c)} =
  let s = spread_at c in has_all_def c s; lacks_cell_def c; place_is c; let k = west_cell c in let r = north_cell c in lacks_is c k r; lacks_is c (k + 1Z) r; lacks_is c k (r + 1Z); lacks_is c (k + 1Z) (r + 1Z)
let rec (values_are @ total) (l : t option list) : {u : unit | Day_spec.values_in l === not (Day_plain.bad_list l)} = Day_spec.values_in_def l; Day_plain.bad_list_def l; match l with [] -> () | v :: r -> Range_laws.measure_is v; values_are r
let rec (sheets_are @ total) (l : t option list list) : {u : unit | Day_spec.sheets_in l === not (Day_plain.bad_lists l)} = Day_spec.sheets_in_def l; Day_plain.bad_lists_def l; match l with [] -> () | v :: r -> values_are v; sheets_are r
let rec (weather_are @ total) (l : sheets list) : {u : unit | Day_spec.all_weather l === not (Day_plain.bad_sheets l)} = Day_spec.all_weather_def l; Day_plain.bad_sheets_def l; match l with [] -> () | i :: r -> sheets_are i.stored; weather_are r
let (block_is @ total) (b : block) : {u : unit | block_in_grid b === not (Day_plain.bad_block b)} =
  block_in_grid_def b; Day_plain.bad_block_def b; Means_laws.between 1Z b.width 400Z; Means_laws.between 1Z b.height 400Z; outside_def 1Z b.width 400Z; outside_def 1Z b.height 400Z;
  Plain_range.off_def 1Z b.width 400Z; Plain_range.off_def 1Z b.height 400Z; Plain_range.off_def 0Z b.first_column (1_440Z - b.width); Plain_range.off_def 0Z b.first_row (600Z - b.height)
let (refusal_is @ total) (c : et) (trees : tree list) : {u : unit | refusal c trees = first_reason (et_checks c trees)} =
  let m = chain_of c in let l = et_checks c trees in refusal_def c trees; et_checks_def c trees; handed_is c; Range_laws.amount_is c.scenes; Range_laws.amount_is c.weather; Means_laws.pixels_are m c.scenes; Range_laws.scenes_are (Plain_month.all_seen_at m c.scenes);
  Means_laws.scenes_timed_is c.scenes; sheets_timed_is (-1Z) c.weather; odd_sheets_def c.weather; (match c.weather with [] -> () | i :: _ -> Plain_month.odd_moment_def i.at; outside_def 0Z i.at 10_000_000_000_000Z);
  spot_is c; block_is c.block; weather_are c.weather; cells_are c; Means_laws.trees_fine trees; Range_laws.scale_is c.scale; first_reason_def l;
  match l with
  | _ :: l8 -> first_reason_def l8; (match l8 with
    | _ :: l7 -> first_reason_def l7; (match l7 with
      | [ _; b; c; d; e; f; g ] -> first_reason_def [ b; c; d; e; f; g ]; first_reason_def [ c; d; e; f; g ]; first_reason_def [ d; e; f; g ]; first_reason_def [ e; f; g ]; first_reason_def [ f; g ]; first_reason_def [ g ]; first_reason_def []
      | _ -> ())
    | [] -> ())
  | [] -> ()
