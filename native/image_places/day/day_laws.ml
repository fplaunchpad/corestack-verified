(* The refusals, the zone and the figure: the definition is right by the second statement, and no other answer is. *)
open Bigint
open Common_plain
open Asked_spec
open Forest_spec
open Range_spec
open Reading_laws
open Plain_range
open Plain_forest
open Range_laws
open Weather_laws
open Feature_laws
open Pet_asked
open Day_asked
open Place_spec
open Day_spec
open Day_plain
open Day_weather
open Day_trees

(* {1 The refusals} *)

let rec (ring_marks @ total) (l : ring list) : {u : unit | corners_in l = marks_of l && 0Z <= marks_of l} = corners_in_def l; marks_of_def l; match l with [] -> () | c :: r -> amount_is c.corners; ring_marks r
let rec (part_marks @ total) (l : piece list) : {u : unit | corners_on l = marks_on l && 0Z <= marks_on l} = corners_on_def l; marks_on_def l; match l with [] -> () | c :: r -> ring_marks c.rings; part_marks r
let rec (zone_marks @ total) (l : zone list) : {u : unit | corners_all l = marks_all l && 0Z <= marks_all l} = corners_all_def l; marks_all_def l; match l with [] -> () | z :: r -> part_marks z.outline.parts; zone_marks r
let (scene_is @ total) (c : day) : {u : unit | scenes_in [ pixel_of c (spread_at c) ] === not (bad_land c.bands)} =
  let p = pixel_of c (spread_at c) in let b = c.bands in pixel_of_def c (spread_at c); scenes_in_def [ p ]; scenes_in_def []; bad_land_def b;
  stored_is b.b1; stored_is b.b2; stored_is b.b3; stored_is b.b4; stored_is b.b5; stored_is b.b6; stored_is b.b7; stored_is b.heat
let rec (order_is @ total) (last : {d : t | -100_000_000_000_001Z <= d}) (l : sheets list) : {u : unit | times_rise last (all_times l) === (not (bad_order l) && (match l with [] -> true | i :: _ -> last < i.at))} =
  let m = all_times l in all_times_def l; times_rise_def last m; bad_order_def l;
  match l with [] -> () | i :: r -> bad_moment_def i.at; off_def (-100_000_000_000_000Z) i.at 100_000_000_000_000Z; if last < i.at then order_is i.at r else ()
let (first_time @ total) (l : sheets list) : {u : unit | times_rise (-100_000_000_000_001Z) (all_times l) === not (bad_order l)} =
  order_is (-100_000_000_000_001Z) l; bad_order_def l; match l with [] -> () | i :: _ -> bad_moment_def i.at; off_def (-100_000_000_000_000Z) i.at 100_000_000_000_000Z
let (range_is @ total) (s : spot) : {u : unit | spot_in_range s === not (bad_spot s)} =
  spot_is s; spot_in_range_def s; bad_spot_def s; let p = spot_of s in is_there (0Z - 180Z * p.per) p.across (180Z * p.per); is_there (0Z - 60Z * p.per) p.up (60Z * p.per); let m = 1_000_000_000_000_000_000Z in
  match s with
  | Point (_, _, under) -> is_long_def under; is_there 1Z under m
  | Grid (_, _, size, under, column, row) -> is_long_def size; is_long_def under; is_there 1Z size m; is_there 1Z under m; is_there 0Z column 10_000_000Z; is_there 0Z row 10_000_000Z
let (block_is @ total) (b : block) : {u : unit | block_in_grid b === not (Day_plain.bad_block b)} =
  block_in_grid_def b; Day_plain.bad_block_def b; is_there 1Z b.width 400Z; is_there 1Z b.height 400Z; off_def 0Z b.first_column (1_440Z - b.width); off_def 0Z b.first_row (600Z - b.height)
let rec (list_fine @ total) (l : t option list) : {u : unit | values_in l === not (bad_list l)} = values_in_def l; bad_list_def l; match l with [] -> () | v :: r -> measure_is v; list_fine r
let rec (lists_fine @ total) (l : t option list list) : {u : unit | sheets_in l === not (bad_lists l)} = sheets_in_def l; bad_lists_def l; match l with [] -> () | v :: r -> list_fine v; lists_fine r
let rec (weather_fine @ total) (l : sheets list) : {u : unit | all_weather l === not (bad_sheets l)} = all_weather_def l; bad_sheets_def l; match l with [] -> () | i :: r -> lists_fine i.stored; weather_fine r
let (whole_is @ total) (c : day) (column : t) (row : t) : {u : unit | has_whole c column row === not (lacks c column row)} =
  has_whole_def c column row; lacks_def c column row; there_is c.block column row; there_is c.block (4Z * column) (4Z * row); there_is c.block (4Z * column + 3Z) (4Z * row + 3Z)
let (cells_are @ total) (c : {c : day | 1Z <= (place_of c.spot).under}) : {u : unit | has_all c (spread_at c) === not (lacks_cell c)} =
  let s = spread_at c in has_all_def c s; lacks_cell_def c; spread_is c; placed_is c; is_placed_def s; let k = s.left in let r = s.upper in whole_is c k r; whole_is c (k + 1Z) r; whole_is c k (r + 1Z); whole_is c (k + 1Z) (r + 1Z)
let (mark_is @ total) (c : mark) : {u : unit | mark_in c === not (bad_mark c)} =
  mark_in_def c; bad_mark_def c; is_there (-180_000_000_000_000_000Z) c.east 180_000_000_000_000_000Z; is_there (-60_000_000_000_000_000Z) c.north 60_000_000_000_000_000Z
let rec (marks_are @ total) (l : mark list) : {u : unit | marks_in l === not (bad_marks l)} = marks_in_def l; bad_marks_def l; match l with [] -> () | c :: r -> mark_is c; marks_are r
let rec (rings_fine @ total) (l : ring list) : {u : unit | rings_in l === not (bad_rings l)} = rings_in_def l; bad_rings_def l; match l with [] -> () | c :: r -> marks_are c.corners; rings_fine r
let rec (parts_fine @ total) (l : piece list) : {u : unit | parts_in l === not (bad_parts l)} = parts_in_def l; bad_parts_def l; match l with [] -> () | c :: r -> rings_fine c.rings; parts_fine r
let rec (lands_fine @ total) (l : zone list) : {u : unit | lands_in l === not (bad_outlines l)} = lands_in_def l; bad_outlines_def l; match l with [] -> () | z :: r -> parts_fine z.outline.parts; lands_fine r
let rec (names_are @ total) (l : zone list) : {u : unit | numbers_of l === names_of l} = numbers_of_def l; names_of_def l; match l with [] -> () | _ :: r -> names_are r

(* What a question that is not refused has, as far as the answer needs it. *)
let[@def] is_accepted (c : day) : bool = is_sound_day c && zones_in (names_of c.zones) && zones_in (zones_with (forests_said c)) && forests_in (forests_said c) && 1Z <= c.scale.a && 1Z <= c.scale.b
let (range_under @ total) (s : {s : spot | spot_in_range s}) : {u : unit | 1Z <= (place_of s).under} =
  spot_in_range_def s; place_of_def s; match s with Point (_, _, under) -> is_long_def under; in__def 1Z under 1_000_000_000_000_000_000Z | Grid (_, _, _, under, _, _) -> is_long_def under; in__def 1Z under 1_000_000_000_000_000_000Z
let (refusal_is @ total) (c : day) : {u : unit | refusal c = first_reason (day_checks c) && (refusal c <> 0Z || is_accepted c)} =
  let s = spread_at c in let p = pixel_of c s in let f = forests_said c in refusal_def c; day_checks_def c; is_accepted_def c; is_sound_day_def c;
  amount_is c.weather; amount_is c.zones; amount_is c.stock; part_marks c.area.parts; zone_marks c.zones; scene_is c; scenes_in_def [ p ]; is_stored_def p; moment_is c.time; first_time c.weather; range_is c.spot; block_is c.block; weather_fine c.weather;
  (if spot_in_range c.spot then begin range_under c.spot; cells_are c end else ()); parts_fine c.area.parts; lands_fine c.zones; names_are c.zones; zones_are (names_of c.zones); same_zones f; zones_are (zones_of f); forests_are f; scale_is c.scale; scale_in_def c.scale;
  in__def 1Z c.scale.a 1_000_000_000Z; in__def 1Z c.scale.b 1_000_000_000Z;
  match day_checks c with
  | [ a; b; d; e; g; h; i; j; k; l; m ] ->
    let l1 = [ m ] in let l2 = l :: l1 in let l3 = k :: l2 in let l4 = j :: l3 in let l5 = i :: l4 in let l6 = h :: l5 in let l7 = g :: l6 in let l8 = e :: l7 in let l9 = d :: l8 in let l10 = b :: l9 in
    first_reason_def (a :: l10); first_reason_def l10; first_reason_def l9; first_reason_def l8; first_reason_def l7; first_reason_def l6; first_reason_def l5; first_reason_def l4; first_reason_def l3; first_reason_def l2; first_reason_def l1; first_reason_def []
  | _ -> ()

(* {1 The zone} *)

let (meets_is @ total) (c : day) (z : zone) : {u : unit | meets_area c z === Shape_spec.touch (outline_of c.area) (outline_of z.outline)} = meets_area_def c z; Plain_shapes.touching_told (outline_of c.area) (outline_of z.outline)
let[@def] zone_at (c : day) (l : zone list) : t option = zone_touched (outline_of c.area) l
let rec (first_named @ total) (c : day) (z : t) (l : {l : zone list | is_first c z l}) : {u : unit | 1Z <= times_there z (names_of l) && not (none_meets c l)} =
  is_first_def c z l; names_of_def l; times_there_def z (names_of l); none_meets_def c l; match l with [] -> () | y :: r -> new_is z (names_of r); if y.number = z then () else first_named c z r
let rec (zone_right @ total) (c : day) (l : {l : zone list | zones_in (names_of l)}) (z : t) :
    {u : unit | (match zone_at c l with None -> none_meets c l | Some n -> not (none_meets c l) && 1Z <= times_there n (names_of l)) && is_first c z l === (zone_at c l === Some z)} =
  let n = names_of l in names_of_def l; zones_in_def n; zone_at_def c l; zone_touched_def (outline_of c.area) l; none_meets_def c l; is_first_def c z l;
  match l with
  | [] -> ()
  | y :: r ->
    meets_is c y; zone_right c r z; zone_at_def c r; let m = names_of r in new_is y.number m; times_there_def y.number n; (match zone_at c l with Some v -> times_there_def v n; new_is v m | None -> ());
    if y.number = z then (if meets_area c y then () else (if is_first c z r then first_named c z r else ())) else ()

(* {1 The answer} *)

let (told_right @ total) (c : {c : day | is_accepted c}) (zone : {z : t option | z === zone_at c c.zones}) : {u : unit | day_right c (told_with c zone)} =
  let a = told_for c zone in told_with_def c zone; told_for_def c zone; day_right_def c (told_with c zone); is_accepted_def c; reason_for_def c zone; let why = reason_for c zone in Forest_laws.same_is (Some a.why) (Some why);
  without_def 1Z; without_def 2Z; without_def 3Z; without_def 4Z; without_def 5Z; let f = forests_said c in
  match zone with
  | None -> zone_right c c.zones 0Z
  | Some z ->
    zone_right c c.zones z; zone_has c z f;
    (match trees_for z f with
      | None -> ()
      | Some trees ->
        let s = spread_at c in let q = arguments c s in let p = pixel_of c s in let day = quantities_from c s 0Z in
        pixel_told_def q day (has_image c.time c.weather) trees p; arguments_def c s; is_sound_day_def c; bands_are p; land_is c; images_are_near c c.weather; numbers_are c 0Z 0Z; features_at_def c; weights_at_def c;
        (match bands_of p with
          | None -> ()
          | Some v ->
            (match quantities_at c.leave (weights_at c) day with
              | None -> ()
              | Some l -> sums_are c (nine v l) trees 0Z; Forest_laws.denominator (many trees) c.scale.b; Place_laws.nearest_is (sum_of_trees c trees * c.scale.a) (many trees * c.scale.b))))
let (begins_zero @ total) (a : {a : t option list | Plain.gives a 0Z 0Z}) : {u : unit | match a with x :: _ -> x === Some 0Z | [] -> false} = Plain.gives_def a 0Z 0Z; Plain.out_def a 0Z
let (told_one @ total) (c : {c : day | is_accepted c}) (a : {a : t option list | day_right c a && Plain.gives a 0Z 0Z}) (b : {b : t option list | day_right c b && Plain.gives b 0Z 0Z}) : {u : unit | a === b} =
  day_right_def c a; day_right_def c b; is_accepted_def c; begins_zero a; begins_zero b;
  match a, b with
  | [ _; n; why; zone ], [ _; m; because; zone_ ] ->
    (match zone with None -> zone_right c c.zones 0Z | Some z -> zone_right c c.zones z); (match zone_ with None -> zone_right c c.zones 0Z | Some z -> zone_right c c.zones z);
    Forest_laws.same_is why (Some (reason_for c zone)); Forest_laws.same_is because (Some (reason_for c zone_));
    (match n, m, zone with
      | Some n, Some m, Some z ->
        let f = forests_said c in reason_for_def c zone; zone_has c z f; (match trees_for z f with Some v -> Forest_laws.denominator (many v) c.scale.b | None -> ());
        Forest_laws.nearest_one (sum_of_zone c z f * c.scale.a) (trees_with z f * c.scale.b) n m
      | _ -> ())
  | _ -> ()
