(* Two laws more for a reader of `evapotranspiration of a day`: an outline is all of its corners, in their order, and which name a question is refused with. Both are said in the numbers of the
   question, with words that are defined here. Of the definition they name the place, which [place_is], [point_is] and [centre_between] open, [is_stored], which [sixteen_there] opens, and [forests_in], the
   trees of native/stored_forest. *)
open Bigint

let[@def] rec size (l : ('a : immutable_data) list) : t = match l with [] -> 0Z | _ :: r -> 1Z + size r
let[@def] within (low : t) (v : t) (high : t) : bool = low <= v && v <= high

(* {1 Outlines} *)

let[@def] corner_fine (c : Day_asked.mark) : bool = within (-180_000_000_000_000_000Z) c.Day_asked.east 180_000_000_000_000_000Z && within (-60_000_000_000_000_000Z) c.Day_asked.north 60_000_000_000_000_000Z
let[@def] rec corners_fine (l : Day_asked.mark list) : bool = match l with [] -> true | c :: r -> corner_fine c && corners_fine r
let[@def] rec rings_fine (l : Day_asked.ring list) : bool = match l with [] -> true | c :: r -> corners_fine c.Day_asked.corners && rings_fine r
let[@def] rec parts_fine (l : Day_asked.piece list) : bool = match l with [] -> true | c :: r -> rings_fine c.Day_asked.rings && parts_fine r
let[@def] rec zones_fine (l : Day_asked.zone list) : bool = match l with [] -> true | z :: r -> parts_fine z.Day_asked.outline.Day_asked.parts && zones_fine r
(* The outline of native/places has the same parts, rings and corners in the same order, each corner with its own two numbers, and no others. *)
let[@def] rec same_corners (l : Day_asked.mark list) (m : Form_spec.corner list) : bool =
  match l, m with [], [] -> true | c :: l, p :: m -> of_int p.Form_spec.x = c.Day_asked.east && of_int p.Form_spec.y = c.Day_asked.north && same_corners l m | _ -> false
let[@def] rec same_rings (l : Day_asked.ring list) (m : Form_spec.corner list list) : bool = match l, m with [], [] -> true | c :: l, p :: m -> same_corners c.Day_asked.corners p && same_rings l m | _ -> false
let[@def] rec same_parts (l : Day_asked.piece list) (m : Form_spec.corner list list list) : bool = match l, m with [], [] -> true | c :: l, p :: m -> same_rings c.Day_asked.rings p && same_parts l m | _ -> false
let rec (corners_same @ total) (l : {l : Day_asked.mark list | corners_fine l}) : {u : unit | same_corners l (Day_asked.corners_of l)} =
  corners_fine_def l; Day_asked.corners_of_def l; same_corners_def l (Day_asked.corners_of l);
  match l with [] -> () | c :: r -> corner_fine_def c; within_def (-180_000_000_000_000_000Z) c.Day_asked.east 180_000_000_000_000_000Z; within_def (-60_000_000_000_000_000Z) c.Day_asked.north 60_000_000_000_000_000Z; Reader_laws.corner_is c; corners_same r
let rec (rings_same @ total) (l : {l : Day_asked.ring list | rings_fine l}) : {u : unit | same_rings l (Day_asked.rings_of l)} =
  rings_fine_def l; Day_asked.rings_of_def l; same_rings_def l (Day_asked.rings_of l); match l with [] -> () | c :: r -> corners_same c.Day_asked.corners; rings_same r
let rec (parts_same @ total) (l : {l : Day_asked.piece list | parts_fine l}) : {u : unit | same_parts l (Day_asked.all_parts l)} =
  parts_fine_def l; Day_asked.all_parts_def l; same_parts_def l (Day_asked.all_parts l); match l with [] -> () | c :: r -> rings_same c.Day_asked.rings; parts_same r
let (outline_is @ total) (s : {s : Day_asked.shape | parts_fine s.Day_asked.parts}) : {u : unit | same_parts s.Day_asked.parts (Day_asked.outline_of s)} = Day_asked.outline_of_def s; parts_same s.Day_asked.parts

(* {1 Refusals} *)

let[@def] band_fine (v : t option) : bool = match v with None -> true | Some v -> within 0Z v 65_535Z
let[@def] scene_fine (b : Day_asked.stored_bands) : bool =
  band_fine b.Day_asked.b1 && band_fine b.Day_asked.b2 && band_fine b.Day_asked.b3 && band_fine b.Day_asked.b4 && band_fine b.Day_asked.b5 && band_fine b.Day_asked.b6 && band_fine b.Day_asked.b7 && band_fine b.Day_asked.heat
let[@def] time_fine (v : t) : bool = within (-100_000_000_000_000Z) v 100_000_000_000_000Z
(* Each time in its range, and later than the one before. *)
let[@def] rec times_fine (l : Day_asked.sheets list) : bool = match l with [] -> true | i :: r -> time_fine i.Day_asked.at && (match r with [] -> true | n :: _ -> i.Day_asked.at < n.Day_asked.at) && times_fine r
let[@def] rec numbers_fine (l : t option list) : bool = match l with [] -> true | v :: r -> (match v with None -> true | Some v -> within (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z) && numbers_fine r
let[@def] rec lists_fine (l : t option list list) : bool = match l with [] -> true | v :: r -> numbers_fine v && lists_fine r
let[@def] rec weather_fine (l : Day_asked.sheets list) : bool = match l with [] -> true | i :: r -> lists_fine i.Day_asked.stored && weather_fine r
let[@def] rec ring_corners (l : Day_asked.ring list) : t = match l with [] -> 0Z | c :: r -> size c.Day_asked.corners + ring_corners r
let[@def] rec part_corners (l : Day_asked.piece list) : t = match l with [] -> 0Z | c :: r -> ring_corners c.Day_asked.rings + part_corners r
let[@def] rec zone_corners (l : Day_asked.zone list) : t = match l with [] -> 0Z | z :: r -> part_corners z.Day_asked.outline.Day_asked.parts + zone_corners r
let[@def] sizes_fine (c : Day_asked.day) : bool =
  size c.Day_asked.weather <= 100Z && size c.Day_asked.zones <= 100Z && size c.Day_asked.stock <= 20Z && part_corners c.Day_asked.area.Day_asked.parts + zone_corners c.Day_asked.zones <= 1_000_000Z
let[@def] block_fine (b : Pet_asked.block) : bool =
  within 1Z b.Pet_asked.width 400Z && within 1Z b.Pet_asked.height 400Z && 0Z <= b.Pet_asked.first_column && b.Pet_asked.first_column + b.Pet_asked.width <= 1_440Z && 0Z <= b.Pet_asked.first_row && b.Pet_asked.first_row + b.Pet_asked.height <= 600Z
let[@def] rec is_among (z : t) (l : t list) : bool = match l with [] -> false | y :: r -> y = z || is_among z r
let[@def] rec names_fine (l : t list) : bool = match l with [] -> true | z :: r -> within 1Z z 100Z && not (is_among z r) && names_fine r
let[@def] rec zone_names (l : Day_asked.zone list) : t list = match l with [] -> [] | z :: r -> z.Day_asked.number :: zone_names r
let[@def] rec forest_names (l : Asked_spec.forest list) : t list = match l with [] -> [] | f :: r -> f.Asked_spec.zone :: forest_names r
let[@def] spot_fine (s : Pet_asked.spot) : bool =
  let p = Place_spec.place_of s in let u = p.Place_spec.under in let most = 1_000_000_000_000_000_000Z in
  (match s with
    | Pet_asked.Point (_, _, under) -> within 1Z under most
    | Pet_asked.Grid (_, _, size, under, column, row) -> within 1Z size most && within 1Z under most && within 0Z column 10_000_000Z && within 0Z row 10_000_000Z)
  && within (-180Z * u) p.Place_spec.x (180Z * u) && within (-60Z * u) p.Place_spec.y (60Z * u)
(* Each cell with a weight above 0 is in the block. *)
let[@def] cells_fine (c : Day_asked.day) : bool =
  let s = Day_spec.spread_at c in let k = s.Place_spec.left in let r = s.Place_spec.upper in let right = s.Place_spec.right <> 0Z in let down = s.Place_spec.down <> 0Z in
  Reader_laws.is_stored c k r && (not right || Reader_laws.is_stored c (k + 1Z) r) && (not down || Reader_laws.is_stored c k (r + 1Z)) && (not (right && down) || Reader_laws.is_stored c (k + 1Z) (r + 1Z))
let[@def] scale_fine (s : Asked_spec.scale) : bool = within 1Z s.Asked_spec.a 1_000_000_000Z && within 1Z s.Asked_spec.b 1_000_000_000Z

let rec (size_is @ total) (l : ('a : immutable_data) list) : {u : unit | size l = Asked_spec.many l} = size_def l; Reading_laws.many_none l; match l with [] -> () | v :: r -> Reading_laws.many_step v r; size_is r
let (within_is @ total) (low : t) (v : t) (high : t) : {u : unit | Range_spec.in_ low v high === within low v high} = within_def low v high; Range_spec.in__def low v high
let (corner_same @ total) (c : Day_asked.mark) : {u : unit | Day_spec.mark_in c === corner_fine c} =
  corner_fine_def c; Day_spec.mark_in_def c; within_is (-180_000_000_000_000_000Z) c.Day_asked.east 180_000_000_000_000_000Z; within_is (-60_000_000_000_000_000Z) c.Day_asked.north 60_000_000_000_000_000Z
let rec (marks_same @ total) (l : Day_asked.mark list) : {u : unit | Day_spec.marks_in l === corners_fine l} = corners_fine_def l; Day_spec.marks_in_def l; match l with [] -> () | c :: r -> corner_same c; marks_same r
let rec (ring_same @ total) (l : Day_asked.ring list) : {u : unit | Day_spec.rings_in l === rings_fine l} = rings_fine_def l; Day_spec.rings_in_def l; match l with [] -> () | c :: r -> marks_same c.Day_asked.corners; ring_same r
let rec (part_same @ total) (l : Day_asked.piece list) : {u : unit | Day_spec.parts_in l === parts_fine l} = parts_fine_def l; Day_spec.parts_in_def l; match l with [] -> () | c :: r -> ring_same c.Day_asked.rings; part_same r
let rec (land_same @ total) (l : Day_asked.zone list) : {u : unit | Day_spec.lands_in l === zones_fine l} = zones_fine_def l; Day_spec.lands_in_def l; match l with [] -> () | z :: r -> part_same z.Day_asked.outline.Day_asked.parts; land_same r
let (band_same @ total) (v : t option) : {u : unit | Range_spec.stored_in v === band_fine v} = band_fine_def v; Range_spec.stored_in_def v; Range_spec.in_or_missing_def 0Z v 65_535Z; match v with None -> () | Some v -> within_is 0Z v 65_535Z
let (scene_same @ total) (c : Day_asked.day) (s : Place_spec.spread) : {u : unit | Range_spec.scenes_in [ Day_spec.pixel_of c s ] === scene_fine c.Day_asked.bands} =
  let b = c.Day_asked.bands in let p = Day_spec.pixel_of c s in Day_spec.pixel_of_def c s; scene_fine_def b; Range_spec.scenes_in_def [ p ]; Range_spec.scenes_in_def [];
  band_same b.Day_asked.b1; band_same b.Day_asked.b2; band_same b.Day_asked.b3; band_same b.Day_asked.b4; band_same b.Day_asked.b5; band_same b.Day_asked.b6; band_same b.Day_asked.b7; band_same b.Day_asked.heat
let rec (rise_same @ total) (last : {d : t | -100_000_000_000_001Z <= d}) (l : Day_asked.sheets list) :
    {u : unit | Range_spec.times_rise last (Day_spec.all_times l) === (times_fine l && (match l with [] -> true | i :: _ -> last < i.Day_asked.at))} =
  let m = Day_spec.all_times l in Day_spec.all_times_def l; Range_spec.times_rise_def last m; times_fine_def l;
  match l with [] -> () | i :: r -> time_fine_def i.Day_asked.at; within_def (-100_000_000_000_000Z) i.Day_asked.at 100_000_000_000_000Z; if last < i.Day_asked.at then rise_same i.Day_asked.at r else ()
let (times_same @ total) (l : Day_asked.sheets list) : {u : unit | Range_spec.times_rise (-100_000_000_000_001Z) (Day_spec.all_times l) === times_fine l} =
  rise_same (-100_000_000_000_001Z) l; times_fine_def l; match l with [] -> () | i :: _ -> time_fine_def i.Day_asked.at; within_def (-100_000_000_000_000Z) i.Day_asked.at 100_000_000_000_000Z
let rec (numbers_same @ total) (l : t option list) : {u : unit | Day_spec.values_in l === numbers_fine l} =
  numbers_fine_def l; Day_spec.values_in_def l;
  match l with [] -> () | v :: r -> Range_spec.weather_in_def v; Range_spec.in_or_missing_def (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z; (match v with None -> () | Some v -> within_is (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z); numbers_same r
let rec (lists_same @ total) (l : t option list list) : {u : unit | Day_spec.sheets_in l === lists_fine l} = lists_fine_def l; Day_spec.sheets_in_def l; match l with [] -> () | v :: r -> numbers_same v; lists_same r
let rec (weather_same @ total) (l : Day_asked.sheets list) : {u : unit | Day_spec.all_weather l === weather_fine l} = weather_fine_def l; Day_spec.all_weather_def l; match l with [] -> () | i :: r -> lists_same i.Day_asked.stored; weather_same r
let rec (ring_counts @ total) (l : Day_asked.ring list) : {u : unit | Day_spec.corners_in l = ring_corners l} = ring_corners_def l; Day_spec.corners_in_def l; match l with [] -> () | c :: r -> size_is c.Day_asked.corners; ring_counts r
let rec (part_counts @ total) (l : Day_asked.piece list) : {u : unit | Day_spec.corners_on l = part_corners l} = part_corners_def l; Day_spec.corners_on_def l; match l with [] -> () | c :: r -> ring_counts c.Day_asked.rings; part_counts r
let rec (zone_counts @ total) (l : Day_asked.zone list) : {u : unit | Day_spec.corners_all l = zone_corners l} = zone_corners_def l; Day_spec.corners_all_def l; match l with [] -> () | z :: r -> part_counts z.Day_asked.outline.Day_asked.parts; zone_counts r
let (block_same @ total) (b : Pet_asked.block) : {u : unit | Place_spec.block_in_grid b === block_fine b} = block_fine_def b; Place_spec.block_in_grid_def b; within_is 1Z b.Pet_asked.width 400Z; within_is 1Z b.Pet_asked.height 400Z
let rec (among_same @ total) (z : t) (l : t list) : {u : unit | Range_spec.is_new z l === not (is_among z l)} = is_among_def z l; Range_spec.is_new_def z l; match l with [] -> () | _ :: r -> among_same z r
let rec (names_same @ total) (l : t list) : {u : unit | Range_spec.zones_in l === names_fine l} = names_fine_def l; Range_spec.zones_in_def l; match l with [] -> () | z :: r -> within_is 1Z z 100Z; among_same z r; names_same r
let rec (zone_names_are @ total) (l : Day_asked.zone list) : {u : unit | Day_spec.numbers_of l === zone_names l} = zone_names_def l; Day_spec.numbers_of_def l; match l with [] -> () | _ :: r -> zone_names_are r
let rec (forest_names_are @ total) (l : Asked_spec.forest list) : {u : unit | Range_spec.zones_of l === forest_names l} = forest_names_def l; Range_spec.zones_of_def l; match l with [] -> () | _ :: r -> forest_names_are r
let (spot_same @ total) (s : Pet_asked.spot) : {u : unit | Place_spec.spot_in_range s === spot_fine s} =
  let p = Place_spec.place_of s in let u = p.Place_spec.under in let most = 1_000_000_000_000_000_000Z in spot_fine_def s; Place_spec.spot_in_range_def s; within_is (-180Z * u) p.Place_spec.x (180Z * u); within_is (-60Z * u) p.Place_spec.y (60Z * u);
  match s with
  | Pet_asked.Point (_, _, under) -> Place_spec.is_long_def under; within_is 1Z under most
  | Pet_asked.Grid (_, _, size, under, column, row) -> Place_spec.is_long_def size; Place_spec.is_long_def under; within_is 1Z size most; within_is 1Z under most; within_is 0Z column 10_000_000Z; within_is 0Z row 10_000_000Z
let (cells_same @ total) (c : Day_asked.day) : {u : unit | Day_spec.has_all c (Day_spec.spread_at c) === cells_fine c} =
  let s = Day_spec.spread_at c in cells_fine_def c; Day_spec.has_all_def c s; let one (x : t) (y : t) : {u : unit | Reader_laws.is_stored c x y === Day_spec.has_whole c x y} = Reader_laws.is_stored_def c x y; Day_spec.has_whole_def c x y in
  let k = s.Place_spec.left in let r = s.Place_spec.upper in one k r; one (k + 1Z) r; one k (r + 1Z); one (k + 1Z) (r + 1Z)

(* The names in their order, the first that holds, and 0 for a question with an answer. *)
let (refused_as @ total) (c : Day_asked.day) :
    {u : unit | let forests = Day_asked.forests_said c in
      Day_spec.refusal c = (
        if not (sizes_fine c) then 11Z
        else if not (scene_fine c.Day_asked.bands) then 12Z
        else if not (time_fine c.Day_asked.time && times_fine c.Day_asked.weather) then 13Z
        else if not (spot_fine c.Day_asked.spot) then 14Z
        else if not (block_fine c.Day_asked.block) then 15Z
        else if not (weather_fine c.Day_asked.weather) then 16Z
        else if not (cells_fine c) then 17Z
        else if not (parts_fine c.Day_asked.area.Day_asked.parts && zones_fine c.Day_asked.zones) then 18Z
        else if not (names_fine (zone_names c.Day_asked.zones) && names_fine (forest_names forests)) then 19Z
        else if not (Range_spec.forests_in forests) then 20Z
        else if not (scale_fine c.Day_asked.scale) then 21Z else 0Z)} =
  let s = Day_spec.spread_at c in let f = Day_asked.forests_said c in Day_spec.refusal_def c; sizes_fine_def c; size_is c.Day_asked.weather; size_is c.Day_asked.zones; size_is c.Day_asked.stock; part_counts c.Day_asked.area.Day_asked.parts; zone_counts c.Day_asked.zones;
  scene_same c s; time_fine_def c.Day_asked.time; Range_spec.time_in_def c.Day_asked.time; within_is (-100_000_000_000_000Z) c.Day_asked.time 100_000_000_000_000Z; times_same c.Day_asked.weather; block_same c.Day_asked.block; weather_same c.Day_asked.weather;
  part_same c.Day_asked.area.Day_asked.parts; land_same c.Day_asked.zones; zone_names_are c.Day_asked.zones; forest_names_are f; names_same (zone_names c.Day_asked.zones); names_same (forest_names f); spot_same c.Day_asked.spot; cells_same c;
  scale_fine_def c.Day_asked.scale; Range_spec.scale_in_def c.Day_asked.scale; within_is 1Z c.Day_asked.scale.Asked_spec.a 1_000_000_000Z; within_is 1Z c.Day_asked.scale.Asked_spec.b 1_000_000_000Z
