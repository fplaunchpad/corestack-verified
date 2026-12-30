(* `evapotranspiration of a day` of rule_11.md a second time: where the pixel is, what a cell of the weather is worth, which zone is touched, which leaf of each tree is that of the
   pixel, and what is refused. Of the definition only the types of the question, its forests and its outlines are used. The weather between four cells, the nine features, the sides of
   a tree and the refusals of its nodes are said by the second statement of native/stored_forest, and [touching] by that of native/places. *)
open Bigint
open Common_plain
open Asked_spec
open Pet_asked
open Day_asked
open Plain_range
open Plain_forest

(* {1 The place}  In parts of [per] for a point, and in halves of them for a cell of a grid: its centre is half a cell from each of its sides. *)

type spot_at = { across : t; up : t; per : t }
let[@def] spot_of (s : spot) : spot_at =
  match s with
  | Point (x, y, under) -> { across = x; up = y; per = under }
  | Grid (west, north, size, under, column, row) -> { across = 2Z * (west + column * size) + size; up = 2Z * (north - row * size) - size; per = under + under }
let[@def] bad_spot (s : spot) : bool =
  let p = spot_of s in
  (match s with
    | Point (_, _, under) -> off 1Z under 1_000_000_000_000_000_000Z
    | Grid (_, _, size, under, column, row) -> off 1Z size 1_000_000_000_000_000_000Z || off 1Z under 1_000_000_000_000_000_000Z || off 0Z column 10_000_000Z || off 0Z row 10_000_000Z)
  || off (-180Z * p.per) p.across (180Z * p.per) || off (-60Z * p.per) p.up (60Z * p.per)
(* How many halves of a cell a degree has. [from_west] and [from_north] count such halves from the centre of the first column and of the first row, in parts of [per]. The side of the
   grid is one half before that centre, and two halves are a cell. *)
let[@def] halves (c : day) : t = if c.degree then 2Z else 8Z
let[@def] from_west (c : day) : t = let p = spot_of c.spot in halves c * (p.across + 180Z * p.per) - p.per
let[@def] from_north (c : day) : t = let p = spot_of c.spot in halves c * (90Z * p.per - p.up) - p.per
let[@def] cell_long (c : day) : t = 2Z * (spot_of c.spot).per
let[@def] west_cell (c : day) : t = from_west c / cell_long c
let[@def] north_cell (c : day) : t = from_north c / cell_long c
let[@def] to_right (c : day) : t = from_west c - cell_long c * west_cell c
let[@def] to_down (c : day) : t = from_north c - cell_long c * north_cell c

(* {1 The stored cells}  The numbers of an image go from cell to cell to the east, and from the end of a row to the beginning of the next one. *)

let[@def] rec number_of_cell (b : block) (l : t option list) (at_column : t) (at_row : t) (column : t) (row : t) : t option =
  match l with
  | [] -> None
  | v :: r ->
    if at_column = column && at_row = row then v
    else if at_column + 1Z = b.first_column + b.width then number_of_cell b r b.first_column (at_row + 1Z) column row
    else number_of_cell b r (at_column + 1Z) at_row column row
let[@def] in_block (b : block) (column : t) (row : t) : bool = not (off b.first_column column (b.first_column + b.width - 1Z)) && not (off b.first_row row (b.first_row + b.height - 1Z))
let[@def] number_at (b : block) (l : t option list) (column : t) (row : t) : t option = if in_block b column row then number_of_cell b l b.first_column b.first_row column row else None

(* {1 A cell in one image}  Its number is [adds] / [shares], and it has none when [shares] is 0. *)

type worth = { adds : t; shares : t }
let[@def] rec known_of (l : t option list) : t = match l with [] -> 0Z | v :: r -> known_of r + (match v with Some _ -> 1Z | None -> 0Z)
let[@def] rec total_of (l : t option list) : t = match l with [] -> 0Z | v :: r -> total_of r + (match v with Some v -> v | None -> 0Z)
(* What each of [n] known numbers of a group counts for. All 16 numbers of a full cell count alike, 12 or 765 each. *)
let[@def] share_of (code : bool) (n : t) : t = if not code then 12Z else if n = 4Z then 765Z else if n = 3Z then 764Z else 768Z
let[@def] group_worth (code : bool) (l : t option list) : worth = let n = known_of l in { adds = share_of code n * total_of l; shares = share_of code n * n }
(* The four numbers whose north-west one is that of [column], [row]. *)
let[@def] group_at (b : block) (l : t option list) (column : t) (row : t) : t option list =
  [ number_at b l (column + 1Z) (row + 1Z); number_at b l column (row + 1Z); number_at b l (column + 1Z) row; number_at b l column row ]
let[@def] rec both_worth (l : worth list) : worth = match l with [] -> { adds = 0Z; shares = 0Z } | w :: r -> let z = both_worth r in { adds = z.adds + w.adds; shares = z.shares + w.shares }
let[@def] cell_worth (c : day) (l : t option list) (column : t) (row : t) : worth =
  if c.degree then begin
    let g (right : t) (down : t) = group_worth c.code (group_at c.block l (4Z * column + right) (4Z * row + down)) in both_worth [ g 2Z 2Z; g 0Z 2Z; g 2Z 0Z; g 0Z 0Z ] end
  else match number_at c.block l column row with Some v -> { adds = v; shares = 1Z } | None -> { adds = 0Z; shares = 0Z }

(* {1 A cell on the day} *)

let[@def] rec quantity_of (k : t) (l : t option list list) : t option list = match l with [] -> [] | v :: r -> if k <= 0Z then v else quantity_of (k - 1Z) r
(* The images of the day in which the cell has a number: how many they are, the product of their shares, and the sum of their numbers with this product below the line. *)
let[@def] worth_in (c : day) (k : t) (column : t) (row : t) (i : sheets) : worth =
  if in_day c.time i.at then cell_worth c (quantity_of k i.stored) column row else { adds = 0Z; shares = 0Z }
let[@def] rec images_with (c : day) (k : t) (column : t) (row : t) (l : sheets list) : t =
  match l with [] -> 0Z | i :: r -> images_with c k column row r + (if (worth_in c k column row i).shares = 0Z then 0Z else 1Z)
let[@def] rec all_shares (c : day) (k : t) (column : t) (row : t) (l : sheets list) : t =
  match l with [] -> 1Z | i :: r -> let w = worth_in c k column row i in if w.shares = 0Z then all_shares c k column row r else w.shares * all_shares c k column row r
let[@def] rec all_adds (c : day) (k : t) (column : t) (row : t) (l : sheets list) : t =
  match l with
  | [] -> 0Z
  | i :: r -> let w = worth_in c k column row i in if w.shares = 0Z then all_adds c k column row r else w.shares * all_adds c k column row r + w.adds * all_shares c k column row r
let[@def] rec some_near (c : day) (l : sheets list) : bool = match l with [] -> false | i :: r -> some_near c r || in_day c.time i.at

(* {1 Between four cells}  Each counts for the piece on the other side of the pixel. The mean of a cell is [adds] / [known]. *)

let[@def] part_at (c : day) (k : t) (is_right : bool) (is_lower : bool) : Plain_forest.part =
  let column = if is_right then west_cell c + 1Z else west_cell c in let row = if is_lower then north_cell c + 1Z else north_cell c in
  { heavy = (if is_right then to_right c else cell_long c - to_right c) * (if is_lower then to_down c else cell_long c - to_down c);
    adds = all_adds c k column row c.weather; known = all_shares c k column row c.weather * images_with c k column row c.weather }
let[@def] parts_at (c : day) (k : t) : Plain_forest.part list = [ part_at c k false true; part_at c k true true; part_at c k false false; part_at c k true false ]
(* One of the first [n] quantities has no value. *)
let[@def] rec one_lost (c : day) (n : t) : bool = 0Z < n && (is_missing c.leave (parts_at c (n - 1Z)) || one_lost c (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]

(* {1 The features and the trees}  As in the second statement of native/stored_forest, with the weather from above. *)

(* Whether feature [n] is above [limit] billionths. The first nine come from the stored numbers of the pixel. *)
let[@def] is_higher (c : day) (n : t) (limit : t) : bool =
  let p = c.bands in
  if n = 0Z then root_above (band p.b4) (band p.b5) limit
  else if n = 1Z then apart_above (band p.b5) (band p.b6) limit
  else if n = 2Z then apart_above (band p.b5) (band p.b4) limit
  else if n = 3Z then apart_above (band p.b3) (band p.b5) limit
  else if n = 4Z then limit * (2Z * band p.b5 + 2Z * band p.b4 + 1Z) < 3_000_000_000Z * band p.b5 - 3_000_000_000Z * band p.b4
  else if n = 5Z then apart_above (band p.b6) (band p.b5) limit
  else if n = 6Z then apart_above (band p.b5) (band p.b7) limit
  else if n = 7Z then 1_016Z * limit < 1_000Z * (356_000_000Z * band p.b1 + 130_000_000Z * band p.b2 + 373_000_000Z * band p.b3 + 85_000_000Z * band p.b4 + 72_000_000Z * band p.b5 - 18_000_000Z)
  else if n = 8Z then limit < 3_418_020Z * band p.heat + 149_000_000_000Z
  else 0Z < excess limit (parts_at c (n - 9Z))
(* Node [i] is not on the wrong side of node [k]: behind its second name when the feature is at most the limit, or behind its first name when it is above. *)
let[@def] on_way (c : day) (l : node list) (k : t) (i : t) : bool =
  match node_at l k with Some (Split s) -> not (is_behind l (if is_higher c s.feature s.limit then s.at_most else s.beyond) i) | Some (Leaf _) | None -> true
let[@def] rec all_on_way (c : day) (l : node list) (n : t) (i : t) : bool = n <= 0Z || (on_way c l (n - 1Z) i && all_on_way c l (n - 1Z) i)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] is_its_leaf (c : day) (l : node list) (i : t) : bool = match node_at l i with Some (Leaf _) -> all_on_way c l (amount_of l) i | Some (Split _) | None -> false
(* The leaves of the pixel among the first [n] nodes: how many they are, and what their numbers add up to. *)
let[@def] rec its_leaves (c : day) (l : node list) (n : t) : t = if n <= 0Z then 0Z else its_leaves c l (n - 1Z) + (if is_its_leaf c l (n - 1Z) then 1Z else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec its_sum (c : day) (l : node list) (n : t) : t = if n <= 0Z then 0Z else its_sum c l (n - 1Z) + (if is_its_leaf c l (n - 1Z) then number_of (node_at l (n - 1Z)) else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec sum_of_trees (c : day) (l : tree list) : t = match l with [] -> 0Z | v :: r -> sum_of_trees c r + its_sum c v.nodes (amount_of v.nodes)
(* Over all forests with this zone. No two have one. *)
let[@def] rec sum_of_zone (c : day) (zone : t) (l : forest list) : t = match l with [] -> 0Z | f :: r -> sum_of_zone c zone r + (if f.zone = zone then sum_of_trees c f.trees else 0Z)

(* {1 The zone}  Seen from its number: the area touches a zone with this number, and none that stands in front of it. *)

let[@def] meets_area (c : day) (z : zone) : bool = Shapes_plain.touching (outline_of c.area) (outline_of z.outline)
let[@def] rec none_meets (c : day) (l : zone list) : bool = match l with [] -> true | z :: r -> none_meets c r && not (meets_area c z)
let[@def] rec is_first (c : day) (number : t) (l : zone list) : bool = match l with [] -> false | z :: r -> if z.number = number then meets_area c z else not (meets_area c z) && is_first c number r

(* {1 The answer} *)

let[@def] land_unknown (b : stored_bands) : bool = is_unknown b.b1 || is_unknown b.b2 || is_unknown b.b3 || is_unknown b.b4 || is_unknown b.b5 || is_unknown b.b6 || is_unknown b.b7 || is_unknown b.heat
let[@def] reason_for (c : day) (zone : t option) : t =
  match zone with
  | None -> 1Z
  | Some z -> if times_there z (zones_with (forests_said c)) = 0Z then 2Z else if land_unknown c.bands then 3Z else if not (some_near c c.weather) then 4Z else if one_lost c 17Z then 5Z else 0Z
(* [a] is a 0, the figure, the reason and the zone. *)
let[@def] day_right (c : day) (a : t option list) : bool =
  match a with
  | [ _; figure; why; zone ] ->
    (match zone with None -> none_meets c c.zones | Some z -> is_first c z c.zones)
    && is_same why (Some (reason_for c zone))
    && (match figure, zone with
      | Some n, Some z -> reason_for c zone = 0Z && Plain.is_nearest (sum_of_zone c z (forests_said c) * c.scale.a) (trees_with z (forests_said c) * c.scale.b) n
      | None, _ -> reason_for c zone <> 0Z
      | Some _, None -> false)
  | _ -> false

(* {1 What is wrong} *)

let[@def] rec marks_of (l : ring list) : t = match l with [] -> 0Z | c :: r -> marks_of r + amount_of c.corners
let[@def] rec marks_on (l : piece list) : t = match l with [] -> 0Z | c :: r -> marks_on r + marks_of c.rings
let[@def] rec marks_all (l : zone list) : t = match l with [] -> 0Z | z :: r -> marks_all r + marks_on z.outline.parts
let[@def] bad_land (b : stored_bands) : bool = bad_stored b.heat || bad_stored b.b7 || bad_stored b.b6 || bad_stored b.b5 || bad_stored b.b4 || bad_stored b.b3 || bad_stored b.b2 || bad_stored b.b1
let[@def] rec bad_order (l : sheets list) : bool = match l with [] -> false | i :: r -> bad_order r || bad_moment i.at || (match r with [] -> false | n :: _ -> n.at <= i.at)
let[@def] bad_block (b : block) : bool = off 1Z b.width 400Z || off 1Z b.height 400Z || off 0Z b.first_column (1_440Z - b.width) || off 0Z b.first_row (600Z - b.height)
let[@def] rec bad_list (l : t option list) : bool = match l with [] -> false | v :: r -> bad_list r || bad_measure v
let[@def] rec bad_lists (l : t option list list) : bool = match l with [] -> false | v :: r -> bad_lists r || bad_list v
let[@def] rec bad_sheets (l : sheets list) : bool = match l with [] -> false | i :: r -> bad_sheets r || bad_lists i.stored
(* A cell of a whole degree is there when the first and the last of its 16 are. *)
let[@def] lacks (c : day) (column : t) (row : t) : bool =
  if c.degree then not (in_block c.block (4Z * column) (4Z * row)) || not (in_block c.block (4Z * column + 3Z) (4Z * row + 3Z)) else not (in_block c.block column row)
let[@def] lacks_cell (c : day) : bool =
  let k = west_cell c in let r = north_cell c in let right = 1Z <= to_right c in let down = 1Z <= to_down c in
  lacks c k r || (right && lacks c (k + 1Z) r) || (down && lacks c k (r + 1Z)) || (right && down && lacks c (k + 1Z) (r + 1Z))
let[@def] bad_mark (c : mark) : bool = off (-180_000_000_000_000_000Z) c.east 180_000_000_000_000_000Z || off (-60_000_000_000_000_000Z) c.north 60_000_000_000_000_000Z
let[@def] rec bad_marks (l : mark list) : bool = match l with [] -> false | c :: r -> bad_marks r || bad_mark c
let[@def] rec bad_rings (l : ring list) : bool = match l with [] -> false | c :: r -> bad_rings r || bad_marks c.corners
let[@def] rec bad_parts (l : piece list) : bool = match l with [] -> false | c :: r -> bad_parts r || bad_rings c.rings
let[@def] rec bad_outlines (l : zone list) : bool = match l with [] -> false | z :: r -> bad_outlines r || bad_parts z.outline.parts
let[@def] rec names_of (l : zone list) : t list = match l with [] -> [] | z :: r -> z.number :: names_of r
(* Size, Scene, Time, Position, Block, Weather, Cells, Outline, Zone, Tree and Scale. *)
let[@def] day_checks (c : day) : check list =
  let forests = forests_said c in
  [ { code = 11Z; holds_ = 101Z <= amount_of c.weather || 101Z <= amount_of c.zones || 21Z <= amount_of c.stock || 1_000_001Z <= marks_on c.area.parts + marks_all c.zones };
    { code = 12Z; holds_ = bad_land c.bands }; { code = 13Z; holds_ = bad_moment c.time || bad_order c.weather }; { code = 14Z; holds_ = bad_spot c.spot }; { code = 15Z; holds_ = bad_block c.block };
    { code = 16Z; holds_ = bad_sheets c.weather }; { code = 17Z; holds_ = lacks_cell c }; { code = 18Z; holds_ = bad_parts c.area.parts || bad_outlines c.zones };
    { code = 19Z; holds_ = bad_zones (names_of c.zones) || bad_zones (zones_with forests) }; { code = 20Z; holds_ = bad_forests forests }; { code = 21Z; holds_ = bad_scale c.scale } ]
