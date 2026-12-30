(* The hand-over to native/image_chains_2/month: the place between four cells from the longitude and the latitude, the cells of the weather from the block, and what is refused.
   Definition, and also the code. The place and the stored number of a cell are those of ../day, and the figures are those of month. *)
open Bigint
open Word_spec
open Asked_spec
open Pet_asked
open Day_asked
open Place_spec
open Et_asked

(* {1 The place}  In parts of a cell [right] / 2 x 10^9 and [down] / 2 x 10^9 are left over. Both are even, so billionths say them without a rest. *)

let[@def] billion (u : unit) : t = 1_000_000_000Z
let[@def] cells_in_degree (c : et) : t = if c.degree then 1Z else 4Z
let[@def] spread_at (c : et) : spread = spread_of (cells_in_degree c) { x = c.x; y = c.y; under = billion () }
let[@def] to_right (s : spread) : t = s.right / 2Z
let[@def] upward (s : spread) : t = billion () - s.down / 2Z

(* {1 The cells}  With `degree` a cell stands on 4 by 4 cells of GLDAS, and [j] from 0 to 15 is one of them, row by row from the north-west. With `quarter` it is the cell itself. *)

let[@def] side_of (c : et) : t = if c.degree then 4Z else 1Z
let[@def] part_of (c : et) (l : t option list) (column : t) (row : t) (j : t) : t option =
  if c.degree then stored_at c.block l (4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z) else stored_at c.block l column row
let[@def] four_of (c : et) (s : spread) (j : t) (l : t option list) : four =
  { lower_left = part_of c l s.left (s.upper + 1Z) j; lower_right = part_of c l (s.left + 1Z) (s.upper + 1Z) j; upper_left = part_of c l s.left s.upper j; upper_right = part_of c l (s.left + 1Z) s.upper j }
(* One layer has number [j] of each corner for all quantities. *)
let[@def] rec layer_of (c : et) (s : spread) (j : t) (l : t option list list) : four list = match l with [] -> [] | v :: r -> let f = four_of c s j v in f :: layer_of c s j r
let[@def] rec layers_of (c : et) (s : spread) (l : t option list list) (j : t) (n : t) : four list list = if n <= j then [] else let v = layer_of c s j l in v :: layers_of c s l (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
let[@def] rec weathers_of (c : et) (s : spread) (l : sheets list) : Chain_spec.weather list =
  match l with [] -> [] | i :: r -> let layers = layers_of c s i.stored 0Z (side_of c * side_of c) in { Chain_spec.given_at = i.at; layers } :: weathers_of c s r
(* The question of month. *)
let[@def] chain_of (c : et) : Chain_spec.chain =
  let s = spread_at c in
  { Chain_spec.way = c.way; w2 = c.w2; w3 = c.w3; w4 = c.w4; w5 = c.w5; how = c.how; to_right = to_right s; upward = upward s; leave = c.leave; scale = c.scale; side = side_of c; scenes = c.scenes;
    weathers = weathers_of c s c.weather; stored = c.stored }

(* {1 Which questions are refused} *)

let[@def] rec sheets_timed (last : t) (l : sheets list) : bool = match l with [] -> true | i :: r -> last < i.at && Means_spec.moment_in i.at && sheets_timed i.at r
let[@def] is_on_earth (c : et) : bool = Range_spec.in_ (-180_000_000_000Z) c.x 180_000_000_000Z && Range_spec.in_ (-60_000_000_000Z) c.y 60_000_000_000Z
(* A cell of the grid that is used: with `degree` all its 16 cells are in the block. *)
let[@def] has_whole (c : et) (column : t) (row : t) : bool =
  if c.degree then has_cell c.block (4Z * column) (4Z * row) && has_cell c.block (4Z * column + 3Z) (4Z * row + 3Z) else has_cell c.block column row
(* The cells with a weight above 0. *)
let[@def] has_all (c : et) (s : spread) : bool =
  let k = s.left in let r = s.upper in let right = s.right <> 0Z in let down = s.down <> 0Z in
  has_whole c k r && (not right || has_whole c (k + 1Z) r) && (not down || has_whole c k (r + 1Z)) && (not (right && down) || has_whole c (k + 1Z) (r + 1Z))
(* 13 Size, 14 Scene, 15 Time, 16 Position, 17 Block, 18 Weather, 19 Cells, 20 Tree and 21 Scale, the first that holds, and 0 for none. *)
let[@def] refusal (c : et) (trees : tree list) : t =
  if not (many c.scenes <= 400Z && many c.weather <= 5_000Z) then 13Z else if not (Range_spec.scenes_in (Means_spec.pixels_of (chain_of c) c.scenes)) then 14Z
  else if not (Means_spec.scenes_timed c.scenes && sheets_timed (-1Z) c.weather) then 15Z else if not (is_on_earth c) then 16Z else if not (block_in_grid c.block) then 17Z
  else if not (Day_spec.all_weather c.weather) then 18Z else if not (has_all c (spread_at c)) then 19Z else if not (Range_spec.forests_in (Means_spec.forest_of trees)) then 20Z
  else if not (Range_spec.scale_in c.scale) then 21Z else 0Z
