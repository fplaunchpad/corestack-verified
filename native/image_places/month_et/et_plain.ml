(* The hand-over to native/image_chains_2/month a second time: the place, the cells and what is refused. Of the definition only the types of the question are used. The number of a
   cell in a block is said by the second statement of ../day, and what is wrong with scenes, trees and the scale by those of month and of native/stored_forest. *)
open Bigint
open Plain
open Common_plain
open Asked_spec
open Pet_asked
open Day_asked
open Et_asked

(* {1 The place}  In billionths of a cell, counted from the centre of the first column to the east and from that of the first row to the south. This centre is half a cell from the
   side of the grid, which is at 180 degrees west and at 90 degrees north. *)

let[@def] cells_long (c : et) : t = if c.degree then 1Z else 4Z
let[@def] from_west (c : et) : t = cells_long c * (180_000_000_000Z + c.x) - 500_000_000Z
let[@def] from_north (c : et) : t = cells_long c * (90_000_000_000Z - c.y) - 500_000_000Z
let[@def] west_cell (c : et) : t = from_west c / 1_000_000_000Z
let[@def] north_cell (c : et) : t = from_north c / 1_000_000_000Z
let[@def] to_east (c : et) : t = from_west c - 1_000_000_000Z * west_cell c
let[@def] to_south (c : et) : t = from_north c - 1_000_000_000Z * north_cell c

(* {1 The cells} *)

(* The cells of GLDAS on which a cell stands, each by its way to the east and to the south from the first of them. *)
type step = { east_by : t; south_by : t }
let[@def] row_of_steps (south_by : t) (l : step list) : step list = { east_by = 0Z; south_by } :: { east_by = 1Z; south_by } :: { east_by = 2Z; south_by } :: { east_by = 3Z; south_by } :: l
let[@def] steps (c : et) : step list = if c.degree then row_of_steps 0Z (row_of_steps 1Z (row_of_steps 2Z (row_of_steps 3Z []))) else [ { east_by = 0Z; south_by = 0Z } ]
let[@def] number_there (c : et) (l : t option list) (is_right : bool) (is_lower : bool) (p : step) : t option =
  let column = if is_right then west_cell c + 1Z else west_cell c in let row = if is_lower then north_cell c + 1Z else north_cell c in let wide = if c.degree then 4Z else 1Z in
  Day_plain.number_at c.block l (wide * column + p.east_by) (wide * row + p.south_by)
let[@def] rec quantities_there (c : et) (p : step) (l : t option list list) : four list =
  match l with
  | [] -> []
  | v :: r -> { lower_left = number_there c v false true p; lower_right = number_there c v true true p; upper_left = number_there c v false false p; upper_right = number_there c v true false p } :: quantities_there c p r
let[@def] rec all_steps (c : et) (l : t option list list) (n : step list) : four list list = match n with [] -> [] | p :: r -> quantities_there c p l :: all_steps c l r
let[@def] rec weathers_there (c : et) (l : sheets list) : Chain_spec.weather list = match l with [] -> [] | i :: r -> { Chain_spec.given_at = i.at; layers = all_steps c i.stored (steps c) } :: weathers_there c r
(* The question that month is asked. *)
let[@def] handed (c : et) : Chain_spec.chain =
  { Chain_spec.way = c.way; w2 = c.w2; w3 = c.w3; w4 = c.w4; w5 = c.w5; how = c.how; to_right = to_east c; upward = 1_000_000_000Z - to_south c; leave = c.leave; scale = c.scale;
    side = (if c.degree then 4Z else 1Z); scenes = c.scenes; weathers = weathers_there c c.weather; stored = c.stored }

(* {1 What is wrong} *)

let[@def] rec odd_sheets (l : sheets list) : bool = match l with [] -> false | i :: r -> odd_sheets r || Plain_month.odd_moment i.at || (match r with [] -> false | n :: _ -> n.at <= i.at)
let[@def] far_spot (c : et) : bool = outside (-180_000_000_000Z) c.x 180_000_000_000Z || outside (-60_000_000_000Z) c.y 60_000_000_000Z
(* A cell of a whole degree is there when the first and the last of its 16 are. *)
let[@def] lacks (c : et) (column : t) (row : t) : bool =
  if c.degree then not (Day_plain.in_block c.block (4Z * column) (4Z * row)) || not (Day_plain.in_block c.block (4Z * column + 3Z) (4Z * row + 3Z)) else not (Day_plain.in_block c.block column row)
let[@def] lacks_cell (c : et) : bool =
  let k = west_cell c in let r = north_cell c in let right = 1Z <= to_east c in let down = 1Z <= to_south c in
  lacks c k r || (right && lacks c (k + 1Z) r) || (down && lacks c k (r + 1Z)) || (right && down && lacks c (k + 1Z) (r + 1Z))
(* Size, Scene, Time, Position, Block, Weather, Cells, Tree and Scale. *)
let[@def] et_checks (c : et) (trees : tree list) : check list =
  [ { code = 13Z; holds_ = 401Z <= Plain_range.amount_of c.scenes || 5_001Z <= Plain_range.amount_of c.weather }; { code = 14Z; holds_ = Plain_range.bad_scene (Plain_month.all_seen_at (handed c) c.scenes) };
    { code = 15Z; holds_ = Plain_month.odd_scene c.scenes || odd_sheets c.weather }; { code = 16Z; holds_ = far_spot c }; { code = 17Z; holds_ = Day_plain.bad_block c.block };
    { code = 18Z; holds_ = Day_plain.bad_sheets c.weather }; { code = 19Z; holds_ = lacks_cell c }; { code = 20Z; holds_ = Plain_month.odd_trees trees }; { code = 21Z; holds_ = Plain_range.bad_scale c.scale } ]
