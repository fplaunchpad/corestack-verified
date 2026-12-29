(* The questions of sections 2 to 12, the reason why one is refused, and the answer to one that is not. Definition. *)
open Bigint
open Basic_spec
open Outline_spec
open Grid_spec
open Land_spec
open Join_spec
open Years_spec
open Series_spec
open Profile_spec
open Small_spec

type grid = { by_parts : bool; fill : bool; side : t; least_part : t; land_ : outline }
type joining = { outer : bool; refuse : bool; latest : bool; first_table : table; others : table option list }
type green = { closed : bool; first_day : t; last_day : t; drop : t list; dates : date list }
type question =
  | Cells of grid
  | Crops of t * t list * t option list list
  | Tables of joining
  | Pixel of t * t * t * t
  | Years of bool * tie * t * t option list list
  | Soil of t list * t option list * t option list
  | Greenness of green
  | Fires of t * t * fire list
  | Profile of letters
  | Dry of t option
  | Slope of tangent option

(* {1 Refusals}  A reason is its section and its place in the list of the section: 20 is the first of section 2, and 101 the second of section 10. Two of
   them have a place in the input as well, which comes second. An empty list: the question is not refused. *)

let[@def] cells_refusal (g : grid) : t list =
  if 100_000_000Z < 1Z + parts_long g.land_ then [ 20Z ]
  else if not (from_to 1Z g.side 1_000_000_000_000_000Z) then [ 21Z ]
  else if not (from_to 1Z g.least_part 1_000Z) then [ 22Z ]
  else if not (outline_right g.land_) then [ 23Z ]
  else if 10_000_000Z < cells_of_all g.side (shapes_of g.by_parts g.fill g.land_) then [ 24Z ]
  else []
let[@def] crops_refusal (over : t) (crops : t list) (cells : t option list list) : t list =
  if 10_000_000Z < long_ cells || 1_000_000_000Z < all_long cells then [ 30Z ]
  else if not (from_to 0Z over 1_000Z) then [ 31Z ]
  else if not (all_from_to 1Z 13Z crops) then [ 32Z ]
  else if not (rows_from_to 1Z 13Z cells) then [ 33Z ]
  else []
let[@def] tables_refusal (j : joining) : t list =
  if 100Z < long_ j.others || table_long j.first_table || tables_long j.others then [ 40Z ]
  else if not (all_apart j.first_table.columns && tables_apart j.others) then [ 41Z ]
  else if not (lines_filled (long_ j.first_table.columns) j.first_table.lines && tables_filled j.others) then [ 42Z ]
  else
    let twice = if j.refuse then first_twice 1Z j.others else 0Z in
    if twice <> 0Z then [ 43Z; twice ] else if too_many j.outer (beginnings j.first_table.lines) j.others then [ 44Z ] else []
let[@def] pixel_refusal (a : t) (b : t) (d : t) (e : t) : t list =
  if not (all_from_to (-1_000_000_000_000_000Z) 1_000_000_000_000_000Z [ a; b; d; e ]) then [ 50Z ] else if flat_area a b d e = 0Z then [ 51Z ] else []
let[@def] years_refusal (years : t) (pixels : t option list list) : t list =
  if not (from_to 1Z years 100Z) then [ 60Z ] else if not (rows_from_to 1Z 13Z pixels) then [ 61Z ] else []
let[@def] soil_refusal (wanted : t list) (l : t option list) (m : t option list) : t list =
  if 1_000_000_000Z < long_ l || 1_000_000_000Z < long_ m then [ 70Z ]
  else if long_ l <> long_ m then [ 71Z ]
  else if not (all_from_to 1Z 13Z wanted) then [ 72Z ]
  else if not (known_from_to 1Z 13Z m) then [ 73Z ]
  else if not (known_from_to (-1_000_000_000_000Z) 1_000_000_000_000Z l) then [ 74Z ]
  else []
let[@def] rec days_right (l : date list) : bool = match l with [] -> true | x :: rest -> from_to (-1_000_000Z) x.day 1_000_000Z && days_right rest
let[@def] rec ndvi_right (l : date list) : bool = match l with [] -> true | x :: rest -> maybe_from_to (-10_000Z) x.ndvi 10_000Z && ndvi_right rest
let[@def] rec weights_right (l : date list) : bool = match l with [] -> true | x :: rest -> maybe_from_to 0Z x.weight 100Z && weights_right rest
let[@def] green_refusal (g : green) : t list =
  if 100_000Z < long_ g.dates || 1_000Z < long_ g.drop then [ 80Z ]
  else if not (all_from_to (-1_000_000Z) 1_000_000Z [ g.first_day; g.last_day ]) || g.last_day < g.first_day then [ 81Z ]
  else if not (days_right g.dates) then [ 82Z ]
  else if not (ndvi_right g.dates) then [ 83Z ]
  else if not (weights_right g.dates && all_from_to 0Z 100Z g.drop) then [ 84Z ]
  else []
let[@def] rec insides_right (l : fire list) : bool = match l with [] -> true | x :: rest -> from_to 1Z x.inside 1_000_000Z && insides_right rest
let[@def] fire_right (x : fire) : bool = maybe_from_to 0Z x.power 600_000_000Z && maybe_from_to 0Z x.peak 10_000_000Z && maybe_from_to 0Z x.days 21_960Z
let[@def] rec fires_right (l : fire list) : bool = match l with [] -> true | x :: rest -> fire_right x && fires_right rest
let[@def] fires_refusal (years : t) (least_days : t) (l : fire list) : t list =
  if 1_000_000Z < long_ l then [ 90Z ]
  else if not (from_to 1Z years 60Z) then [ 91Z ]
  else if not (from_to 0Z least_days 1_000_000Z) then [ 92Z ]
  else if not (insides_right l) then [ 93Z ]
  else if not (fires_right l) then [ 94Z ]
  else []
let[@def] profile_refusal (text : letters) : t list =
  if 10_000Z < long_ text then [ 100Z ] else match first_fault 1Z (forms (pieces text)) with Sound -> [] | Faulty (why, place) -> [ 100Z + why; place ]
let[@def] dry_refusal (c : t option) : t list = if maybe_from_to 0Z c 10_000Z then [] else [ 110Z ]
let[@def] slope_refusal (x : tangent option) : t list = match x with None -> [] | Some x -> if slope_right x then [] else [ 120Z ]

let[@def] refusal (q : question) : t list =
  match q with
  | Cells g -> cells_refusal g
  | Crops (over, crops, cells) -> crops_refusal over crops cells
  | Tables j -> tables_refusal j
  | Pixel (a, b, d, e) -> pixel_refusal a b d e
  | Years (_, _, years, pixels) -> years_refusal years pixels
  | Soil (wanted, l, m) -> soil_refusal wanted l m
  | Greenness g -> green_refusal g
  | Fires (years, least_days, l) -> fires_refusal years least_days l
  | Profile text -> profile_refusal text
  | Dry c -> dry_refusal c
  | Slope x -> slope_refusal x

(* {1 Answers} *)

let[@def] answer (q : question) : t list =
  match q with
  | Cells g -> cells_answer g.by_parts g.fill g.side g.least_part g.land_
  | Crops (over, crops, cells) -> crops_answer over crops cells
  | Tables j -> joined_answer j.outer j.latest j.first_table j.others
  | Pixel (a, b, d, e) -> [ pixel_answer a b d e ]
  | Years (skip, tie, _, pixels) -> years_answer skip tie pixels
  | Soil (wanted, l, m) -> soil_answer wanted l m
  | Greenness g -> green_answer g.closed g.first_day g.last_day g.drop g.dates
  | Fires (years, least_days, l) -> fires_answer years least_days l
  | Profile text -> profile_answer (forms (pieces text))
  | Dry c -> maybe_written (match c with None -> None | Some c -> Some (dry_number c)) []
  | Slope x -> maybe_written (match x with None -> None | Some x -> Some (gradient x)) []
