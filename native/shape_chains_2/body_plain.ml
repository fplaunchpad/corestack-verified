(* Section 5 of rule_2.md a second time, from the places of the answer. The centre is what is nearest to the sums over the sides, the box around the outline is a question for each two
   corners, the scales are what is nearest to the formulas of zones/real_spec.ml, the exact area is compared as a fraction, and the pixels are those that plain_maps.ml of
   native/shapes puts together. Of the definition nothing is used but the types of the format, handed.ml and [shape_land]. The cells of cell_spec.ml, of which an area is the sum,
   are shared too. [a] are the values of the answer behind the 0. *)
open Bigint
open Land_spec
open In_places
open Handed
open Plain
open Villages_plain
open Body_spec

(* {1 The outline has scales} *)

let[@def] rec corners_in (r : Form_spec.corner list) (l : Form_spec.corner list) : Form_spec.corner list = match r with [] -> l | c :: s -> c :: corners_in s l
let[@def] rec corners_in_part (p : Form_spec.corner list list) (l : Form_spec.corner list) : Form_spec.corner list = match p with [] -> l | r :: s -> corners_in r (corners_in_part s l)
let[@def] rec all_corners (o : Form_spec.outline) : Form_spec.corner list = match o with [] -> [] | p :: s -> corners_in_part p (all_corners s)
(* [d] is more than 2 degrees to the east or to the north of [c]. *)
let[@def] is_beyond (c : Form_spec.corner) (d : Form_spec.corner) : bool =
  of_int c.Form_spec.x + 2_000_000_000_000_000Z < of_int d.Form_spec.x || of_int c.Form_spec.y + 2_000_000_000_000_000Z < of_int d.Form_spec.y
let[@def] rec one_beyond (c : Form_spec.corner) (l : Form_spec.corner list) : bool = match l with [] -> false | d :: s -> one_beyond c s || is_beyond c d
let[@def] rec some_beyond (k : Form_spec.corner list) (l : Form_spec.corner list) : bool = match k with [] -> false | c :: s -> some_beyond s l || one_beyond c l
(* The number nearest to 10^9 X / (3 A 10^15), or the same for Y. *)
let[@def] middle (o : Form_spec.outline) (axis : t) : t = Real_spec.nearest (1_000_000_000Z * land_total axis o) (3Z * land_total 0Z o * 1_000_000_000_000_000Z)
let[@def] has_scales (o : Form_spec.outline) : bool =
  0Z < land_total 0Z o && not (outside (-180_000_000_000Z) (middle o 1Z) 180_000_000_000Z) && not (outside (-60_000_000_000Z) (middle o 2Z) 60_000_000_000Z)
  && not (let l = all_corners o in some_beyond l l)

(* {1 The millimetres in a degree}  at the latitude [y] in 10^-9 degree. [r] is the whole root of the number that native/zones calls `shrink`. *)

let[@def] whole_root (n : t) : t = if 0Z <= n then In_zones.Zone.root_of n else 0Z
let[@def] are_scales (y : t) (kx : t option) (ky : t option) : bool =
  let r = whole_root (Real_spec.shrink y * Real_spec.one ()) in
  match kx, ky with Some kx, Some ky -> is_nearest (Real_spec.east_above y) (Real_spec.east_below r) kx && is_nearest (Real_spec.north_above ()) (Real_spec.north_below y r) ky | _ -> false

(* {1 The answer} *)

(* The pixels of a map with the margin [g]: a body of 0 square centimetres is below 1, so that [g] is always taken. *)
let[@def] with_margin (p : pond) (kx : t) (ky : t) (g : t) : In_shapes.Map_spec.body =
  { In_shapes.Map_spec.kx; ky; size = 0Z; In_shapes.Map_spec.grow = g; In_shapes.Map_spec.small = 1Z; take = (if p.touched = 1Z then In_shapes.Map_spec.Touched else In_shapes.Map_spec.Centre) }
let[@def] is_map (b : In_shapes.Map_spec.body) (o : In_shapes.Shape_spec.outline) (m : In_shapes.Map_spec.map) (best : t option) (taken : t option) (known : t option) : bool =
  let l = In_shapes.Plain_maps.taken_values b o m 0Z m.In_shapes.Map_spec.rows in let k = In_shapes.Plain_maps.known_ones l in
  (match In_shapes.Plain_maps.greatest k, best with None, None -> true | Some v, Some w -> v = w | _ -> false) && is_value taken (In_shapes.Plain.amount l) && is_value known (In_shapes.Plain.amount k)
(* The area is [n] of [d] parts of a square centimetre: compared with `small` as it is, and given out as the nearest whole number. *)
let[@def] body_told (p : pond) (a : t option list) : bool =
  match a with
  | best :: taken :: known :: best' :: taken' :: known' :: area :: g :: east :: north :: kx :: ky :: [] ->
    let l = land_of p.land_ in let o = shape_land p.land_ in
    near_to l 1Z east && near_to l 2Z north && are_scales (middle l 2Z) kx ky
    && (match area, g, kx, ky with
        | Some area, Some g, Some kx, Some ky ->
          let f = In_shapes.Cell_spec.area_sum In_shapes.Shape_spec.Odd None (In_shapes.Cell_spec.cells_of o) in
          let n = kx * ky * f.In_shapes.Cell_spec.n in let d = 100_000_000_000_000_000_000_000_000_000_000Z * f.In_shapes.Cell_spec.d in
          is_nearest n d area && g = (if n < p.small_ * d then p.grow else 0Z)
          && is_map (with_margin p kx ky g) o p.order best taken known && is_map (with_margin p kx ky g) o p.catchment best' taken' known'
        | _ -> false)
  | _ -> false

(* {1 Refusals} *)

let[@def] body_words_bad (p : pond) : bool = outside 0Z p.grow 1_000_000Z || outside 0Z p.small_ 100_000_000_000_000_000Z || outside 0Z p.touched 1Z
let[@def] rec long (r : t option list) : t = match r with [] -> 0Z | _ :: s -> long s + 1Z
let[@def] rec all_pixels (l : t option list list) : t = match l with [] -> 0Z | r :: s -> all_pixels s + long r
(* Two neighbouring rows have different lengths. *)
let[@def] rec is_ragged (l : t option list list) : bool = match l with [] -> false | r :: s -> is_ragged s || (match s with [] -> false | q :: _ -> long q <> long r)
let[@def] body_too_much (p : pond) : bool =
  100_000_000Z < Land_plain.things_of p.land_ || 1_000_000_000Z < all_pixels p.order.In_shapes.Map_spec.rows + all_pixels p.catchment.In_shapes.Map_spec.rows
  || is_ragged p.order.In_shapes.Map_spec.rows || is_ragged p.catchment.In_shapes.Map_spec.rows
let[@def] rec value_far (r : t option list) : bool = match r with [] -> false | v :: s -> value_far s || (match v with None -> false | Some v -> outside (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z)
let[@def] rec some_value_far (l : t option list list) : bool = match l with [] -> false | r :: s -> some_value_far s || value_far r
let[@def] map_far (m : In_shapes.Map_spec.map) : bool =
  Land_plain.is_far { Area_spec.x = m.In_shapes.Map_spec.x0; y = m.In_shapes.Map_spec.y0 } || outside 1Z m.In_shapes.Map_spec.dx 1_000_000_000_000_000Z || outside 1Z m.In_shapes.Map_spec.dy 1_000_000_000_000_000Z
  || some_value_far m.In_shapes.Map_spec.rows
let[@def] body_out_of_range (p : pond) : bool = Land_plain.some_far p.land_ || map_far p.order || map_far p.catchment
let[@def] no_centre (p : pond) : bool = not (has_scales (land_of p.land_))
