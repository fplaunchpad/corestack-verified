(* Section 5 of rule_2.md: the largest stream order and the largest catchment at a water body. Definition. The centre of an outline and the millimetres in a degree there are those of
   native/zones, the points and the area of an outline and the pixels of a map those of native/shapes, all unchanged. Each of them has a type of its own for an outline: the same
   lists of the same numbers. *)
open Bigint
open Land_spec

(* [touched] is 0 for `centre` and 1 for `touched`. *)
type pond = { grow : t; small_ : t; touched : t; land_ : outline; order : In_shapes.Map_spec.map; catchment : In_shapes.Map_spec.map }

(* {1 The outline as native/zones and native/shapes have it} *)

let[@def] rec zone_ring (r : ring) : In_zones.Outline_spec.ring = match r with [] -> [] | c :: s -> { In_zones.Outline_spec.x = c.Area_spec.x; y = c.Area_spec.y } :: zone_ring s
let[@def] rec zone_part (p : part) : In_zones.Outline_spec.part = match p with [] -> [] | r :: s -> zone_ring r :: zone_part s
let[@def] rec zone_land (o : outline) : In_zones.Outline_spec.part list = match o with [] -> [] | p :: s -> zone_part p :: zone_land s
let[@def] rec shape_ring (r : ring) : In_shapes.Shape_spec.ring = match r with [] -> [] | c :: s -> { In_shapes.Shape_spec.x = c.Area_spec.x; y = c.Area_spec.y } :: shape_ring s
let[@def] rec shape_part (p : part) : In_shapes.Shape_spec.part = match p with [] -> [] | r :: s -> shape_ring r :: shape_part s
let[@def] rec shape_land (o : outline) : In_shapes.Shape_spec.outline = match o with [] -> [] | p :: s -> shape_part p :: shape_land s

(* {1 Step 1, the scales}  The centre in 10^-9 degree, and the millimetres in a degree to the east and to the north at its latitude. A degree has 10^15 units. *)

type scaled = { east : t; north : t; kx : t; ky : t }
let[@def] scales_of (o : outline) : scaled option =
  let l = zone_land o in let s = In_zones.Outline_spec.of_outline l in
  if s.In_zones.Outline_spec.a <= 0Z then None
  else
    let c = In_zones.Outline_spec.centre_of 1_000_000_000_000_000Z s in
    if not (In_zones.Outline_spec.centre_in c) || not (In_zones.Outline_spec.narrow 1_000_000_000_000_000Z (In_zones.Outline_spec.all_box In_zones.Outline_spec.Nothing l)) then None
    else let k = In_zones.Zone.scales c.In_zones.Outline_spec.cy in Some { east = c.In_zones.Outline_spec.cx; north = c.In_zones.Outline_spec.cy; kx = k.In_zones.Zone_spec.east; ky = k.In_zones.Zone_spec.north }

(* {1 Step 2, the exact area}  A fraction of square units. A square degree has 10^30 of them and [kx] [ky] / 100 square centimetres. *)

let[@def] field (o : outline) : In_shapes.Cell_spec.fraction = In_shapes.Cell_spec.area_sum In_shapes.Shape_spec.Odd None (In_shapes.Cell_spec.cells_of (shape_land o))
(* The whole square centimetres in it. A whole number is above the exact area just when it is above this one: [size_told] of body_laws.ml. *)
let[@def] whole_cm2 (kx : t) (ky : t) (f : In_shapes.Cell_spec.fraction) : t = kx * ky * f.In_shapes.Cell_spec.n / (100_000_000_000_000_000_000_000_000_000_000Z * f.In_shapes.Cell_spec.d)

(* {1 Step 3, the pixels} *)

let[@def] asked_body (p : pond) (k : scaled) (size : t) : In_shapes.Map_spec.body =
  { In_shapes.Map_spec.kx = k.kx; ky = k.ky; size; grow = p.grow; small = p.small_; take = (if p.touched = 0Z then In_shapes.Map_spec.Centre else In_shapes.Map_spec.Touched) }
(* The largest value, how many pixels are taken and how many of them have a value, in front of [rest]. *)
let[@def] found_out (f : In_shapes.Map_spec.found) (rest : t option list) : t option list = f.In_shapes.Map_spec.best :: Some f.In_shapes.Map_spec.taken :: Some f.In_shapes.Map_spec.known :: rest
let[@def] body_answer (p : pond) : t option list =
  match scales_of p.land_ with
  | None -> []
  | Some k ->
    let f = field p.land_ in let b = asked_body p k (whole_cm2 k.kx k.ky f) in let o = shape_land p.land_ in
    found_out (In_shapes.Map_spec.map_found b o p.order) (found_out (In_shapes.Map_spec.map_found b o p.catchment)
      [ Some (In_shapes.Cell_spec.in_cm2 k.kx k.ky f); Some (In_shapes.Map_spec.margin b); Some k.east; Some k.north; Some k.kx; Some k.ky ])

(* {1 Refusals}  Section 7. *)

let[@def] rec pixels (l : t option list list) : t = match l with [] -> 0Z | r :: s -> many r + pixels s
let[@def] rec all_long (n : t) (l : t option list list) : bool = match l with [] -> true | r :: s -> many r = n && all_long n s
let[@def] is_even (l : t option list list) : bool = match l with [] -> true | r :: s -> all_long (many r) s
let[@def] rec row_fits (r : t option list) : bool = match r with [] -> true | v :: s -> (match v with None -> true | Some v -> in_ (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z) && row_fits s
let[@def] rec rows_fit (l : t option list list) : bool = match l with [] -> true | r :: s -> row_fits r && rows_fit s
let[@def] map_fits (m : In_shapes.Map_spec.map) : bool =
  is_place { Area_spec.x = m.In_shapes.Map_spec.x0; y = m.In_shapes.Map_spec.y0 } && in_ 1Z m.In_shapes.Map_spec.dx 1_000_000_000_000_000Z && in_ 1Z m.In_shapes.Map_spec.dy 1_000_000_000_000_000Z
  && rows_fit m.In_shapes.Map_spec.rows
(* 11 Argument, 12 Size, 13 Range and 14 Centre. The first that holds is given. *)
let[@def] body_refusal (p : pond) : t =
  if not (in_ 0Z p.grow 1_000_000Z && in_ 0Z p.small_ 100_000_000_000_000_000Z && in_ 0Z p.touched 1Z) then 11Z
  else if 100_000_000Z < land_size p.land_ || 1_000_000_000Z < pixels p.order.In_shapes.Map_spec.rows + pixels p.catchment.In_shapes.Map_spec.rows
          || not (is_even p.order.In_shapes.Map_spec.rows) || not (is_even p.catchment.In_shapes.Map_spec.rows) then 12Z
  else if not (land_fits p.land_ && map_fits p.order && map_fits p.catchment) then 13Z
  else match scales_of p.land_ with None -> 14Z | Some _ -> 0Z
