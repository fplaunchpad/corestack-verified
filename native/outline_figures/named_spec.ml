(* Section 4 of rule_3.md: which waters or forests are named, and which lines and places are in an outline with a margin. Definition. What is in the wide outline is said by
   wide_spec.ml, and lean/wide proves that this is what the rule says of points. An area is a fraction and is rounded in the answer alone. *)
open Bigint
open Land_spec

(* [order] is 0 for `area` and 1 for `list`. A ridge is a list of parts, each a list of corners that are joined one to the next. A place is a position or None. *)
type named = { margin : t; round : t; order : t; least : t; top : t; unit_ : t; region : outline; polygons : outline list; ridges : part list; places : Area_spec.corner option list }

(* {1 The areas}  In cm2. *)

let[@def] region_with (q : named) : Wide_spec.widened = Wide_spec.region_of q.margin q.round q.region
let[@def] area_of (g : Wide_spec.widened) (o : outline) : Area_spec.fraction = Areas_spec.fit (Wide_spec.area_in g (Areas_spec.units ()) o)
let[@def] rec areas_of (g : Wide_spec.widened) (l : outline list) : Area_spec.fraction list = match l with [] -> [] | o :: r -> area_of g o :: areas_of g r

(* {1 The large ones, in their order} *)

(* A polygon: its area [amount] / [over], and its place in the list, from 1 on. *)
type feature = { amount : t; over : {d : t | 0Z < d}; place : t }
(* [f] is named before [g]. By `area` the larger one is, and of two that are equal the earlier in the list. By `list` the earlier one is. Two features of one list have different
   places, so what stands behind the places is for nothing but that there is an order of all features. *)
let[@def] larger (f : feature) (g : feature) : bool = g.amount * f.over < f.amount * g.over
let[@def] is_before (order : t) (f : feature) (g : feature) : bool =
  if order <> 1Z && larger f g then true
  else if order <> 1Z && larger g f then false
  else f.place < g.place || (f.place = g.place && (f.over < g.over || (f.over = g.over && f.amount < g.amount)))
let[@def] same (f : feature) (g : feature) : bool = f.amount = g.amount && f.over = g.over && f.place = g.place
(* Those with [least] cm2 or more, by the exact area. The first of [l] has the place [i]. *)
let[@def] rec large (least : t) (i : t) (l : Area_spec.fraction list) : feature list =
  match l with
  | [] -> []
  | f :: r -> if 0Z < f.Area_spec.d && least * f.Area_spec.d <= f.Area_spec.n then { amount = f.Area_spec.n; over = f.Area_spec.d; place = i } :: large least (i + 1Z) r else large least (i + 1Z) r
let[@def] rec insert (order : t) (f : feature) (l : feature list) : feature list = match l with [] -> [ f ] | g :: r -> if same f g then l else if is_before order f g then f :: l else g :: insert order f r
let[@def] rec in_order (order : t) (l : feature list) : feature list = match l with [] -> [] | f :: r -> insert order f (in_order order r)
let[@def] rec how_many (l : feature list) : t = match l with [] -> 0Z | _ :: r -> 1Z + how_many r
(* The [n]-th of them has the same area as the one behind it. *)
let[@def] rec is_cut (n : t) (l : feature list) : bool =
  match l with [] -> false | f :: r -> if n <= 0Z then false else if n = 1Z then (match r with [] -> false | g :: _ -> not (larger f g) && not (larger g f)) else is_cut (n - 1Z) r

(* {1 The answer} *)

(* The largest whole number that is at most a / b + 1/2. *)
let[@def] near (a : t) (b : t) : t = (2Z * a + b) / (2Z * b)
(* Of each of the first [n] its place, its area in cm2 and its area in [unit_], both nearest. *)
let[@def] rec first_out (n : t) (unit_ : t) (l : feature list) (rest : t option list) : t option list =
  match l with [] -> rest | f :: r -> if n <= 0Z then rest else Some f.place :: Some (near f.amount f.over) :: Some (near f.amount (f.over * unit_)) :: first_out (n - 1Z) unit_ r rest
let[@def] rec areas_out (l : Area_spec.fraction list) (rest : t option list) : t option list = match l with [] -> rest | f :: r -> Some (Areas_spec.nearest f) :: areas_out r rest
let[@def] one_if (b : bool) : t = if b then 1Z else 0Z
let[@def] rec ridges_out (g : Wide_spec.widened) (l : part list) (rest : t option list) : t option list = match l with [] -> rest | w :: r -> Some (one_if (Wide_spec.line_in g w)) :: ridges_out g r rest
(* A value and a reason: 0 known, and 4 blank for a place that is not there. *)
let[@def] place_cell (g : Wide_spec.widened) (p : Area_spec.corner option) : Cell_spec.cell = match p with None -> Cell_spec.missing 4Z | Some c -> Cell_spec.known (one_if (Wide_spec.place_in g c))
let[@def] rec places_out (g : Wide_spec.widened) (l : Area_spec.corner option list) : t option list = match l with [] -> [] | p :: r -> Cell_spec.put (place_cell g p) (places_out g r)
let[@def] smaller (a : t) (b : t) : t = if a < b then a else b
(* The number of the large ones, [cut], how many are named, these, the area of each polygon, and then the ridges and the places. *)
let[@def] told (q : named) (g : Wide_spec.widened) (areas : Area_spec.fraction list) (sorted : feature list) : t option list =
  Some (how_many sorted) :: Some (one_if (q.order = 0Z && is_cut q.top sorted)) :: Some (smaller q.top (how_many sorted))
  :: first_out q.top q.unit_ sorted (areas_out areas (ridges_out g q.ridges (places_out g q.places)))
let[@def] named_answer (q : named) : t option list =
  let g = region_with q in let areas = areas_of g q.polygons in told q g areas (in_order q.order (large q.least 1Z areas))

(* {1 Refusals}  11 Argument, 12 Size and 13 Range. The first that holds is given. *)

(* A ridge itself is no part. *)
let[@def] rec ridges_size (l : part list) : t = match l with [] -> 0Z | w :: r -> part_size w + ridges_size r
let[@def] rec ridges_fit (l : part list) : bool = match l with [] -> true | w :: r -> part_fits w && ridges_fit r
(* The corners of a piece are a corner of the outline and a corner of the margin away, and of these the ones farthest to the four sides are the margin away. *)
let[@def] corner_wide (m : t) (c : Area_spec.corner) : bool =
  is_place { Area_spec.x = c.Area_spec.x - m; y = c.Area_spec.y - m } && is_place { Area_spec.x = c.Area_spec.x + m; y = c.Area_spec.y + m }
let[@def] rec ring_wide (m : t) (r : ring) : bool = match r with [] -> true | c :: s -> corner_wide m c && ring_wide m s
let[@def] rec part_wide (m : t) (p : part) : bool = match p with [] -> true | r :: s -> ring_wide m r && part_wide m s
let[@def] rec land_wide (m : t) (o : outline) : bool = match o with [] -> true | p :: s -> part_wide m p && land_wide m s
let[@def] named_refusal (q : named) : t =
  if not (in_ 0Z q.margin 10_000_000_000_000Z && in_ 1Z q.round 64Z && in_ 0Z q.order 1Z && in_ 1Z q.least 100_000_000_000_000_000Z && in_ 0Z q.top 1_000_000Z && in_ 1Z q.unit_ 1_000_000_000Z) then 11Z
  else if 1_000_000Z < many q.polygons || 1_000_000Z < many q.ridges || 1_000_000Z < many q.places || 100_000_000Z < land_size q.region + Towns_spec.region_size q.polygons + ridges_size q.ridges then 12Z
  else if not (land_wide q.margin q.region && Towns_spec.region_fits q.polygons && ridges_fit q.ridges && Towns_spec.places_fit q.places) then 13Z else 0Z
