(* Section 2 of rule_3.md: on which side of the middle of an outline each place lies. Definition, and also the code. The sums of an outline and its centre are those of native/zones,
   and the nine sides those of section 5 in native/watershed_texts, all unchanged. *)
open Bigint
open Land_spec

(* [axis] is 0 for `centre` and 1 for `single`. The region is a list of watersheds, each with its outline. A place is a position or None. *)
type towns = { axis : t; region : outline list; places : Area_spec.corner option list }

(* The outline of the region has the parts of all of them, one after the other. *)
let[@def] rec joined (o : outline) (l : outline) : outline = match o with [] -> l | p :: r -> p :: joined r l
let[@def] rec all_parts (l : outline list) : outline = match l with [] -> [] | o :: r -> joined o (all_parts r)

(* The exact centre is X / 3A and Y / 3A. A place has the side that three A times its position has of X and Y, so nothing is divided and nothing is rounded. *)
let[@def] side_of (axis : t) (s : In_zones.Outline_spec.sums) (c : Area_spec.corner) : t =
  Side_spec.side_with axis s.In_zones.Outline_spec.mx s.In_zones.Outline_spec.my (3Z * s.In_zones.Outline_spec.a * c.Area_spec.x) (3Z * s.In_zones.Outline_spec.a * c.Area_spec.y)
(* A side and a reason: 0 known, 4 blank for a place that is not there, and 5 no answer for each place when the outline has no centre. *)
let[@def] town_side (axis : t) (s : In_zones.Outline_spec.sums) (p : Area_spec.corner option) : Cell_spec.cell =
  if s.In_zones.Outline_spec.a <= 0Z then Cell_spec.missing 5Z else match p with None -> Cell_spec.missing 4Z | Some c -> Cell_spec.known (side_of axis s c)
let[@def] rec sides_out (axis : t) (s : In_zones.Outline_spec.sums) (l : Area_spec.corner option list) (rest : t option list) : t option list =
  match l with [] -> rest | p :: r -> Cell_spec.put (town_side axis s p) (sides_out axis s r rest)
(* The centre in 10^-9 degree, two marks when there is none. A degree has 10^15 units. *)
let[@def] centre_shown (s : In_zones.Outline_spec.sums) : t option list =
  if s.In_zones.Outline_spec.a <= 0Z then [ None; None ]
  else let c = In_zones.Outline_spec.centre_of 1_000_000_000_000_000Z s in [ Some c.In_zones.Outline_spec.cx; Some c.In_zones.Outline_spec.cy ]
let[@def] towns_answer (q : towns) : t option list = let s = In_zones.Outline_spec.of_outline (Body_spec.zone_land (all_parts q.region)) in sides_out q.axis s q.places (centre_shown s)

(* {1 Refusals}  11 Argument, 12 Size and 13 Range. The first that holds is given. *)

let[@def] rec places_fit (l : Area_spec.corner option list) : bool = match l with [] -> true | p :: r -> (match p with None -> true | Some c -> is_place c) && places_fit r
let[@def] rec region_size (l : outline list) : t = match l with [] -> 0Z | o :: r -> land_size o + region_size r
let[@def] rec region_fits (l : outline list) : bool = match l with [] -> true | o :: r -> land_fits o && region_fits r
(* A region has one watershed at least, whose outline can be empty. Places do not count among the parts, rings and corners. *)
let[@def] towns_refusal (q : towns) : t =
  if not (in_ 0Z q.axis 1Z) then 11Z
  else if not (in_ 1Z (many q.region) 1_000_000Z) || 1_000_000Z < many q.places || 100_000_000Z < region_size q.region then 12Z
  else if not (region_fits q.region && places_fit q.places) then 13Z else 0Z
