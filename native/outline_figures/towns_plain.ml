(* Section 2 of rule_3.md a second time, from the places of the answer. The outlines of the watersheds are not put together: their sums are added up. Which side a place has is said
   by the four directions that are in its name. Of the definition nothing is used but the types of the format and handed.ml. [a] are the values of the answer behind the 0. *)
open Bigint
open Land_spec
open Handed
open Plain
open Villages_plain
open Towns_spec

(* {1 The middle of a region}  [axis] is 0 for the area, 1 for the longitude and 2 for the latitude, as in villages_plain.ml of native/shape_chains. *)

let[@def] rec region_total (axis : t) (l : outline list) : t = match l with [] -> 0Z | o :: r -> region_total axis r + land_total axis (land_of o)
let[@def] is_centre_of (l : outline list) (east : t option) (north : t option) : bool =
  let a = region_total 0Z l in
  if a < 1Z then no_value east && no_value north
  else match east, north with
    | Some x, Some y -> is_nearest (1_000_000_000Z * region_total 1Z l) (3Z * a * 1_000_000_000_000_000Z) x && is_nearest (1_000_000_000Z * region_total 2Z l) (3Z * a * 1_000_000_000_000_000Z) y
    | _ -> false

(* {1 The side of a place}  [east] and [north] say how far it is from the middle, 3 A times: 0 is at the middle, and below 0 is to the west or south. The sides 8, 1 and 2 have north
   in their name, 4, 5 and 6 south, 2, 3 and 4 east, and 6, 7 and 8 west. *)

let[@def] one_of (v : t) (i : t) (j : t) (k : t) : bool = v = i || v = j || v = k
let[@def] both_or_none (b : bool) (c : bool) : bool = if b then c else not c
let[@def] is_side (single : bool) (east : t) (north : t) (v : t) : bool =
  if not single && (east = 0Z || north = 0Z) then v = 0Z
  else 0Z <= v && v <= 8Z && both_or_none (one_of v 8Z 1Z 2Z) (0Z < north) && both_or_none (one_of v 4Z 5Z 6Z) (north < 0Z) && both_or_none (one_of v 2Z 3Z 4Z) (0Z < east) && both_or_none (one_of v 6Z 7Z 8Z) (east < 0Z)
let[@def] is_place_side (q : towns) (p : Area_spec.corner option) (v : t option) (reason : t) : bool =
  let a = region_total 0Z q.region in
  if a < 1Z then no_value v && reason = 5Z
  else match p with
    | None -> no_value v && reason = 4Z
    | Some c -> reason = 0Z && (match v with None -> false | Some v -> is_side (q.axis = 1Z) (3Z * a * c.Area_spec.x - region_total 1Z q.region) (3Z * a * c.Area_spec.y - region_total 2Z q.region) v)

(* {1 The answer}  Two values for each place, and the centre behind them. *)

let[@def] rec sides_told (q : towns) (l : Area_spec.corner option list) (a : t option list) : bool =
  match l with
  | [] -> (match a with [ east; north ] -> is_centre_of q.region east north | _ -> false)
  | p :: r -> (match a with v :: Some reason :: b -> is_place_side q p v reason && sides_told q r b | _ -> false)
let[@def] towns_told (q : towns) (a : t option list) : bool = sides_told q q.places a

(* {1 Refusals} *)

let[@def] towns_words_bad (q : towns) : bool = outside 0Z q.axis 1Z
let[@def] rec watersheds_in (l : outline list) : t = match l with [] -> 0Z | _ :: r -> watersheds_in r + 1Z
let[@def] rec places_in (l : Area_spec.corner option list) : t = match l with [] -> 0Z | _ :: r -> places_in r + 1Z
let[@def] rec things_of_region (l : outline list) : t = match l with [] -> 0Z | o :: r -> things_of_region r + Land_plain.things_of o
let[@def] towns_too_much (q : towns) : bool = outside 1Z (watersheds_in q.region) 1_000_000Z || 1_000_000Z < places_in q.places || 100_000_000Z < things_of_region q.region
let[@def] rec region_far (l : outline list) : bool = match l with [] -> false | o :: r -> region_far r || Land_plain.some_far o
let[@def] rec some_place_far (l : Area_spec.corner option list) : bool = match l with [] -> false | p :: r -> some_place_far r || (match p with None -> false | Some c -> Land_plain.is_far c)
let[@def] towns_out_of_range (q : towns) : bool = region_far q.region || some_place_far q.places
