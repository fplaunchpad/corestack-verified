(* The two statements of section 2 say the same, and no second answer is right. *)
open Bigint
open Land_spec
open Handed
open Plain
open Villages_plain
open Towns_spec
open Towns_plain

(* {1 The sums of a region} *)

let rec (total_joined @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (o : outline) (l : outline) : {u : unit | land_total axis (land_of (joined o l)) = land_total axis (land_of o) + land_total axis (land_of l)} =
  joined_def o l; land_of_def o; land_of_def (joined o l); land_total_def axis (land_of o); land_total_def axis (land_of (joined o l)); match o with [] -> () | _ :: r -> total_joined axis r l
let rec (total_is @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (l : outline list) : {u : unit | region_total axis l = land_total axis (land_of (all_parts l))} =
  region_total_def axis l; all_parts_def l; match l with [] -> land_of_def []; land_total_def axis [] | o :: r -> total_is axis r; total_joined axis o (all_parts r)
let rec (fits_joined @ total) (o : outline) (l : outline) : {u : unit | land_fits (joined o l) === (land_fits o && land_fits l)} =
  joined_def o l; land_fits_def o; land_fits_def (joined o l); match o with [] -> () | _ :: r -> fits_joined r l
let rec (region_fits_is @ total) (l : outline list) : {u : unit | region_fits l === land_fits (all_parts l) && region_fits l === not (region_far l)} =
  region_fits_def l; all_parts_def l; region_far_def l; match l with [] -> land_fits_def [] | o :: r -> region_fits_is r; fits_joined o (all_parts r); Land_laws.land_is o
let[@def] sums_of (q : towns) : In_zones.Outline_spec.sums = In_zones.Outline_spec.of_outline (Body_spec.zone_land (all_parts q.region))
let (sums_are @ total) (q : {q : towns | region_fits q.region}) :
    {u : unit | let s = sums_of q in s.In_zones.Outline_spec.a = region_total 0Z q.region && s.In_zones.Outline_spec.mx = region_total 1Z q.region && s.In_zones.Outline_spec.my = region_total 2Z q.region} =
  let l = q.region in let o = all_parts l in let s = sums_of q in sums_of_def q; region_fits_is l; Body_laws.land_same o; total_is 0Z l; total_is 1Z l; total_is 2Z l;
  Centre_laws.land_is 0Z (land_of o); Centre_laws.land_is 1Z (land_of o); Centre_laws.land_is 2Z (land_of o); Centre_laws.sum_of_def 0Z s; Centre_laws.sum_of_def 1Z s; Centre_laws.sum_of_def 2Z s

(* {1 One place} *)

let (side_said @ total) (axis : {k : t | 0Z <= k && k <= 1Z}) (x : t) (y : t) (px : t) (py : t) (v : t) :
    {u : unit | is_side (axis = 1Z) (px - x) (py - y) v === (v = Side_spec.side_with axis x y px py)} =
  let e = px - x in let n = py - y in is_side_def (axis = 1Z) e n v; Side_spec.side_with_def axis x y px py; Side_spec.side_def x y px py; one_of_def v 8Z 1Z 2Z; one_of_def v 4Z 5Z 6Z; one_of_def v 2Z 3Z 4Z; one_of_def v 6Z 7Z 8Z;
  both_or_none_def (one_of v 8Z 1Z 2Z) (0Z < n); both_or_none_def (one_of v 4Z 5Z 6Z) (n < 0Z); both_or_none_def (one_of v 2Z 3Z 4Z) (0Z < e); both_or_none_def (one_of v 6Z 7Z 8Z) (e < 0Z)
let (place_said @ total) (q : {q : towns | region_fits q.region && 0Z <= q.axis && q.axis <= 1Z}) (p : Area_spec.corner option) (v : t option) (r : t) :
    {u : unit | is_place_side q p v r === (let c = town_side q.axis (sums_of q) p in v === c.Cell_spec.v && r = c.Cell_spec.why)} =
  let s = sums_of q in sums_are q; is_place_side_def q p v r; town_side_def q.axis s p; no_value_def v; Cell_spec.missing_def 5Z; Cell_spec.missing_def 4Z;
  match p with
  | None -> ()
  | Some c ->
    side_of_def q.axis s c; Cell_spec.known_def (side_of q.axis s c);
    (match v with None -> () | Some v -> side_said q.axis s.In_zones.Outline_spec.mx s.In_zones.Outline_spec.my (3Z * s.In_zones.Outline_spec.a * c.Area_spec.x) (3Z * s.In_zones.Outline_spec.a * c.Area_spec.y) v)

(* {1 The answer} *)

let (centre_said @ total) (q : {q : towns | region_fits q.region}) (east : t option) (north : t option) : {u : unit | is_centre_of q.region east north === ([ east; north ] === centre_shown (sums_of q))} =
  let s = sums_of q in sums_are q; is_centre_of_def q.region east north; centre_shown_def s; no_value_def east; no_value_def north; let a = s.In_zones.Outline_spec.a in
  if a < 1Z then ()
  else begin
    let u = 1_000_000_000_000_000Z in In_zones.Outline_spec.centre_of_def u s; let d = 3Z * a * u in let n = 1_000_000_000Z * s.In_zones.Outline_spec.mx in let m = 1_000_000_000Z * s.In_zones.Outline_spec.my in
    Real_spec.nearest_def n d; Real_spec.nearest_def m d; match east, north with Some x, Some y -> Areas_laws.nearest_is n d x; Areas_laws.nearest_is m d y | _ -> () end
let rec (sides_are @ total) (q : {q : towns | region_fits q.region && 0Z <= q.axis && q.axis <= 1Z}) (l : Area_spec.corner option list) (a : t option list) :
    {u : unit | sides_told q l a === (a === sides_out q.axis (sums_of q) l (centre_shown (sums_of q)))} =
  let s = sums_of q in sides_told_def q l a; sides_out_def q.axis s l (centre_shown s);
  match l with
  | [] -> centre_shown_def s; (match a with [ east; north ] -> centre_said q east north | _ -> ())
  | p :: r -> let c = town_side q.axis s p in Cell_spec.put_def c (sides_out q.axis s r (centre_shown s)); (match a with v :: Some w :: b -> place_said q p v w; sides_are q r b | _ -> ())
let (towns_are @ total) (q : {q : towns | region_fits q.region && not (towns_words_bad q)}) (a : t option list) : {u : unit | towns_told q a === (a === towns_answer q)} =
  towns_told_def q a; towns_answer_def q; sums_of_def q; towns_words_bad_def q; outside_def 0Z q.axis 1Z; sides_are q q.places a

(* {1 Refusals} *)

let rec (watersheds_are @ total) (l : outline list) : {u : unit | watersheds_in l = many l} = watersheds_in_def l; many_def l; match l with [] -> () | _ :: r -> watersheds_are r
let rec (places_are @ total) (l : Area_spec.corner option list) : {u : unit | places_in l = many l && places_fit l === not (some_place_far l)} =
  places_in_def l; many_def l; places_fit_def l; some_place_far_def l; match l with [] -> () | p :: r -> places_are r; (match p with None -> () | Some c -> Land_laws.far_is c)
let rec (things_are @ total) (l : outline list) : {u : unit | things_of_region l = region_size l} = things_of_region_def l; region_size_def l; match l with [] -> () | o :: r -> Land_laws.land_things o; things_are r
let (towns_refusal_is @ total) (q : towns) :
    {u : unit | towns_refusal q = (if towns_words_bad q then 11Z else if towns_too_much q then 12Z else if towns_out_of_range q then 13Z else 0Z) && (towns_refusal q <> 0Z || region_fits q.region && not (towns_words_bad q))} =
  towns_refusal_def q; towns_words_bad_def q; towns_too_much_def q; towns_out_of_range_def q; Land_laws.range_is 0Z q.axis 1Z; Land_laws.range_is 1Z (many q.region) 1_000_000Z;
  watersheds_are q.region; places_are q.places; things_are q.region; region_fits_is q.region
