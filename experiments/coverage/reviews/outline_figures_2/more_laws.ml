(* Laws for a reader of native/outline_figures: what the totals of a region, the length of an outline and the limits rest on. They can stand at the end of readers.ml in build.sh. *)
open Bigint

(* {1 One ring}  A part or a hole more adds its own totals. These say what that is for a part of one ring: all of the ring, however many corners it has. With them the totals of each
   region, and the length of each outline, are those of its rings. Nothing, and a part without a ring, have none. *)
let (one_ring_counts_in_full @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (r : Land_spec.ring) :
    {u : unit | Towns_plain.region_total axis [ [ [ r ] ] ] = Villages_plain.ring_total axis (Handed.ring_of r) && Towns_plain.region_total axis [ [ [] ] ] = 0Z && Towns_plain.region_total axis [ [] ] = 0Z && Towns_plain.region_total axis [] = 0Z} =
  let none : Land_spec.outline = [] in let bare : Land_spec.part = [] in let one = [ r ] in
  Towns_plain.region_total_def axis [ [ one ] ]; Towns_plain.region_total_def axis [ [ bare ] ]; Towns_plain.region_total_def axis [ none ]; Towns_plain.region_total_def axis [];
  Handed.land_of_def [ one ]; Handed.land_of_def [ bare ]; Handed.land_of_def none; Handed.part_of_def one; Handed.part_of_def bare;
  Villages_plain.land_total_def axis (Handed.land_of [ one ]); Villages_plain.land_total_def axis (Handed.land_of [ bare ]); Villages_plain.land_total_def axis []; Villages_plain.rings_total_def axis []
let (one_ring_has_its_length @ total) (kx : t) (ky : t) (r : Land_spec.ring) : {u : unit | Round_plain.length_of_rings kx ky [ r ] = Round_plain.length_around kx ky r} =
  Round_plain.length_of_rings_def kx ky [ r ]; Round_plain.length_of_rings_def kx ky []

(* {1 The limits of section 2, with no word that this folder has for them}  [many] is the number of things in a list, and Land_plain says how many parts, rings and corners one outline
   has and whether one of its corners is out of range. *)
let (watersheds_counted @ total) (l : Land_spec.outline list) : {u : unit | Towns_plain.watersheds_in l = Land_spec.many l} = Towns_laws.watersheds_are l
let (places_counted @ total) (l : Area_spec.corner option list) : {u : unit | Towns_plain.places_in l = Land_spec.many l} = Towns_laws.places_are l
let (things_counted @ total) (o : Land_spec.outline) (l : Land_spec.outline list) :
    {u : unit | Towns_plain.things_of_region [] = 0Z && Towns_plain.things_of_region (o :: l) = Land_plain.things_of o + Towns_plain.things_of_region l} = Towns_plain.things_of_region_def []; Towns_plain.things_of_region_def (o :: l)
let (region_is_far_when @ total) (o : Land_spec.outline) (l : Land_spec.outline list) :
    {u : unit | not (Towns_plain.region_far []) && Towns_plain.region_far (o :: l) === (Land_plain.some_far o || Towns_plain.region_far l)} = Towns_plain.region_far_def []; Towns_plain.region_far_def (o :: l)
(* A place is out of range by its two numbers alone: one that is far makes the question refused, and when some place is far this gives the number of one. *)
let[@def transparent] beyond (c : Area_spec.corner) : bool =
  c.Area_spec.x < -180_000_000_000_000_000Z || 180_000_000_000_000_000Z < c.Area_spec.x || c.Area_spec.y < -60_000_000_000_000_000Z || 60_000_000_000_000_000Z < c.Area_spec.y
let rec (far_place @ total) (l : Area_spec.corner option list) :
    {i : t | if Towns_plain.some_place_far l then 1Z <= i && (match Answer_plain.place_at i l with Some (Some c) -> beyond c | _ -> false) else i = 0Z} =
  Towns_plain.some_place_far_def l;
  match l with
  | [] -> 0Z
  | p :: r ->
    let here = (match p with None -> false | Some c -> Land_plain.is_far c) in (match p with None -> () | Some c -> Land_plain.is_far_def c);
    if here then (Answer_plain.place_at_def 1Z l; 1Z) else (let i = far_place r in if i = 0Z then 0Z else (Answer_plain.place_at_def (i + 1Z) l; i + 1Z))
let rec (a_far_place_is_seen @ total) (l : Area_spec.corner option list) (i : {i : t | 1Z <= i}) :
    {u : unit | match Answer_plain.place_at i l with Some (Some c) -> not (beyond c) || Towns_plain.some_place_far l | _ -> true} =
  Towns_plain.some_place_far_def l; Answer_plain.place_at_def i l;
  match l with [] -> () | p :: r -> (match p with None -> () | Some c -> Land_plain.is_far_def c); if i = 1Z then () else a_far_place_is_seen r (i - 1Z)

(* {1 The drawn area}  [area_that_is_drawn] speaks of a sum with a number above 0 below the line and none below 0 above it. native/overlaps proves in Lean that there is no other. This says what would be given: 0. *)
let (area_without_a_sum @ total) (q : {q : Round_spec.basin | q.Round_spec.area = 1Z}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Round q)) in let f = Area_spec.area Area_spec.Steps 10_000_000_000_000Z q.Round_spec.rim in
      not (Plain.out a 0Z === Some 0Z) || (0Z < f.Area_spec.d && 0Z <= f.Area_spec.n) || Plain.out a 4Z === Some 0Z} =
  Length_laws.reply_is q; if Question_spec.refusal (Asked_form.Round q) = 0Z then begin
    Length_laws.told q; Areas_plain.ground_def q.Round_spec.rim; Areas_plain.hundredth_def (); let f = Area_spec.area Area_spec.Steps 10_000_000_000_000Z q.Round_spec.rim in Areas_plain.sound_def f;
    match Question_spec.reply (Asked_form.asked (Asked_form.Round q)) with
    | z :: k :: r :: mm :: area :: l -> Round_plain.is_area_of_def q area; (match area with Some v -> Plain.is_nearest_def 0Z 1Z v | None -> ());
      let a4 = area :: l in let a3 = mm :: a4 in let a2 = r :: a3 in let a1 = k :: a2 in Plain.out_def (z :: a1) 4Z; Plain.out_def a1 3Z; Plain.out_def a2 2Z; Plain.out_def a3 1Z; Plain.out_def a4 0Z
    | _ -> () end else ()
