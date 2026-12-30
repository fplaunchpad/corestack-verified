(* Laws that a reader of native/outline_figures does not have, with proofs. They can stand at the end of readers.ml in build.sh. *)
open Bigint

(* {1 What is refused, and nothing else}  In both directions, so that no limit can be added without this law failing. *)

(* Section 2. The reply begins with 0 exactly when `axis` is 0 or 1, there are 1 to 1,000,000 watersheds, at most 1,000,000 places and at most 100,000,000 parts, rings and corners,
   and all corners and places are in range. *)
let (sides_are_given_when @ total) (q : Towns_spec.towns) :
    {u : unit | (Plain.out (Question_spec.reply (Asked_form.asked (Asked_form.Towns q))) 0Z === Some 0Z) ===
      (0Z <= q.Towns_spec.axis && q.Towns_spec.axis <= 1Z && 1Z <= Towns_plain.watersheds_in q.Towns_spec.region && Towns_plain.watersheds_in q.Towns_spec.region <= 1_000_000Z
       && Towns_plain.places_in q.Towns_spec.places <= 1_000_000Z && Towns_plain.things_of_region q.Towns_spec.region <= 100_000_000Z
       && not (Towns_plain.region_far q.Towns_spec.region) && not (Towns_plain.some_place_far q.Towns_spec.places))} =
  let s = Asked_form.Towns q in Answer_laws.reply_is q; Reading.question_back s; Question_spec.reply_def (Asked_form.asked s); Question_spec.answered_def s; Question_spec.refusal_def s;
  let why = Towns_spec.towns_refusal q in Cell_spec.refuse_def why; Plain.out_def (Question_spec.reply (Asked_form.asked s)) 0Z;
  Towns_laws.towns_refusal_is q; Towns_plain.towns_words_bad_def q; Towns_plain.towns_too_much_def q; Towns_plain.towns_out_of_range_def q;
  Plain.outside_def 0Z q.Towns_spec.axis 1Z; Plain.outside_def 1Z (Towns_plain.watersheds_in q.Towns_spec.region) 1_000_000Z

(* Section 3. The same with `area`, one outline, the stored area, and scales. *)
let (compactness_is_given_when @ total) (q : Round_spec.basin) :
    {u : unit | (Plain.out (Question_spec.reply (Asked_form.asked (Asked_form.Round q))) 0Z === Some 0Z) ===
      (0Z <= q.Round_spec.area && q.Round_spec.area <= 1Z && Land_plain.things_of q.Round_spec.rim <= 100_000_000Z && not (Land_plain.some_far q.Round_spec.rim)
       && (match q.Round_spec.stored with None -> true | Some v -> 0Z <= v && v <= 100_000_000_000_000Z) && Body_plain.has_scales (Handed.land_of q.Round_spec.rim))} =
  Length_laws.reply_is q; Plain.out_def (Question_spec.reply (Asked_form.asked (Asked_form.Round q))) 0Z;
  Round_laws.basin_refusal_is q; Round_plain.basin_words_bad_def q; Round_plain.basin_too_much_def q; Round_plain.basin_out_of_range_def q; Round_plain.without_scales_def q;
  Plain.outside_def 0Z q.Round_spec.area 1Z; (match q.Round_spec.stored with None -> () | Some v -> Plain.outside_def 0Z v 100_000_000_000_000Z)

(* {1 The drawn area, the centre and the scales of section 3} *)

(* With `drawn` the area is the number nearest to the area of native/overlaps for the whole outline as it was asked, a half up. *)
let (area_that_is_drawn @ total) (q : {q : Round_spec.basin | q.Round_spec.area = 1Z}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Round q)) in let f = Area_spec.area Area_spec.Steps 10_000_000_000_000Z q.Round_spec.rim in
      not (Plain.out a 0Z === Some 0Z) || f.Area_spec.d <= 0Z || f.Area_spec.n < 0Z || (match Plain.out a 4Z with None -> false | Some v -> (2Z * v - 1Z) * f.Area_spec.d <= 2Z * f.Area_spec.n && 2Z * f.Area_spec.n < (2Z * v + 1Z) * f.Area_spec.d)} =
  Length_laws.reply_is q; if Question_spec.refusal (Asked_form.Round q) = 0Z then begin
    Length_laws.told q; Areas_plain.ground_def q.Round_spec.rim; Areas_plain.hundredth_def (); let f = Area_spec.area Area_spec.Steps 10_000_000_000_000Z q.Round_spec.rim in Areas_plain.sound_def f;
    match Question_spec.reply (Asked_form.asked (Asked_form.Round q)) with
    | z :: k :: r :: mm :: area :: l -> Round_plain.is_area_of_def q area; (match area with Some v -> Plain.is_nearest_def f.Area_spec.n f.Area_spec.d v | None -> ());
      let a4 = area :: l in let a3 = mm :: a4 in let a2 = r :: a3 in let a1 = k :: a2 in Plain.out_def (z :: a1) 4Z; Plain.out_def a1 3Z; Plain.out_def a2 2Z; Plain.out_def a3 1Z; Plain.out_def a4 0Z
    | _ -> () end else ()

(* The centre behind the area is that of the whole outline, and kx and ky are the numbers nearest to the formulas at its latitude as it is shown. *)
let (centre_and_scales @ total) (q : Round_spec.basin) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Round q)) in let l = Handed.land_of q.Round_spec.rim in not (Plain.out a 0Z === Some 0Z) || (match a with
      | _ :: _ :: _ :: _ :: _ :: Some east :: Some north :: kx :: ky :: [] -> Villages_plain.near_to l 1Z (Some east) && Villages_plain.near_to l 2Z (Some north) && north = Body_plain.middle l 2Z && Body_plain.are_scales north kx ky
      | _ -> false)} =
  Length_laws.reply_is q; if Question_spec.refusal (Asked_form.Round q) = 0Z then begin
    Length_laws.told q; let b = Round_spec.basin_answer q in Round_laws.basin_refusal_is q; Round_laws.basin_is q b; Round_plain.basin_told_def q b;
    let l = Handed.land_of q.Round_spec.rim in Round_plain.without_scales_def q; Body_plain.has_scales_def l; Body_laws.middle_is l 2Z (match b with _ :: _ :: _ :: _ :: _ :: n :: _ -> n | _ -> None); Body_laws.middle_is l 1Z None;
    (match b with _ :: _ :: _ :: _ :: e :: n :: _ -> Villages_plain.near_to_def l 1Z e; Villages_plain.near_to_def l 2Z n | _ -> ()) end else ()

(* {1 Where the length begins}  The laws about a part, a hole and a corner more say what is added. These say to what: nothing, and a ring of one corner, have no length. *)
let (nothing_has_no_length @ total) (kx : t) (ky : t) (c : Area_spec.corner) :
    {u : unit | Round_plain.length_of_parts kx ky [] = 0Z && Round_plain.length_of_rings kx ky [] = 0Z && Round_plain.length_around kx ky [] = 0Z && Round_plain.length_around kx ky [ c ] = 0Z} =
  let n : Land_spec.ring = [] in let r = [ c ] in Round_plain.length_of_parts_def kx ky []; Round_plain.length_of_rings_def kx ky []; Round_plain.length_around_def kx ky n; Round_plain.length_around_def kx ky r;
  Round_plain.following_def c r; Round_plain.lengths_between_def kx ky r r; Round_plain.lengths_between_def kx ky n n; Length_laws.some_length kx ky c c
(* No outline has a length below 0, as Asked.round_right of lean/ takes for granted of P. *)
let rec (rings_not_below_0 @ total) (kx : t) (ky : t) (p : Land_spec.part) : {u : unit | 0Z <= Round_plain.length_of_rings kx ky p} =
  Round_plain.length_of_rings_def kx ky p; match p with [] -> () | r :: s -> Length_laws.some_way kx ky r; rings_not_below_0 kx ky s
let rec (length_not_below_0 @ total) (kx : t) (ky : t) (o : Land_spec.outline) : {u : unit | 0Z <= Round_plain.length_of_parts kx ky o} =
  Round_plain.length_of_parts_def kx ky o; match o with [] -> () | p :: s -> rings_not_below_0 kx ky p; length_not_below_0 kx ky s
