(* Section 8 of rule_4.md: trees of a year by the votes of three products. Definition.

   A question is [6 y glc0 glc1 sat last from_world from_sat a b c bands gap world], and [a b c] are the needs. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Vote_spec

(* A product is out, or it votes. *)
type product = Out | Says of t option
type trees = { y : t; glc0 : t option; glc1 : t option; sat : t option; last_glc : t; from_world : t; from_sat : t; a : t; b : t; c : t; bands : t; gap : t }
let[@def] glc_votes (q : trees) : t option list =
  let trees_glc = [ { low = 51Z; high = 92Z } ] in if q.y <= q.last_glc then vote_of q.glc0 trees_glc :: (if q.y + 1Z <= q.last_glc then [ vote_of q.glc1 trees_glc ] else []) else []
let[@def] glc (q : trees) : product = match glc_votes q with [] -> Out | _ :: _ -> Says (counted q.bands [ 1Z; 1Z ] (glc_votes q)).vote
let[@def] world_says (q : trees) (world : t option) : product = if q.y < q.from_world then Out else Says (vote_of world [ { low = 1Z; high = 1Z } ])
let[@def] sat_says (q : trees) : product = if q.y < q.from_sat then Out else Says (vote_of q.sat [ { low = 6Z; high = 6Z }; { low = 13Z; high = 13Z } ])
(* The vote of a product in front of the others, when it is not out. *)
let[@def] said (x : product) (rest : t option list) : t option list = match x with Out -> rest | Says v -> v :: rest
(* A product that is out is written as 2, which is no vote. *)
let[@def] product_put (x : product) : t option = match x with Out -> Some 2Z | Says v -> v
(* The three votes, and then the answer of section 3. *)
let[@def] trees_answer (q : trees) (world : t option) : t option list =
  let one = glc q in let two = world_says q world in let three = sat_says q in
  product_put one :: product_put two :: product_put three :: outcome_put (counted q.gap [ q.a; q.b; q.c ] (said one (said two (said three [])))) []

(* {1 The question} *)

let[@def] good_year (q : trees) : bool = from_to 2_000Z q.y 2_199Z && from_to 2_000Z q.last_glc 2_200Z && from_to 2_000Z q.from_world 2_200Z && from_to 2_000Z q.from_sat 2_200Z
let[@def] good_needs (q : trees) : bool = from_to 1Z q.a 3Z && from_to 1Z q.b 3Z && from_to 1Z q.c 3Z
(* The words behind the first one, up to gap. *)
let[@def] trees_of (l : word list) : trees option =
  match l with
  | Word (Some y) :: Word glc0 :: Word glc1 :: Word sat :: Word (Some last_glc) :: Word (Some from_world) :: Word (Some from_sat) :: Word (Some a) :: Word (Some b) :: Word (Some c) :: Word (Some bands) :: Word (Some gap) :: _ ->
    if from_to 0Z bands 3Z && from_to 0Z gap 3Z then Some { y; glc0; glc1; sat; last_glc; from_world; from_sat; a; b; c; bands; gap } else None
  | _ -> None
(* Reasons: 30 Year, 18 Class, 25 Need. *)
let[@def] trees_refusal (q : trees) (world : t option) : t =
  if not (good_year q) then 30Z else if not (is_class q.glc0 && is_class q.glc1 && is_class q.sat && is_class world) then 18Z else if not (good_needs q) then 25Z else 0Z
let[@def] trees_reply (l : word list) : t option list =
  match l with
  | _ :: rest ->
    (match trees_of rest, past 12Z rest with
     | Some q, [ Word world ] -> let why = trees_refusal q world in if why <> 0Z then refuse why else Some 0Z :: trees_answer q world
     | _ -> refuse 2Z)
  | [] -> refuse 2Z
