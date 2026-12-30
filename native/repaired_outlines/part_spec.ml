(* The parts of a repaired outline, or none when what the walk finds does not pass the check. Definition. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Border_spec
open Edge_spec

(* {1 The pieces in the order of their edges} *)
type laid_piece = { piece : piece; arrow : arrow }
let[@def] rec with_arrows (l : piece list) : laid_piece list list = match l with [] -> [] | p :: rest -> [ { piece = p; arrow = arrow_of p } ] :: with_arrows rest
let[@def] rec laid_many (l : laid_piece list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + laid_many rest
let rec (laid_up @ total) (l : laid_piece list) : {u : unit | 0Z <= laid_many l} = laid_many_def l; match l with [] -> () | _ :: rest -> laid_up rest
let[@def] rec lay (k : laid_piece list) (l : laid_piece list) : laid_piece list =
  match k with
  | [] -> l
  | a :: k_later -> (match l with [] -> k | b :: l_later -> ghost_ (laid_many_def k; laid_many_def l; laid_up k_later; laid_up l_later); if not_after a.arrow b.arrow then a :: lay k_later (b :: l_later) else b :: lay (a :: k_later) l_later)
[@@decreases laid_many k + laid_many l]
let[@def] rec lay_two (l : laid_piece list list) : laid_piece list list = match l with [] -> [] | k :: later -> (match later with [] -> [ k ] | m :: rest -> lay k m :: lay_two rest)
let[@def] rec lay_all (l : laid_piece list list) : laid_piece list = match l with [] -> [] | k :: later -> lay k (lay_all later)
let[@def] rec lay_in (rounds : t) (l : laid_piece list list) : laid_piece list = if 0Z < rounds then lay_in (rounds - 1Z) (lay_two l) else lay_all l
[@@decreases if 0Z < rounds then rounds else 0Z]
let[@def] rec pieces_only (l : laid_piece list) : piece list = match l with [] -> [] | a :: rest -> a.piece :: pieces_only rest
let[@def] pieces_in_order (l : piece list) : piece list = pieces_only (lay_in 32Z (with_arrows l))

(* {1 The check} *)
let[@def] same_arrow (a : arrow) (b : arrow) : bool = Touch_check.same_spot a.from_ b.from_ && Touch_check.same_spot a.to_ b.to_
let[@def] rec same_arrows (k : arrow list) (l : arrow list) : bool = match k with [] -> (match l with [] -> true | _ :: _ -> false) | a :: k_later -> (match l with [] -> false | b :: l_later -> same_arrow a b && same_arrows k_later l_later)
let[@def] rec arrows_and (l : arrow list) (more : arrow list) : arrow list = match l with [] -> more | a :: rest -> a :: arrows_and rest more
let[@def] rec of_rings (l : Part_check.loop list) (more : arrow list) : arrow list = match l with [] -> more | r :: rest -> arrows_and (arrows_of r.Part_check.pieces) (of_rings rest more)
let[@def] rec of_all (l : Part_check.loops list) : arrow list = match l with [] -> [] | p :: rest -> arrows_and (arrows_of p.Part_check.outer.Part_check.pieces) (of_rings p.Part_check.holes (of_all rest))
let[@def] rec parts_only (l : Part_walk.found list) : Part_check.loops list = match l with [] -> [] | f :: rest -> f.Part_walk.part :: parts_only rest
(* The rings of a part with their places. A ring without a place gets one that is given already, and the check refuses it. *)
let[@def] rec placed_rings (l : Part_check.loop list) (places : t list) : Ring_check.placed list =
  match l with [] -> [] | r :: rest -> let k = (match places with [] -> 0Z | i :: _ -> i) in { Ring_check.edges = arrows_of r.Part_check.pieces; place = k } :: placed_rings rest (match places with [] -> [] | _ :: more -> more)
let[@def] placed_part (f : Part_walk.found) : Ring_check.placed list = placed_rings (f.Part_walk.part.Part_check.outer :: f.Part_walk.part.Part_check.holes) f.Part_walk.places
let[@def] rec rings_pass (l : Part_walk.found list) : bool = match l with [] -> true | f :: rest -> Ring_check.rings_right (placed_part f) && rings_pass rest
(* {1 As lists of corners} *)
let[@def] given_ring (r : Part_check.loop) : Part_plain.ring_ = Round_spec.corners_of (arrows_of r.Part_check.pieces)
let[@def] rec given_rings (l : Part_check.loop list) : Part_plain.part_ = match l with [] -> [] | r :: rest -> given_ring r :: given_rings rest
let[@def] given_part (p : Part_check.loops) : Part_plain.part_ = given_ring p.Part_check.outer :: given_rings p.Part_check.holes
let[@def] rec given_parts (l : Part_walk.found list) : Part_plain.part_ list = match l with [] -> [] | f :: rest -> given_part f.Part_walk.part :: given_parts rest

let[@def] passes_all (edges : arrow list) (a : Part_walk.answer) : bool =
  let l = parts_only a.Part_walk.found in same_arrows (in_order (of_all l)) edges && rings_pass a.Part_walk.found && Part_check.nested a.Part_walk.heights l && Part_plain.in_right_order (given_parts a.Part_walk.found)

type outcome = Parts of Part_walk.found list | Not_found
let[@def] parts_from (b : piece list) : outcome = let a = Part_walk.find_parts (pieces_in_order b) in if passes_all (in_order (arrows_of b)) a then Parts a.Part_walk.found else Not_found
let[@def] parts_of (fill : fill) (o : outline) : outcome = parts_from (border fill o)
(* The parts as they are given out, or None when they are not found. *)
let[@def] parts_given (fill : fill) (o : outline) : Part_plain.part_ list option = match parts_of fill o with Not_found -> None | Parts l -> Some (given_parts l)
