(* The parts that pass the check, as lists of corners, are what the rule asks for. *)
open Bigint
open In_shapes
open Edge_spec
open Edge_plain
open Part_plain
open Part_check
open Part_spec

(* {1 Edges, counted} *)
let (edge_same @ total) (a : arrow) (b : arrow) : {u : unit | same_edge a b === (a === b) && same_arrow a b === (a === b)} = same_edge_def a b; same_arrow_def a b; Touch_check.spot_same a.from_ b.from_; Touch_check.spot_same a.to_ b.to_
let rec (arrows_same @ total) (k : arrow list) (l : {l : arrow list | same_arrows k l}) : {u : unit | k === l} =
  same_arrows_def k l; match k with [] -> () | a :: k_later -> (match l with [] -> () | b :: l_later -> edge_same a b; arrows_same k_later l_later)
let rec (often_and @ total) (x : arrow) (l : arrow list) (more : arrow list) : {u : unit | often x (arrows_and l more) = often x l + often x more} =
  arrows_and_def l more; often_def x l; often_def x (arrows_and l more); match l with [] -> () | _ :: rest -> often_and x rest more
let rec (often_joined @ total) (x : arrow) (k : arrow list) (l : arrow list) : {u : unit | often x (joined k l) = often x k + often x l} =
  joined_def k l; often_def x k; often_def x l; often_def x (joined k l);
  match k with [] -> () | a :: k_later -> (match l with [] -> () | b :: l_later -> length_def k; length_def l; length_up k_later; length_up l_later; if not_after a b then often_joined x k_later l else often_joined x k l_later)
[@@decreases length k + length l]
let[@def] rec often_lists (x : arrow) (l : arrow list list) : t = match l with [] -> 0Z | k :: rest -> often x k + often_lists x rest
let rec (often_two @ total) (x : arrow) (l : arrow list list) : {u : unit | often_lists x (joined_by_two l) = often_lists x l} =
  joined_by_two_def l; often_lists_def x l; often_lists_def x (joined_by_two l); match l with [] -> () | k :: later -> often_lists_def x later; (match later with [] -> () | m :: rest -> often_joined x k m; often_two x rest)
let rec (often_all @ total) (x : arrow) (l : arrow list list) : {u : unit | often x (all_joined l) = often_lists x l} =
  all_joined_def l; often_lists_def x l; often_def x (all_joined l); match l with [] -> () | k :: later -> often_all x later; often_joined x k (all_joined later)
let rec (often_rounds @ total) (x : arrow) (rounds : t) (l : arrow list list) : {u : unit | often x (joined_in rounds l) = often_lists x l} =
  joined_in_def rounds l; if 0Z < rounds then (often_two x l; often_rounds x (rounds - 1Z) (joined_by_two l)) else often_all x l
[@@decreases if 0Z < rounds then rounds else 0Z]
let rec (often_alone @ total) (x : arrow) (l : arrow list) : {u : unit | often_lists x (each_alone l) = often x l} =
  each_alone_def l; often_def x l; often_lists_def x (each_alone l); match l with [] -> () | a :: later -> let e : arrow list = [] in often_def x [ a ]; often_def x e; often_alone x later
let (often_ordered @ total) (x : arrow) (l : arrow list) : {u : unit | often x (in_order l) = often x l} = in_order_def l; often_alone x l; often_rounds x 32Z (each_alone l)

(* {1 Closed rings} *)
let[@def] rec rounds_are (l : loop list) : bool = match l with [] -> true | r :: rest -> Ring_check.closed (arrows_of r.pieces) && rounds_are rest
let rec (rounds_told @ total) (l : loop list) (places : {k : t list | Ring_check.all_closed (placed_rings l k)}) : {u : unit | rounds_are l} =
  placed_rings_def l places; rounds_are_def l; Ring_check.all_closed_def (placed_rings l places); match l with [] -> () | _ :: rest -> rounds_told rest (match places with [] -> [] | _ :: more -> more)
let (ring_given @ total) (r : {r : loop | Ring_check.closed (arrows_of r.pieces)}) : {u : unit | Round_spec.round (given_ring r) === arrows_of r.pieces} = given_ring_def r; Ring_check.closed_round (arrows_of r.pieces)
let (turns_given @ total) (r : {r : loop | Ring_check.closed (arrows_of r.pieces)}) (w : location) : {u : unit | goes_round_it (given_ring r) w = ring_at r w} = ring_given r; goes_round_it_def (given_ring r) w; ring_at_def r w
let rec (often_holes @ total) (x : arrow) (l : {l : loop list | rounds_are l}) (more : arrow list) : {u : unit | often x (of_rings l more) = often_in_part x (given_rings l) + often x more} =
  rounds_are_def l; of_rings_def l more; given_rings_def l; often_in_part_def x (given_rings l);
  match l with [] -> () | r :: rest -> ring_given r; often_and x (arrows_of r.pieces) (of_rings rest more); often_holes x rest more
let[@def] rec all_rounds (l : Part_walk.found list) : bool = match l with [] -> true | f :: rest -> rounds_are (f.Part_walk.part.outer :: f.Part_walk.part.holes) && all_rounds rest
let rec (passing_rounds @ total) (l : {l : Part_walk.found list | rings_pass l}) : {u : unit | all_rounds l} =
  rings_pass_def l; all_rounds_def l; match l with [] -> () | f :: rest -> placed_part_def f; Ring_check.rings_right_def (placed_part f); rounds_told (f.Part_walk.part.outer :: f.Part_walk.part.holes) f.Part_walk.places; passing_rounds rest
let rec (often_parts @ total) (x : arrow) (l : {l : Part_walk.found list | all_rounds l}) : {u : unit | often x (of_all (parts_only l)) = often_in_all x (given_parts l)} =
  all_rounds_def l; parts_only_def l; of_all_def (parts_only l); given_parts_def l; often_in_all_def x (given_parts l); often_def x (of_all (parts_only l));
  match l with [] -> () | f :: rest ->
    let p = f.Part_walk.part in let more = of_all (parts_only rest) in rounds_are_def (p.outer :: p.holes); given_part_def p; often_in_part_def x (given_part p); ring_given p.outer;
    often_and x (arrows_of p.outer.pieces) (of_rings p.holes more); often_holes x p.holes more; often_parts x rest

(* Condition 5. *)
let (edges_each_once @ total) (edges : arrow list) (a : {a : Part_walk.answer | passes_all edges a}) (x : arrow) : {u : unit | often_in_all x (given_parts a.Part_walk.found) = often x edges} =
  passes_all_def edges a; let l = parts_only a.Part_walk.found in arrows_same (in_order (of_all l)) edges; passing_rounds a.Part_walk.found; often_parts x a.Part_walk.found; often_ordered x (of_all l)
