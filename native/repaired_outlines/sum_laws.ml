(* All parts together: a point is in the shape exactly when it is in one of the parts. *)
open Bigint
open In_shapes
open Edge_spec
open Edge_plain
open Part_plain
open Part_check
open Part_spec
open Part_laws
open Given_laws

(* {1 The turns of all parts are those of the edges} *)
let rec (turns_and @ total) (l : arrow list) (more : arrow list) (w : location) : {u : unit | turns_at (arrows_and l more) w = turns_at l w + turns_at more w} =
  arrows_and_def l more; turns_at_def l w; turns_at_def (arrows_and l more) w; match l with [] -> () | _ :: rest -> turns_and rest more w
let rec (turns_holes @ total) (l : loop list) (more : arrow list) (w : location) : {u : unit | turns_at (of_rings l more) w = holes_at l w + turns_at more w} =
  of_rings_def l more; holes_at_def l w; match l with [] -> () | r :: rest -> ring_at_def r w; turns_and (arrows_of r.pieces) (of_rings rest more) w; turns_holes rest more w
let[@def] rec all_part_turns (l : loops list) (w : location) : t = match l with [] -> 0Z | p :: rest -> part_turns p w + all_part_turns rest w
let rec (turns_parts @ total) (l : loops list) (w : location) : {u : unit | turns_at (of_all l) w = all_part_turns l w} =
  of_all_def l; all_part_turns_def l w; turns_at_def (of_all l) w;
  match l with [] -> () | p :: rest -> let more = of_all rest in part_turns_def p w; ring_at_def p.outer w; turns_and (arrows_of p.outer.pieces) (of_rings p.holes more) w; turns_holes p.holes more w; turns_parts rest w
let (turns_in_order @ total) (l : arrow list) (w : location) : {u : unit | turns_at (in_order l) w = turns_at l w} = Edge_laws.order_told Edge_laws.Turning w l; Edge_laws.counted l w; Edge_laws.counted (in_order l) w

(* {1 A part has the point when its turns are 1} *)
let[@def] rec from_no (l : loop list) (j : t) : loop list = if j <= 0Z then l else match l with [] -> [] | _ :: rest -> from_no rest (j - 1Z)
let rec (head_no @ total) (l : loop list) (j : {j : t | 0Z <= j}) : {u : unit | match from_no l j with [] -> true | r :: rest -> hole_no l j === Some r && from_no l (j + 1Z) === rest} =
  from_no_def l j; from_no_def l (j + 1Z); hole_no_def l j; match l with [] -> () | _ :: rest -> if j = 0Z then from_no_def rest 0Z else head_no rest (j - 1Z)
(* The holes from the number [j] on give 0 or less, and 0 only when none of them goes round the point. *)
let rec (holes_below @ total) (heights : In_shapes.Cell_spec.item list) (l : {l : loops list | nested heights l}) (i : {i : t | 0Z <= i}) (p : {p : loops | part_no l i === Some p}) (j : {j : t | 0Z <= j}) (k : {k : loop list | k === from_no p.holes j}) (w : location) :
    {u : unit | holes_at k w <= 0Z && no_hole_at k w === (holes_at k w = 0Z) && (holes_at k w = 0Z || ring_at p.outer w = 1Z)} =
  holes_at_def k w; no_hole_at_def k w; head_no p.holes j; match k with [] -> () | r :: rest -> hole_once heights l i p j r w; holes_below heights l i p (j + 1Z) rest w
let (part_has @ total) (heights : In_shapes.Cell_spec.item list) (l : {l : loops list | nested heights l}) (i : {i : t | 0Z <= i}) (p : {p : loops | part_no l i === Some p}) (w : location) : {u : unit | part_turns p w <= 1Z && lies_in p w === (part_turns p w = 1Z)} =
  from_no_def p.holes 0Z; holes_below heights l i p 0Z p.holes w; outer_once heights l i p w; part_turns_def p w; lies_in_def p w
let (part_is_0_or_1 @ total) (heights : In_shapes.Cell_spec.item list) (l : {l : loops list | nested heights l}) (i : {i : t | 0Z <= i}) (p : {p : loops | part_no l i === Some p}) (w : location) : {u : unit | 0Z <= part_turns p w} =
  let s = start_of 0Z l i in from_check heights l (Row_check.Part s) w; one_of_parts 0Z l i p w; Row_check.one_part s (Sweep_check.rings_around heights (by_height (of_parts 0Z l)) w)

(* {1 Some part} *)
let[@def] rec in_some_part (l : part_ list) (w : location) : bool = match l with [] -> false | p :: rest -> is_in_part p w || in_some_part rest w
let[@def] rec parts_past_no (l : loops list) (j : t) : loops list = if j <= 0Z then l else match l with [] -> [] | _ :: rest -> parts_past_no rest (j - 1Z)
let rec (part_head @ total) (l : loops list) (j : {j : t | 0Z <= j}) : {u : unit | match parts_past_no l j with [] -> true | r :: rest -> part_no l j === Some r && parts_past_no l (j + 1Z) === rest} =
  parts_past_no_def l j; parts_past_no_def l (j + 1Z); part_no_def l j; match l with [] -> () | _ :: rest -> if j = 0Z then parts_past_no_def rest 0Z else part_head rest (j - 1Z)
let rec (some_part @ total) (heights : In_shapes.Cell_spec.item list) (l : {l : loops list | nested heights l}) (j : {j : t | 0Z <= j}) (k : {k : Part_walk.found list | parts_only k === parts_past_no l j && all_rounds k}) (w : location) :
    {u : unit | 0Z <= all_part_turns (parts_only k) w && in_some_part (given_parts k) w === (1Z <= all_part_turns (parts_only k) w)} =
  parts_only_def k; all_part_turns_def (parts_only k) w; given_parts_def k; in_some_part_def (given_parts k) w; all_rounds_def k; part_head l j;
  match k with [] -> () | f :: rest -> let p = f.Part_walk.part in rings_of__def f; given_part_def p; given_rings_def (rings_of_ f); in_part_given f w; part_has heights l j p w; part_is_0_or_1 heights l j p w; some_part heights l (j + 1Z) rest w
(* A point is in the shape exactly when one of the parts has it. *)
let (shape_is_parts @ total) (fill : In_shapes.Shape_spec.fill) (o : In_shapes.Shape_spec.outline) (a : {a : Part_walk.answer | passes_all (repaired fill o) a}) (w : location) : {u : unit | is_in_shape fill o w === in_some_part (given_parts a.Part_walk.found) w} =
  let edges = repaired fill o in let f = a.Part_walk.found in let l = parts_only f in passes_all_def edges a; passing_rounds f; arrows_same (in_order (of_all l)) edges; turns_in_order (of_all l) w; turns_parts l w; Edge_laws.turns_told fill o w;
  parts_past_no_def l 0Z; some_part a.Part_walk.heights l 0Z f w; counted_if_def (is_in_shape fill o w)

(* {1 No part, no edge} *)
let rec (none_less @ total) (x : arrow) (l : arrow list) : {u : unit | 0Z <= often x l} = often_def x l; match l with [] -> () | _ :: rest -> none_less x rest
let rec (in_part_up @ total) (x : arrow) (p : part_) : {u : unit | 0Z <= often_in_part x p} = often_in_part_def x p; match p with [] -> () | r :: rest -> none_less x (Round_spec.round r); in_part_up x rest
let rec (in_all_up @ total) (x : arrow) (l : part_ list) : {u : unit | 0Z <= often_in_all x l} = often_in_all_def x l; match l with [] -> () | p :: rest -> in_part_up x p; in_all_up x rest
let (no_part_no_edge @ total) (edges : arrow list) (a : {a : Part_walk.answer | passes_all edges a}) : {u : unit | (match given_parts a.Part_walk.found with [] -> true | _ -> false) === (match edges with [] -> true | _ -> false)} =
  let g = given_parts a.Part_walk.found in
  (match edges with
   | [] -> (match g with [] -> () | p :: _ -> part_in_def g 0Z; order_right edges a; in_right_order_def g; each_ordered g 0Z p; part_in_order_def p;
       (match p with [] -> () | r :: _ -> ring_in_def p 0Z; ring_lowest p 0Z r; begins_lowest_def r; Round_spec.round_def r;
         (match r with [] -> () | c :: _ -> Round_spec.on_from_def c r; (match Round_spec.round r with [] -> () | x :: more -> edges_each_once edges a x; often_def x edges; often_in_all_def x g; often_in_part_def x p; often_def x (Round_spec.round r); edge_same x x; none_less x more;
             (match p with [] -> () | _ :: hs -> in_part_up x hs); (match g with [] -> () | _ :: ps -> in_all_up x ps)))))
   | x :: more -> edges_each_once edges a x; often_def x edges; edge_same x x; none_less x more; often_in_all_def x g)
