(* The list of the program meets the four conditions for every outline, and it is the only one in lowest terms and in order that does. *)
open Bigint
open In_shapes
open Shape_spec
open Edge_spec
open Edge_plain
open One_spec
open One_laws

(* The list of the program for the outline of [l]. The other list is a parameter because the checker gives no value to a record of functions that is made from data alone. *)
let (repaired_meets @ total) (l : meets) : {k : meets | k.way_ === l.way_ && k.shape === l.shape && k.list_ === repaired l.way_ l.shape && written k.list_} =
  let way_ = l.way_ in let shape = l.shape in let list_ = repaired way_ shape in ghost_ (written_def list_; Edge_laws.corners_lowest way_ shape; Edge_laws.edges_in_order way_ shape);
  { way_; shape; list_;
    turns_told = (fun w -> Edge_laws.turns_told way_ shape w; ()); begin_and_end = (fun w -> Edge_laws.begin_and_end way_ shape w; ());
    two_apart = (fun w i j a b -> Edge_laws.two_apart way_ shape w i j a b; ()); has_length = (fun w i a -> Edge_laws.has_length way_ shape w i a; ());
    bent_ = (fun w i j a b -> Edge_laws.bent way_ shape w i j a b; ()) }
(* Any list that meets the conditions has the edges of the program, and in lowest terms and in order it is the list of the program. *)
let (only_these_edges @ total) (l : meets) : {u : unit | same_edges (repaired l.way_ l.shape) l.list_} = let k = repaired_meets l in one_set k l
let (only_this_list @ total) (l : {l : meets | written l.list_}) : {u : unit | l.list_ === repaired l.way_ l.shape} = let k = repaired_meets l in one_list k l
