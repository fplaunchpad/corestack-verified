(* An edge of a ring of a part is among the edges of all rings, and the corners of edges in lowest terms are in lowest terms. *)
open Bigint
open Part_plain

let rec (once_there @ total) (l : Edge_spec.arrow list) (n : {n : t | 0Z <= n}) (x : {x : Edge_spec.arrow | Edge_plain.edge_at l n === Some x}) : {u : unit | 1Z <= often x l} =
  Edge_plain.edge_at_def l n; often_def x l; Part_laws.edge_same x x; match l with [] -> () | _ :: rest -> if n = 0Z then Sum_laws.none_less x rest else once_there rest (n - 1Z) x
let rec (in_its_part @ total) (x : Edge_spec.arrow) (p : part_) (j : t) (r : {r : ring_ | ring_in p j === Some r}) : {u : unit | often x (Round_spec.round r) <= often_in_part x p} =
  ring_in_def p j; often_in_part_def x p; match p with [] -> () | s :: rest -> if j = 0Z then Sum_laws.in_part_up x rest else (in_its_part x rest (j - 1Z) r; Sum_laws.none_less x (Round_spec.round s))
let rec (in_all_parts @ total) (x : Edge_spec.arrow) (l : part_ list) (k : t) (p : {p : part_ | part_in l k === Some p}) : {u : unit | often_in_part x p <= often_in_all x l} =
  part_in_def l k; often_in_all_def x l; match l with [] -> () | q :: rest -> if k = 0Z then Sum_laws.in_all_up x rest else (in_all_parts x rest (k - 1Z) p; Sum_laws.in_part_up x q)
let rec (lowest_there @ total) (l : {l : Edge_spec.arrow list | Edge_plain.all_lowest l}) (x : {x : Edge_spec.arrow | 1Z <= often x l}) : {u : unit | Edge_plain.is_lowest x.Edge_spec.from_.Edge_spec.px && Edge_plain.is_lowest x.Edge_spec.from_.Edge_spec.py} =
  Edge_plain.all_lowest_def l; often_def x l; match l with [] -> () | a :: rest -> Part_laws.edge_same a x; if same_edge a x then () else lowest_there rest x
