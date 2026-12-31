(* Words for the law that no other edges meet the four conditions of section 6 of the rule: what is on the outline that is repaired, and what it means that two lists have the same edges. The other
   words of the conditions are those of edge_plain.ml. *)
open Bigint
open In_shapes
open Shape_spec
open Edge_spec
open Edge_plain

(* The point is on an edge of the outline that is repaired. *)
let[@def] on_outline (o : outline) (w : location) : bool = on_one (all_edges (outline_times w.Sort_laws.n_ o)) w.Sort_laws.x_ w.Sort_laws.y_

(* The two edges begin at one point and end at one point. Their fractions can be written in two ways. *)
let[@def] same_edge (a : arrow) (b : arrow) : bool = begins_at a (spot_of b.from_) && ends_at a (spot_of b.to_)
let[@def] rec has_second (a : arrow) (l : arrow list) : bool = match l with [] -> false | b :: rest -> same_edge a b || has_second a rest
let[@def] rec has_first (k : arrow list) (b : arrow) : bool = match k with [] -> false | a :: rest -> same_edge a b || has_first rest b
let[@def] rec each_second (k : arrow list) (l : arrow list) : bool = match k with [] -> true | a :: rest -> has_second a l && each_second rest l
let[@def] rec each_first (k : arrow list) (l : arrow list) : bool = match l with [] -> true | b :: rest -> has_first k b && each_first k rest
(* Each edge of one list is in the other. *)
let[@def] same_edges (k : arrow list) (l : arrow list) : bool = each_second k l && each_first k l
(* Lowest terms and the order, as the program gives the edges out. *)
let[@def] written (l : arrow list) : bool = all_lowest l && all_in_order l
