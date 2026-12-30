(* The words for the parts of an answer: lists of parts, each a list of rings with the outer one first, each a list of corners. Nothing is said here of how they are found. *)
open Bigint
open Edge_spec
open Edge_plain

type ring_ = point list
type part_ = ring_ list
let[@def] rec corner_no (r : ring_) (i : t) : point option = match r with [] -> None | p :: rest -> if i = 0Z then Some p else corner_no rest (i - 1Z)
let[@def] rec ring_in (p : part_) (j : t) : ring_ option = match p with [] -> None | r :: rest -> if j = 0Z then Some r else ring_in rest (j - 1Z)
let[@def] rec part_in (l : part_ list) (k : t) : part_ option = match l with [] -> None | p :: rest -> if k = 0Z then Some p else part_in rest (k - 1Z)
(* How often the ring goes round the point: the edges that count for it and go north, less those that go south. *)
let[@def] goes_round_it (r : ring_) (w : location) : t = turns_at (Round_spec.round r) w
(* How often one edge stands in a list of edges, and in all rings. *)
let[@def] same_edge (a : arrow) (b : arrow) : bool = Touch_check.same_spot a.from_ b.from_ && Touch_check.same_spot a.to_ b.to_
let[@def] rec often (x : arrow) (l : arrow list) : t = match l with [] -> 0Z | a :: rest -> often x rest + (if same_edge a x then 1Z else 0Z)
let[@def] rec often_in_part (x : arrow) (p : part_) : t = match p with [] -> 0Z | r :: rest -> often x (Round_spec.round r) + often_in_part x rest
let[@def] rec often_in_all (x : arrow) (l : part_ list) : t = match l with [] -> 0Z | p :: rest -> often_in_part x p + often_in_all x rest
(* No hole of the part goes round the point: no ring but the first. *)
let[@def] rec none_round (l : part_) (w : location) : bool = match l with [] -> true | r :: rest -> goes_round_it r w = 0Z && none_round rest w
let[@def] is_in_part (p : part_) (w : location) : bool = match p with [] -> false | r :: holes -> goes_round_it r w <> 0Z && none_round holes w

(* {1 The order}  A ring begins with its corner of lowest latitude, and among those of the lowest longitude. Holes, and parts by their outer rings, are in the order of their first edges. *)
let[@def] is_lower (p : point) (q : point) : bool = is_less p.py q.py || (not (is_less q.py p.py) && is_less p.px q.px)
let[@def] rec all_higher (p : point) (l : point list) : bool = match l with [] -> true | q :: rest -> is_lower p q && all_higher p rest
let[@def] begins_lowest (r : ring_) : bool = match r with [] -> false | p :: rest -> all_higher p rest
let[@def] rec all_begin_lowest (p : part_) : bool = match p with [] -> true | r :: rest -> begins_lowest r && all_begin_lowest rest
let[@def] rec first_edges (p : part_) (more : arrow list) : arrow list = match p with [] -> more | r :: rest -> (match Round_spec.round r with [] -> first_edges rest more | a :: _ -> a :: first_edges rest more)
let[@def] rec first_of_parts (l : part_ list) : arrow list = match l with [] -> [] | p :: rest -> (match p with [] -> first_of_parts rest | r :: _ -> first_edges [ r ] (first_of_parts rest))
let[@def] part_in_order (p : part_) : bool = match p with [] -> false | _ :: holes -> all_begin_lowest p && all_in_order (first_edges holes [])
let[@def] rec each_in_order (l : part_ list) : bool = match l with [] -> true | p :: rest -> part_in_order p && each_in_order rest
let[@def] in_right_order (l : part_ list) : bool = each_in_order l && all_in_order (first_of_parts l)

(* {1 How many} *)
let[@def] rec corners_in (r : ring_) : t = match r with [] -> 0Z | _ :: rest -> 1Z + corners_in rest
let[@def] rec rings_in (p : part_) : t = match p with [] -> 0Z | _ :: rest -> 1Z + rings_in rest
let[@def] rec parts_in (l : part_ list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + parts_in rest
