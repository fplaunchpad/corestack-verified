(* Conditions 6 to 9 of the parts as lists of corners, by the numbers of parts, rings and corners. *)
open Bigint
open In_shapes
open Edge_spec
open Edge_plain
open Part_plain
open Part_check
open Part_spec
open Part_laws

(* {1 The same numbers} *)
let[@def] rec found_no (l : Part_walk.found list) (k : t) : Part_walk.found option = match l with [] -> None | f :: rest -> if k = 0Z then Some f else found_no rest (k - 1Z)
let[@def] rings_of_ (f : Part_walk.found) : loop list = f.Part_walk.part.outer :: f.Part_walk.part.holes
let rec (the_found @ total) (l : Part_walk.found list) (k : t) (p : {p : part_ | part_in (given_parts l) k === Some p}) : {f : Part_walk.found | found_no l k === Some f && part_no (parts_only l) k === Some f.Part_walk.part && p === given_rings (rings_of_ f)} =
  ghost_ (given_parts_def l; part_in_def (given_parts l) k; found_no_def l k; parts_only_def l; part_no_def (parts_only l) k);
  match l with [] -> { Part_walk.part = { outer = { pieces = []; deep = 0Z }; holes = [] }; places = [] } | f :: rest -> if k = 0Z then (ghost_ (given_part_def f.Part_walk.part; rings_of__def f; given_rings_def (rings_of_ f)); f) else the_found rest (k - 1Z) p
let rec (the_ring @ total) (l : loop list) (j : t) (r : {r : ring_ | ring_in (given_rings l) j === Some r}) : {s : loop | hole_no l j === Some s && r === given_ring s} =
  ghost_ (given_rings_def l; ring_in_def (given_rings l) j; hole_no_def l j); match l with [] -> { pieces = []; deep = 0Z } | s :: rest -> if j = 0Z then s else the_ring rest (j - 1Z) r
let rec (the_placed @ total) (l : loop list) (places : t list) (j : t) (s : {s : loop | hole_no l j === Some s}) : {r : Ring_check.placed | Ring_check.ring_no (placed_rings l places) j === Some r && r.Ring_check.edges === arrows_of s.pieces} =
  ghost_ (hole_no_def l j; placed_rings_def l places; Ring_check.ring_no_def (placed_rings l places) j);
  match l with [] -> { Ring_check.edges = []; place = 0Z } | r :: rest ->
    if j = 0Z then { Ring_check.edges = arrows_of r.pieces; place = (match places with [] -> 0Z | i :: _ -> i) } else the_placed rest (match places with [] -> [] | _ :: more -> more) (j - 1Z) s
let rec (the_edge @ total) (l : arrow list) (i : t) (p : {p : point | corner_no (Round_spec.corners_of l) i === Some p}) : {a : arrow | edge_at l i === Some a && a.from_ === p} =
  ghost_ (Round_spec.corners_of_def l; corner_no_def (Round_spec.corners_of l) i; edge_at_def l i); match l with [] -> { from_ = p; to_ = p } | a :: rest -> if i = 0Z then a else the_edge rest (i - 1Z) p
let rec (pass_at @ total) (l : {l : Part_walk.found list | rings_pass l}) (k : t) (f : {f : Part_walk.found | found_no l k === Some f}) : {u : unit | Ring_check.rings_right (placed_part f)} =
  rings_pass_def l; found_no_def l k; match l with [] -> () | _ :: rest -> if k = 0Z then () else pass_at rest (k - 1Z) f
let rec (rounds_at @ total) (l : {l : loop list | rounds_are l}) (j : t) (s : {s : loop | hole_no l j === Some s}) : {u : unit | Ring_check.closed (arrows_of s.pieces)} =
  rounds_are_def l; hole_no_def l j; match l with [] -> () | _ :: rest -> if j = 0Z then () else rounds_at rest (j - 1Z) s

(* The place of a ring in the order for condition 9, by the numbers of its part and in it. *)
let[@def] rec place_at (places : t list) (j : t) : t = match places with [] -> 0Z | i :: more -> if j = 0Z then i else place_at more (j - 1Z)
let[@def] order_of (l : Part_walk.found list) (k : t) (j : t) : t = match found_no l k with None -> 0Z | Some f -> place_at f.Part_walk.places j
let rec (place_is @ total) (l : loop list) (places : t list) (j : t) (r : {r : Ring_check.placed | Ring_check.ring_no (placed_rings l places) j === Some r}) : {u : unit | r.Ring_check.place = place_at places j} =
  placed_rings_def l places; Ring_check.ring_no_def (placed_rings l places) j; place_at_def places j;
  match l with [] -> () | _ :: rest -> if j = 0Z then () else (match places with [] -> let e : t list = [] in place_at_def e (j - 1Z); place_is rest e (j - 1Z) r | _ :: more -> place_is rest more (j - 1Z) r)

(* {1 The conditions}  [k] is the number of a part, [j] that of a ring in it, with 0 for the outer one, and [i] that of a corner, all from 0 on. *)
(* A corner [c] of the ring as an edge of the ring that was checked. *)
type seen = { placed : Ring_check.placed; edge_ : arrow }
let (corner_seen @ total) (edges : arrow list) (a : {a : Part_walk.answer | passes_all edges a}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in (given_parts a.Part_walk.found) k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (i : t) (c : {c : point | corner_no r i === Some c}) :
    {s : seen | (match found_no a.Part_walk.found k with None -> false | Some f -> Ring_check.rings_right (placed_part f) && Ring_check.ring_no (placed_part f) j === Some s.placed) && s.placed.Ring_check.place = order_of a.Part_walk.found k j
      && edge_at s.placed.Ring_check.edges i === Some s.edge_ && s.edge_.from_ === c} =
  let l = a.Part_walk.found in ghost_ (passes_all_def edges a); let f = the_found l k p in ghost_ (rings_of__def f; placed_part_def f; pass_at l k f; order_of_def l k j);
  let s = the_ring (rings_of_ f) j r in let q = the_placed (rings_of_ f) f.Part_walk.places j s in ghost_ (place_is (rings_of_ f) f.Part_walk.places j q; given_ring_def s); { placed = q; edge_ = the_edge (arrows_of s.pieces) i c }
(* Condition 6. *)
let (corners_apart @ total) (edges : arrow list) (a : {a : Part_walk.answer | passes_all edges a}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in (given_parts a.Part_walk.found) k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (i : t) (c : {c : point | corner_no r i === Some c}) (n : {n : t | i < n}) (d : {d : point | corner_no r n === Some d}) (u : {u : unit | 0Z <= i}) : {u : unit | not (Touch_check.one_spot c d)} =
  let s = corner_seen edges a k p j r i c in let v = corner_seen edges a k p j r n d in let f = the_found a.Part_walk.found k p in Ring_check.no_corner_twice (placed_part f) j s.placed i n s.edge_ v.edge_
(* Condition 9: [c] and [d] are two corners of the ring, and not both are in rings before it in the order. *)
let (one_corner_in_common @ total) (edges : arrow list) (a : {a : Part_walk.answer | passes_all edges a}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in (given_parts a.Part_walk.found) k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (i : t) (c : {c : point | corner_no r i === Some c}) (n : {n : t | i < n}) (d : {d : point | corner_no r n === Some d})
    (j1 : {j1 : t | 0Z <= j1}) (r1 : {r1 : ring_ | ring_in p j1 === Some r1}) (i1 : t) (c1 : {c1 : point | corner_no r1 i1 === Some c1}) (j2 : {j2 : t | 0Z <= j2}) (r2 : {r2 : ring_ | ring_in p j2 === Some r2}) (i2 : t) (d2 : {d2 : point | corner_no r2 i2 === Some d2})
    (u : {u : unit | 0Z <= i && order_of a.Part_walk.found k j1 < order_of a.Part_walk.found k j && order_of a.Part_walk.found k j2 < order_of a.Part_walk.found k j}) : {u : unit | not (Touch_check.one_spot c1 c && Touch_check.one_spot d2 d)} =
  let s = corner_seen edges a k p j r i c in let v = corner_seen edges a k p j r n d in let s1 = corner_seen edges a k p j1 r1 i1 c1 in let s2 = corner_seen edges a k p j2 r2 i2 d2 in let f = the_found a.Part_walk.found k p in
  Ring_check.one_in_common (placed_part f) j s.placed i n s.edge_ v.edge_ j1 s1.placed i1 s1.edge_ j2 s2.placed i2 s2.edge_
let (order_apart @ total) (edges : arrow list) (a : {a : Part_walk.answer | passes_all edges a}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in (given_parts a.Part_walk.found) k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (n : {n : t | j < n}) (s : {s : ring_ | ring_in p n === Some s}) : {u : unit | order_of a.Part_walk.found k j <> order_of a.Part_walk.found k n} =
  let l = a.Part_walk.found in passes_all_def edges a; let f = the_found l k p in rings_of__def f; placed_part_def f; pass_at l k f; order_of_def l k j; order_of_def l k n; let g = rings_of_ f in
  let x = the_ring g j r in let y = the_ring g n s in let q = the_placed g f.Part_walk.places j x in let v = the_placed g f.Part_walk.places n y in place_is g f.Part_walk.places j q; place_is g f.Part_walk.places n v; Ring_check.places_apart (placed_part f) j n q v

(* Condition 7, and the first half of 8. *)
let rec (all_rounds_at @ total) (l : {l : Part_walk.found list | all_rounds l}) (k : t) (f : {f : Part_walk.found | found_no l k === Some f}) : {u : unit | rounds_are (rings_of_ f)} =
  all_rounds_def l; found_no_def l k; rings_of__def f; match l with [] -> () | _ :: rest -> if k = 0Z then () else all_rounds_at rest (k - 1Z) f
let (ring_turns_once @ total) (edges : arrow list) (a : {a : Part_walk.answer | passes_all edges a}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in (given_parts a.Part_walk.found) k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (w : location) :
    {u : unit | let n = goes_round_it r w in if j = 0Z then n = 0Z || n = 1Z else (n = 0Z || n = -1Z) && (n = 0Z || (match p with [] -> false | outer :: _ -> goes_round_it outer w = 1Z))} =
  let l = a.Part_walk.found in passes_all_def edges a; passing_rounds l; let f = the_found l k p in all_rounds_at l k f; rings_of__def f; let g = rings_of_ f in let s = the_ring g j r in rounds_at g j s; turns_given s w;
  let q = parts_only l in let o = f.Part_walk.part.outer in given_rings_def g; hole_no_def g j; hole_no_def g 0Z; rounds_at g 0Z o; turns_given o w; if j = 0Z then outer_once a.Part_walk.heights q k f.Part_walk.part w else hole_once a.Part_walk.heights q k f.Part_walk.part (j - 1Z) s w
(* The rest of condition 8. *)
let (holes_apart @ total) (edges : arrow list) (a : {a : Part_walk.answer | passes_all edges a}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in (given_parts a.Part_walk.found) k === Some p}) (j : {j : t | 1Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (n : {n : t | j < n}) (v : {v : ring_ | ring_in p n === Some v}) (w : location) : {u : unit | goes_round_it r w = 0Z || goes_round_it v w = 0Z} =
  let l = a.Part_walk.found in passes_all_def edges a; passing_rounds l; let f = the_found l k p in all_rounds_at l k f; rings_of__def f; let g = rings_of_ f in let s = the_ring g j r in let t_ = the_ring g n v in
  rounds_at g j s; rounds_at g n t_; turns_given s w; turns_given t_ w; hole_no_def g j; hole_no_def g n; one_hole_only a.Part_walk.heights (parts_only l) k f.Part_walk.part (j - 1Z) (n - 1Z) s t_ w
let rec (none_given @ total) (l : {l : loop list | rounds_are l}) (w : location) : {u : unit | none_round (given_rings l) w === no_hole_at l w} =
  rounds_are_def l; given_rings_def l; none_round_def (given_rings l) w; no_hole_at_def l w; match l with [] -> () | s :: rest -> turns_given s w; none_given rest w
let (in_part_given @ total) (f : {f : Part_walk.found | rounds_are (rings_of_ f)}) (w : location) : {u : unit | is_in_part (given_rings (rings_of_ f)) w === lies_in f.Part_walk.part w} =
  let g = rings_of_ f in rings_of__def f; rounds_are_def g; given_rings_def g; let p = f.Part_walk.part in is_in_part_def (given_rings g) w; lies_in_def p w; turns_given p.outer w; none_given p.holes w
let (parts_apart @ total) (edges : arrow list) (a : {a : Part_walk.answer | passes_all edges a}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in (given_parts a.Part_walk.found) k === Some p}) (n : {n : t | k < n}) (v : {v : part_ | part_in (given_parts a.Part_walk.found) n === Some v}) (w : location) : {u : unit | not (is_in_part p w && is_in_part v w)} =
  let l = a.Part_walk.found in passes_all_def edges a; passing_rounds l; let f = the_found l k p in let g = the_found l n v in all_rounds_at l k f; all_rounds_at l n g; in_part_given f w; in_part_given g w; no_two_parts a.Part_walk.heights (parts_only l) k n f.Part_walk.part g.Part_walk.part w
(* The order of corners, holes and parts; and each part has a ring and each ring a corner. *)
let (order_right @ total) (edges : arrow list) (a : {a : Part_walk.answer | passes_all edges a}) : {u : unit | in_right_order (given_parts a.Part_walk.found)} = passes_all_def edges a
let rec (each_ordered @ total) (l : {l : part_ list | each_in_order l}) (k : t) (p : {p : part_ | part_in l k === Some p}) : {u : unit | part_in_order p} = each_in_order_def l; part_in_def l k; match l with [] -> () | _ :: rest -> if k = 0Z then () else each_ordered rest (k - 1Z) p
let rec (ring_lowest @ total) (p : {p : part_ | all_begin_lowest p}) (j : t) (r : {r : ring_ | ring_in p j === Some r}) : {u : unit | begins_lowest r} = all_begin_lowest_def p; ring_in_def p j; match p with [] -> () | _ :: rest -> if j = 0Z then () else ring_lowest rest (j - 1Z) r
let rec (higher_at @ total) (q : point) (l : {l : point list | all_higher q l}) (i : t) (c : {c : point | corner_no l i === Some c}) : {u : unit | is_lower q c} = all_higher_def q l; corner_no_def l i; match l with [] -> () | _ :: rest -> if i = 0Z then () else higher_at q rest (i - 1Z) c
let (first_is_lowest @ total) (edges : arrow list) (a : {a : Part_walk.answer | passes_all edges a}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in (given_parts a.Part_walk.found) k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) :
    {u : unit | (match p with [] -> false | _ :: _ -> true) && (match r with [] -> false | _ :: _ -> true)} =
  order_right edges a; let l = given_parts a.Part_walk.found in in_right_order_def l; each_ordered l k p; part_in_order_def p; ring_lowest p j r; begins_lowest_def r
let (corner_after_first @ total) (r : {r : ring_ | begins_lowest r}) (i : {i : t | 1Z <= i}) (c : {c : point | corner_no r i === Some c}) (q : {q : point | corner_no r 0Z === Some q}) : {u : unit | is_lower q c} =
  begins_lowest_def r; corner_no_def r i; corner_no_def r 0Z; match r with [] -> () | _ :: rest -> higher_at q rest (i - 1Z) c
