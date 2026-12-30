(* The order of the corners of a ring, of the holes of a part and of the parts, by the first two corners of each ring; and the places of the values in an answer. *)
open Bigint
open Edge_spec
open Edge_plain
open Part_plain
open Given_laws
open Rule_plain

(* The first edge of a ring: from its first corner to its second one, or back to the first when there is no other. *)
let[@def] first_edge (r : ring_) (a : arrow) : bool = match r with [] -> false | c :: rest -> Touch_check.same_spot a.from_ c && (match rest with [] -> Touch_check.same_spot a.to_ c | d :: _ -> Touch_check.same_spot a.to_ d)
let (edge_first @ total) (r : ring_) : {u : unit | match Round_spec.round r with [] -> (match r with [] -> true | _ :: _ -> false) | a :: _ -> first_edge r a} =
  Round_spec.round_def r; match r with [] -> () | c :: rest -> Round_spec.on_from_def c r; (match rest with [] -> let a = { from_ = c; to_ = c } in Touch_check.spot_same c c; first_edge_def r a | d :: _ -> let a = { from_ = c; to_ = d } in Touch_check.spot_same c c; Touch_check.spot_same d d; first_edge_def r a)
let (corners_first @ total) (r : ring_) (a : {a : arrow | first_edge r a}) (c : {c : point | corner_no r 0Z === Some c}) (d : {d : point | corner_no r 1Z === Some d}) : {u : unit | a.from_ === c && a.to_ === d} =
  first_edge_def r a; corner_no_def r 0Z; corner_no_def r 1Z; match r with [] -> () | e :: rest -> Touch_check.spot_same a.from_ e; corner_no_def rest 0Z; (match rest with [] -> () | f :: _ -> Touch_check.spot_same a.to_ f)
(* The first edge of the ring number [j] is number [j] of the first edges. *)
let rec (first_at @ total) (p : {p : part_ | all_begin_lowest p}) (more : arrow list) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) : {a : arrow | edge_at (first_edges p more) j === Some a && first_edge r a} =
  ghost_ (all_begin_lowest_def p; first_edges_def p more; ring_in_def p j; edge_at_def (first_edges p more) j);
  match p with
  | [] -> let f = { Area_spec.n = 0Z; d = 1Z } in let c = { px = f; py = f } in { from_ = c; to_ = c }
  | s :: rest -> ghost_ (begins_lowest_def s; edge_first s); if j = 0Z then (match Round_spec.round s with a :: _ -> a | [] -> let f = { Area_spec.n = 0Z; d = 1Z } in let c = { px = f; py = f } in { from_ = c; to_ = c }) else first_at rest more (j - 1Z) r
let rec (first_of_part @ total) (l : {l : part_ list | each_in_order l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) (r : {r : ring_ | ring_in p 0Z === Some r}) : {a : arrow | edge_at (first_of_parts l) k === Some a && first_edge r a} =
  ghost_ (each_in_order_def l; first_of_parts_def l; part_in_def l k; edge_at_def (first_of_parts l) k);
  match l with
  | [] -> let f = { Area_spec.n = 0Z; d = 1Z } in let c = { px = f; py = f } in { from_ = c; to_ = c }
  | q :: rest ->
    ghost_ (part_in_order_def q; all_begin_lowest_def q; ring_in_def q 0Z);
    (match q with
     | [] -> let f = { Area_spec.n = 0Z; d = 1Z } in let c = { px = f; py = f } in { from_ = c; to_ = c }
     | s :: _ -> ghost_ (begins_lowest_def s; edge_first s; let e : part_ = [] in first_edges_def [ s ] (first_of_parts rest); first_edges_def e (first_of_parts rest));
       if k = 0Z then (match Round_spec.round s with a :: _ -> a | [] -> let f = { Area_spec.n = 0Z; d = 1Z } in let c = { px = f; py = f } in { from_ = c; to_ = c }) else first_of_part rest (k - 1Z) p r)
let (two_in_order @ total) (l : {l : arrow list | all_in_order l}) (i : t) (a : {a : arrow | edge_at l i === Some a}) (b : {b : arrow | edge_at l (i + 1Z) === Some b}) : {u : unit | Written_laws.by_place a.from_ b.from_ && (not (Written_laws.at_one_place a.from_ b.from_) || Written_laws.by_place a.to_ b.to_)} =
  Written_laws.neighbours_at l i a b; Written_laws.in_order_by_numbers a b
(* Two neighbours among the holes. *)
let (holes_ordered @ total) (l : {l : part_ list | in_right_order l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) (j : {j : t | 1Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (s : {s : ring_ | ring_in p (j + 1Z) === Some s})
    (c : {c : point | corner_no r 0Z === Some c}) (d : {d : point | corner_no r 1Z === Some d}) (e : {e : point | corner_no s 0Z === Some e}) (f : {f : point | corner_no s 1Z === Some f}) : {u : unit | Written_laws.by_place c e && (not (Written_laws.at_one_place c e) || Written_laws.by_place d f)} =
  in_right_order_def l; each_ordered l k p; part_in_order_def p; all_begin_lowest_def p; ring_in_def p j; ring_in_def p (j + 1Z);
  match p with [] -> () | _ :: holes -> let none : arrow list = [] in let a = first_at holes none (j - 1Z) r in let b = first_at holes none j s in corners_first r a c d; corners_first s b e f; two_in_order (first_edges holes none) (j - 1Z) a b
(* Two neighbours among the parts, by their outer rings. *)
let (parts_ordered @ total) (l : {l : part_ list | in_right_order l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) (q : {q : part_ | part_in l (k + 1Z) === Some q}) (r : {r : ring_ | ring_in p 0Z === Some r}) (s : {s : ring_ | ring_in q 0Z === Some s})
    (c : {c : point | corner_no r 0Z === Some c}) (d : {d : point | corner_no r 1Z === Some d}) (e : {e : point | corner_no s 0Z === Some e}) (f : {f : point | corner_no s 1Z === Some f}) : {u : unit | Written_laws.by_place c e && (not (Written_laws.at_one_place c e) || Written_laws.by_place d f)} =
  in_right_order_def l; let a = first_of_part l k p r in let b = first_of_part l (k + 1Z) q s in corners_first r a c d; corners_first s b e f; two_in_order (first_of_parts l) k a b
(* The first corner of a ring is before each other one. *)
let (corner_first @ total) (l : {l : part_ list | in_right_order l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) (j : t) (r : {r : ring_ | ring_in p j === Some r}) (n : {n : t | 1Z <= n}) (c : {c : point | corner_no r 0Z === Some c}) (d : {d : point | corner_no r n === Some d}) :
    {u : unit | Written_laws.by_place c d && not (Written_laws.at_one_place c d)} =
  in_right_order_def l; each_ordered l k p; part_in_order_def p; ring_lowest p j r; corner_after_first r n d c; is_lower_def c d; is_less_def c.py d.py; is_less_def d.py c.py; is_less_def c.px d.px; Written_laws.by_place_def c d; Written_laws.at_one_place_def c d

(* {1 Places}  Where the part number [k] of the parts [l] stands, when the first one stands at [i], and the ring number [j] of a part. *)
let[@def] rec part_from (i : t) (l : part_ list) (k : t) : t = match l with [] -> i | p :: rest -> if k = 0Z then i else part_from (i + 1Z + rings_wide p) rest (k - 1Z)
let[@def] rec ring_from (i : t) (p : part_) (j : t) : t = match p with [] -> i | r :: rest -> if j = 0Z then i else ring_from (i + ring_wide r) rest (j - 1Z)
let rec (part_stands @ total) (a : t option list) (i : t) (l : {l : part_ list | parts_from a i l}) (k : t) (p : {p : part_ | part_in l k === Some p}) : {u : unit | part_told a (part_from i l k) p} =
  parts_from_def a i l; part_from_def i l k; part_in_def l k; match l with [] -> () | q :: rest -> if k = 0Z then () else part_stands a (i + 1Z + rings_wide q) rest (k - 1Z) p
let rec (ring_stands @ total) (a : t option list) (i : t) (p : {p : part_ | rings_from a i p}) (j : t) (r : {r : ring_ | ring_in p j === Some r}) : {u : unit | ring_told a (ring_from i p j) r} =
  rings_from_def a i p; ring_from_def i p j; ring_in_def p j; match p with [] -> () | s :: rest -> if j = 0Z then () else ring_stands a (i + ring_wide s) rest (j - 1Z) r
let rec (corner_stands @ total) (a : t option list) (i : t) (r : {r : ring_ | corners_from a i r}) (n : t) (c : {c : point | corner_no r n === Some c}) : {u : unit | corner_told a (i + 4Z * n) c} =
  corners_from_def a i r; corner_no_def r n; match r with [] -> () | _ :: rest -> if n = 0Z then () else corner_stands a (i + 4Z) rest (n - 1Z) c
let (corner_values @ total) (a : t option list) (i : t) (l : {l : part_ list | parts_told a i l}) (k : t) (p : {p : part_ | part_in l k === Some p}) (j : t) (r : {r : ring_ | ring_in p j === Some r}) (n : t) (c : {c : point | corner_no r n === Some c}) :
    {u : unit | let m = part_from (i + 1Z) l k in let s = ring_from (m + 1Z) p j in let v = s + 1Z + 4Z * n in Plain.gives a i (parts_in l) && Plain.gives a m (rings_in p) && Plain.gives a s (corners_in r)
      && Plain.gives a v c.px.Area_spec.n && Plain.gives a (v + 1Z) c.px.Area_spec.d && Plain.gives a (v + 2Z) c.py.Area_spec.n && Plain.gives a (v + 3Z) c.py.Area_spec.d} =
  parts_told_def a i l; part_stands a (i + 1Z) l k p; let m = part_from (i + 1Z) l k in part_told_def a m p; ring_stands a (m + 1Z) p j r; let s = ring_from (m + 1Z) p j in ring_told_def a s r; corner_stands a (s + 1Z) r n c;
  let v = s + 1Z + 4Z * n in corner_told_def a v c; fraction_at_def a v c.px; fraction_at_def a (v + 2Z) c.py
