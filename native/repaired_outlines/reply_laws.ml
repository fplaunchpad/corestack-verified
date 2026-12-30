(* What the rule asks for, said of the numbers of the reply: of whatever parts, as lists of corners, stand there from the place of an outline on. *)
open Bigint
open In_shapes
open Land_spec
open Asked_form
open Edge_spec
open Edge_plain
open Part_plain
open Rule_plain
open Answer_plain

(* The outline number [i] has reason 0 in the reply, and [l] is said behind it. *)
let[@def] said (q : question) (i : t) (l : part_ list) : bool =
  let a = Question_spec.reply (asked q) in let m = place_of q i in Plain.gives a 0Z 0Z && Plain.gives a m 0Z && parts_told a (m + 1Z) l
(* The edges of conditions 1 to 4. *)
let[@def] edges_behind (fill : t) (o : outline) : arrow list = repaired (Question_spec.fill_of fill) (Question_spec.shape_of o)
let (behind @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) : {a : Part_walk.answer | Part_spec.passes_all (edges_behind q.fill o) a && Part_spec.given_parts a.Part_walk.found === l && (match l with [] -> false | _ :: _ -> true)} =
  let fill = Question_spec.fill_of q.fill in let shape = Question_spec.shape_of o in let b = Border_spec.border fill shape in let a = Part_walk.find_parts (Part_spec.pieces_in_order b) in
  ghost_ (said_def q i l; Answer_laws.told_at q i; let r = Question_spec.reply (asked q) in let m = place_of q i in Plain.gives_def r 0Z 0Z; outline_told_def q.fill r m (Some o); reason_of_def q.fill (Some o); given_of_def q.fill (Some o); parts_of_def q.fill o;
    Answer_laws.one_value r m 0Z (reason_of q.fill (Some o)); Answer_laws.one_list_said r (m + 1Z) l (given_of q.fill (Some o)); Part_spec.parts_given_def fill shape; Part_spec.parts_of_def fill shape; Part_spec.parts_from_def b; edges_behind_def q.fill o; repaired_def fill shape); a

(* A point is in the shape exactly when it is in one of the parts. *)
let (shape_is_parts @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) (w : location) : {u : unit | is_in_shape (Question_spec.fill_of q.fill) (Question_spec.shape_of o) w === Sum_laws.in_some_part l w} =
  let a = behind q i o l in edges_behind_def q.fill o; Sum_laws.shape_is_parts (Question_spec.fill_of q.fill) (Question_spec.shape_of o) a w
(* Whichever outline: the reason is 2 only when there is no edge, and without an edge it is 2 or 3. *)
let (two_for_no_edge @ total) (fill : t) (o : outline) : {u : unit | let why = reason_of fill (Some o) in let none = (match edges_behind fill o with [] -> true | _ :: _ -> false) in (why = 0Z || why = 2Z || why = 3Z) && (not (why = 2Z) || none) && (not (why = 0Z) || not none)} =
  let f = Question_spec.fill_of fill in let shape = Question_spec.shape_of o in let b = Border_spec.border f shape in let a = Part_walk.find_parts (Part_spec.pieces_in_order b) in
  reason_of_def fill (Some o); parts_of_def fill o; Part_spec.parts_given_def f shape; Part_spec.parts_of_def f shape; Part_spec.parts_from_def b; edges_behind_def fill o; repaired_def f shape;
  if Part_spec.passes_all (edges_behind fill o) a then Sum_laws.no_part_no_edge (edges_behind fill o) a else ()

(* Condition 5: each edge stands in the rings as often as in the one list of edges, where each stands once. *)
let (edges_of_rings @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) (x : arrow) : {u : unit | often_in_all x l = often x (edges_behind q.fill o)} = let a = behind q i o l in let e = edges_behind q.fill o in Part_laws.edges_each_once e a x
(* No part is without a ring, and no ring without a corner. *)
let (none_empty @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) : {u : unit | (match p with [] -> false | _ :: _ -> true) && (match r with [] -> false | _ :: _ -> true)} = let a = behind q i o l in let e = edges_behind q.fill o in Given_laws.first_is_lowest e a k p j r
(* Condition 6. *)
let (no_corner_twice @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (n : {n : t | 0Z <= n}) (c : {c : point | corner_no r n === Some c}) (m : {m : t | n < m}) (d : {d : point | corner_no r m === Some d}) : {u : unit | not (Touch_check.one_spot c d)} = let a = behind q i o l in let e = edges_behind q.fill o in Given_laws.corners_apart e a k p j r n c m d ()
(* Condition 7, and that a hole goes round a point only where the outer ring does. *)
let (once_or_not @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (w : location) :
    {u : unit | let n = goes_round_it r w in if j = 0Z then n = 0Z || n = 1Z else (n = 0Z || n = -1Z) && (n = 0Z || (match p with [] -> false | outer :: _ -> goes_round_it outer w = 1Z))} = let a = behind q i o l in let e = edges_behind q.fill o in Given_laws.ring_turns_once e a k p j r w
(* The rest of condition 8. *)
let (no_other_hole @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) (j : {j : t | 1Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (n : {n : t | j < n}) (v : {v : ring_ | ring_in p n === Some v}) (w : location) : {u : unit | goes_round_it r w = 0Z || goes_round_it v w = 0Z} = let a = behind q i o l in let e = edges_behind q.fill o in Given_laws.holes_apart e a k p j r n v w
let (no_other_part @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) (n : {n : t | k < n}) (v : {v : part_ | part_in l n === Some v}) (w : location) : {u : unit | not (is_in_part p w && is_in_part v w)} = let a = behind q i o l in let e = edges_behind q.fill o in Given_laws.parts_apart e a k p n v w
(* Condition 9: the place of the ring number [j] of the part number [k] in an order. No two rings of a part have one place, and two corners of a ring are not both in rings before it. *)
let (order_there @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) (k : t) (j : t) : {n : t | n = Given_laws.order_of (behind q i o l).Part_walk.found k j} = Given_laws.order_of (behind q i o l).Part_walk.found k j
let (one_place_each @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (n : {n : t | j < n}) (s : {s : ring_ | ring_in p n === Some s}) : {u : unit | order_there q i o l k j <> order_there q i o l k n} = let a = behind q i o l in let e = edges_behind q.fill o in Given_laws.order_apart e a k p j r n s
let (one_in_common @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) (j : {j : t | 0Z <= j}) (r : {r : ring_ | ring_in p j === Some r}) (n : {n : t | 0Z <= n}) (c : {c : point | corner_no r n === Some c}) (m : {m : t | n < m}) (d : {d : point | corner_no r m === Some d})
    (j1 : {j1 : t | 0Z <= j1}) (r1 : {r1 : ring_ | ring_in p j1 === Some r1}) (i1 : t) (c1 : {c1 : point | corner_no r1 i1 === Some c1}) (j2 : {j2 : t | 0Z <= j2}) (r2 : {r2 : ring_ | ring_in p j2 === Some r2}) (i2 : t) (d2 : {d2 : point | corner_no r2 i2 === Some d2})
    (u : {u : unit | order_there q i o l k j1 < order_there q i o l k j && order_there q i o l k j2 < order_there q i o l k j}) : {u : unit | not (Touch_check.one_spot c1 c && Touch_check.one_spot d2 d)} =
  let a = behind q i o l in let e = edges_behind q.fill o in Given_laws.one_corner_in_common e a k p j r n c m d j1 r1 i1 c1 j2 r2 i2 d2 ()
(* The order in which corners, holes and parts are given. *)
let (order_is_right @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) : {u : unit | in_right_order l} = let a = behind q i o l in let e = edges_behind q.fill o in Given_laws.order_right e a

(* {1 The parts that are said}  An outline with reason 0 has parts that are said in the reply, and in one way only. *)
let (parts_there @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (u : {u : unit | let a = Question_spec.reply (asked q) in Plain.gives a 0Z 0Z && Plain.gives a (place_of q i) 0Z}) : {l : part_ list | said q i l} =
  let l = given_of q.fill (Some o) in ghost_ (Answer_laws.told_at q i; let r = Question_spec.reply (asked q) in let m = place_of q i in Plain.gives_def r 0Z 0Z; outline_told_def q.fill r m (Some o); said_def q i l); l
let (one_way @ total) (q : question) (i : t) (l : {l : part_ list | said q i l}) (m : {m : part_ list | said q i m}) : {u : unit | l === m} =
  said_def q i l; said_def q i m; Answer_laws.one_list_said (Question_spec.reply (asked q)) (place_of q i + 1Z) l m
let (each_once @ total) (fill : t) (o : outline) (x : arrow) : {u : unit | often x (edges_behind fill o) <= 1Z} = edges_behind_def fill o; Once_laws.each_edge_once (Question_spec.fill_of fill) (Question_spec.shape_of o) x
let (said_at @ total) (q : question) (i : t) (l : {l : part_ list | said q i l}) (k : t) (p : {p : part_ | part_in l k === Some p}) (j : t) (r : {r : ring_ | ring_in p j === Some r}) (n : t) (c : {c : point | corner_no r n === Some c}) :
    {u : unit | let a = Question_spec.reply (asked q) in let m = First_laws.part_from (place_of q i + 2Z) l k in let s = First_laws.ring_from (m + 1Z) p j in let v = s + 1Z + 4Z * n in
      Plain.gives a (place_of q i + 1Z) (parts_in l) && Plain.gives a m (rings_in p) && Plain.gives a s (corners_in r) && Plain.gives a v c.px.Area_spec.n && Plain.gives a (v + 1Z) c.px.Area_spec.d && Plain.gives a (v + 2Z) c.py.Area_spec.n && Plain.gives a (v + 3Z) c.py.Area_spec.d} =
  said_def q i l; First_laws.corner_values (Question_spec.reply (asked q)) (place_of q i + 1Z) l k p j r n c
let (reason_told @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline option | outline_at q.lands i === Some o}) :
    {u : unit | let a = Question_spec.reply (asked q) in let p = place_of q i in not (Plain.out a 0Z === Some 0Z) || (match o with
      | None -> Plain.out a p === Some 1Z && Plain.out a (p + 1Z) === Some 0Z
      | Some s -> (match repaired (Question_spec.fill_of q.fill) (Question_spec.shape_of s) with [] -> (Plain.out a p === Some 2Z || Plain.out a p === Some 3Z) && Plain.out a (p + 1Z) === Some 0Z | _ :: _ -> Plain.out a p === Some 0Z || Plain.out a p === Some 3Z && Plain.out a (p + 1Z) === Some 0Z))} =
  Answer_laws.told_at q i; let a = Question_spec.reply (asked q) in let p = place_of q i in outline_told_def q.fill a p o; let l = given_of q.fill o in parts_told_def a (p + 1Z) l; Plain.gives_def a p (reason_of q.fill o); Plain.gives_def a (p + 1Z) (parts_in l); given_of_def q.fill o; reason_of_def q.fill o; parts_in_def l;
  match o with None -> () | Some s -> two_for_no_edge q.fill s; edges_behind_def q.fill s
let (outer_there @ total) (q : question) (i : {i : t | 1Z <= i}) (o : {o : outline | outline_at q.lands i === Some (Some o)}) (l : {l : part_ list | said q i l}) (k : {k : t | 0Z <= k}) (p : {p : part_ | part_in l k === Some p}) : {u : unit | match p with [] -> false | r :: _ -> (match r with [] -> false | _ :: _ -> true)} =
  let a = behind q i o l in Given_laws.order_right (edges_behind q.fill o) a; in_right_order_def l; Given_laws.each_ordered l k p; part_in_order_def p; all_begin_lowest_def p; match p with [] -> () | r :: _ -> begins_lowest_def r
