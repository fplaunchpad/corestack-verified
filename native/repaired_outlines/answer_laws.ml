(* What stands in an answer for one outline, whatever the others are. *)
open Bigint
open Land_spec
open Asked_form
open Edge_spec
open Plain
open Rule_plain
open Answer_plain

let (reply_is @ total) (q : question) : {u : unit | let a = Question_spec.reply (asked q) in right_for q a && (out a 0Z === Some 0Z) === (why_refused q = 0Z)} =
  Reading.question_back q; Question_spec.reply_def (asked q); let a = Question_spec.answered q in Rule_laws.question_right q a; Question_spec.answered_def q; right_for_def q a;
  let why = why_refused q in why_refused_def q; Cell_spec.refuse_def why; alone_def a why; gives_def a 0Z why; gives_def a 0Z 0Z
let rec (told_in_list @ total) (fill : t) (a : t option list) (p : t) (l : {l : outline option list | outlines_told fill a p l}) (i : {i : t | 1Z <= i}) :
    {u : unit | match outline_at l i with None -> true | Some o -> outline_told fill a (place_from fill p l i) o} =
  outlines_told_def fill a p l; outline_at_def l i; place_from_def fill p l i; match l with [] -> () | o :: r -> if i = 1Z then () else told_in_list fill a (p + how_wide fill o) r (i - 1Z)
(* The values of the outline number [i], in an answer that is no refusal. *)
let (told_at @ total) (q : question) (i : {i : t | 1Z <= i}) :
    {u : unit | let a = Question_spec.reply (asked q) in match outline_at q.lands i with None -> true | Some o -> not (out a 0Z === Some 0Z) || outline_told q.fill a (place_of q i) o} =
  reply_is q; let a = Question_spec.reply (asked q) in right_for_def q a; place_of_def q i; if why_refused q = 0Z then told_in_list q.fill a 1Z q.lands i else ()

let (same_fraction @ total) (a : t option list) (i : t) (b : t option list) (j : t) (f : {f : Area_spec.fraction | fraction_at a i f && fraction_at b j f}) (k : {k : t | 0Z <= k && k < 2Z}) : {u : unit | out a (i + k) === out b (j + k)} =
  fraction_at_def a i f; fraction_at_def b j f; gives_def a i f.Area_spec.n; gives_def b j f.Area_spec.n; gives_def a (i + 1Z) f.Area_spec.d; gives_def b (j + 1Z) f.Area_spec.d
let (same_value @ total) (a : t option list) (i : t) (b : t option list) (j : t) (v : {v : t | gives a i v && gives b j v}) : {u : unit | out a i === out b j} = gives_def a i v; gives_def b j v
let rec (same_corners @ total) (a : t option list) (i : t) (b : t option list) (j : t) (l : {l : Part_plain.ring_ | corners_from a i l && corners_from b j l}) (k : {k : t | 0Z <= k && k < 4Z * Part_plain.corners_in l}) : {u : unit | out a (i + k) === out b (j + k)} =
  corners_from_def a i l; corners_from_def b j l; Part_plain.corners_in_def l;
  match l with [] -> () | p :: r -> corner_told_def a i p; corner_told_def b j p;
    if k < 2Z then same_fraction a i b j p.px k else if k < 4Z then same_fraction a (i + 2Z) b (j + 2Z) p.py (k - 2Z) else same_corners a (i + 4Z) b (j + 4Z) r (k - 4Z)
let rec (same_rings @ total) (a : t option list) (i : t) (b : t option list) (j : t) (l : {l : Part_plain.part_ | rings_from a i l && rings_from b j l}) (k : {k : t | 0Z <= k && k < rings_wide l}) : {u : unit | out a (i + k) === out b (j + k)} =
  rings_from_def a i l; rings_from_def b j l; rings_wide_def l;
  match l with [] -> () | p :: r -> ring_told_def a i p; ring_told_def b j p; ring_wide_def p; let w = ring_wide p in
    if k = 0Z then same_value a i b j (Part_plain.corners_in p) else if k < w then same_corners a (i + 1Z) b (j + 1Z) p (k - 1Z) else same_rings a (i + w) b (j + w) r (k - w)
let rec (same_parts @ total) (a : t option list) (i : t) (b : t option list) (j : t) (l : {l : Part_plain.part_ list | parts_from a i l && parts_from b j l}) (k : {k : t | 0Z <= k && k < parts_wide l}) : {u : unit | out a (i + k) === out b (j + k)} =
  parts_from_def a i l; parts_from_def b j l; parts_wide_def l;
  match l with [] -> () | p :: r -> part_told_def a i p; part_told_def b j p; let w = 1Z + rings_wide p in
    if k = 0Z then same_value a i b j (Part_plain.rings_in p) else if k < w then same_rings a (i + 1Z) b (j + 1Z) p (k - 1Z) else same_parts a (i + w) b (j + w) r (k - w)
(* An outline that is in two questions has the same values in both answers. *)
let (alone_told @ total) (q : question) (r : {r : question | r.fill = q.fill}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j}) (o : {o : outline option | outline_at q.lands i === Some o && outline_at r.lands j === Some o}) (k : {k : t | 0Z <= k && k < how_wide q.fill o}) :
    {u : unit | let a = Question_spec.reply (asked q) in let b = Question_spec.reply (asked r) in not (out a 0Z === Some 0Z) || not (out b 0Z === Some 0Z) || out a (place_of q i + k) === out b (place_of r j + k)} =
  told_at q i; told_at r j; let a = Question_spec.reply (asked q) in let b = Question_spec.reply (asked r) in let m = place_of q i in let n = place_of r j in let l = given_of q.fill o in
  outline_told_def q.fill a m o; outline_told_def r.fill b n o; how_wide_def q.fill o; parts_told_def a (m + 1Z) l; parts_told_def b (n + 1Z) l;
  reply_is q; reply_is r; if why_refused q = 0Z && why_refused r = 0Z then (if k = 0Z then same_value a m b n (reason_of q.fill o) else if k = 1Z then same_value a (m + 1Z) b (n + 1Z) (Part_plain.parts_in l) else same_parts a (m + 2Z) b (n + 2Z) l (k - 2Z)) else ()

(* {1 The numbers say one list of parts}  Whatever lists of corners are said from a place on, they are the same. *)
let (one_value @ total) (a : t option list) (i : t) (v : {v : t | gives a i v}) (w : {w : t | gives a i w}) : {u : unit | v = w} = gives_def a i v; gives_def a i w
let (one_corner @ total) (a : t option list) (i : t) (p : {p : point | corner_told a i p}) (q : {q : point | corner_told a i q}) : {u : unit | p === q} =
  corner_told_def a i p; corner_told_def a i q; fraction_at_def a i p.px; fraction_at_def a i q.px; fraction_at_def a (i + 2Z) p.py; fraction_at_def a (i + 2Z) q.py;
  one_value a i p.px.Area_spec.n q.px.Area_spec.n; one_value a (i + 1Z) p.px.Area_spec.d q.px.Area_spec.d; one_value a (i + 2Z) p.py.Area_spec.n q.py.Area_spec.n; one_value a (i + 3Z) p.py.Area_spec.d q.py.Area_spec.d
let rec (one_ring_said @ total) (a : t option list) (i : t) (r : {r : Part_plain.ring_ | corners_from a i r}) (s : {s : Part_plain.ring_ | corners_from a i s && Part_plain.corners_in s = Part_plain.corners_in r}) : {u : unit | r === s} =
  corners_from_def a i r; corners_from_def a i s; Part_plain.corners_in_def r; Part_plain.corners_in_def s; 
  match r with [] -> (match s with [] -> () | _ :: m -> Rule_laws.corners_up m) | p :: l -> Rule_laws.corners_up l; (match s with [] -> () | q :: m -> one_corner a i p q; one_ring_said a (i + 4Z) l m)
let rec (rings_up @ total) (l : Part_plain.part_) : {u : unit | 0Z <= Part_plain.rings_in l} = Part_plain.rings_in_def l; match l with [] -> () | _ :: r -> rings_up r
let rec (parts_up @ total) (l : Part_plain.part_ list) : {u : unit | 0Z <= Part_plain.parts_in l} = Part_plain.parts_in_def l; match l with [] -> () | _ :: r -> parts_up r
let rec (one_part_said @ total) (a : t option list) (i : t) (r : {r : Part_plain.part_ | rings_from a i r}) (s : {s : Part_plain.part_ | rings_from a i s && Part_plain.rings_in s = Part_plain.rings_in r}) : {u : unit | r === s} =
  rings_from_def a i r; rings_from_def a i s; Part_plain.rings_in_def r; Part_plain.rings_in_def s;
  match r with [] -> (match s with [] -> () | _ :: m -> rings_up m) | p :: l -> rings_up l; (match s with [] -> () | q :: m ->
    ring_told_def a i p; ring_told_def a i q; one_value a i (Part_plain.corners_in p) (Part_plain.corners_in q); one_ring_said a (i + 1Z) p q; one_part_said a (i + ring_wide p) l m)
let rec (all_parts_said @ total) (a : t option list) (i : t) (r : {r : Part_plain.part_ list | parts_from a i r}) (s : {s : Part_plain.part_ list | parts_from a i s && Part_plain.parts_in s = Part_plain.parts_in r}) : {u : unit | r === s} =
  parts_from_def a i r; parts_from_def a i s; Part_plain.parts_in_def r; Part_plain.parts_in_def s;
  match r with [] -> (match s with [] -> () | _ :: m -> parts_up m) | p :: l -> parts_up l; (match s with [] -> () | q :: m ->
    part_told_def a i p; part_told_def a i q; one_value a i (Part_plain.rings_in p) (Part_plain.rings_in q); one_part_said a (i + 1Z) p q; all_parts_said a (i + 1Z + rings_wide p) l m)
let (one_list_said @ total) (a : t option list) (i : t) (r : {r : Part_plain.part_ list | parts_told a i r}) (s : {s : Part_plain.part_ list | parts_told a i s}) : {u : unit | r === s} =
  parts_told_def a i r; parts_told_def a i s; one_value a i (Part_plain.parts_in r) (Part_plain.parts_in s); all_parts_said a (i + 1Z) r s

(* {1 With and without edges} *)

(* Where no edge is given no point is inside. *)
let (nothing_inside @ total) (fill : In_shapes.Shape_spec.fill) (o : In_shapes.Shape_spec.outline) (w : {w : Edge_plain.location | Edge_plain.is_in_shape fill o w}) : {u : unit | match repaired fill o with [] -> false | _ -> true} =
  Edge_laws.turns_told fill o w; Edge_plain.turns_at_def (repaired fill o) w; Edge_plain.counted_if_def true
(* An edge ends where another one begins, so the edges can be followed. [follower] is the number of one that begins at the point. *)
let rec (follower @ total) (l : arrow list) (w : {w : Edge_plain.location | 0Z < Edge_plain.begin_at l w}) : {i : t | 0Z <= i && (match Edge_plain.edge_at l i with None -> false | Some b -> Edge_plain.begins_at b w)} =
  ghost_ (Edge_plain.begin_at_def l w); match l with
  | [] -> 0Z
  | a :: r -> ghost_ (Edge_plain.counted_if_def (Edge_plain.begins_at a w)); if Edge_plain.begins_at a w then (ghost_ (Edge_plain.edge_at_def l 0Z); 0Z) else let i = follower r w in ghost_ (Edge_plain.edge_at_def l (i + 1Z)); i + 1Z
let (goes_on @ total) (fill : In_shapes.Shape_spec.fill) (o : In_shapes.Shape_spec.outline) (i : t) (a : {a : arrow | Edge_plain.edge_at (repaired fill o) i === Some a}) :
    {j : t | 0Z <= j && j <> i && (match Edge_plain.edge_at (repaired fill o) j with None -> false | Some b -> Edge_plain.begins_at b (Edge_plain.spot_of a.to_))} =
  let l = repaired fill o in let w = Edge_plain.spot_of a.to_ in
  ghost_ (Edge_laws.begin_and_end fill o w; Edge_laws.has_length fill o w i a; Edge_plain.ends_at_def a w; Edge_plain.laid_out_def a w; let p = Edge_plain.spot_of a.from_ in
    let _ : {u : unit | w.In_shapes.Sort_laws.n_ * p.In_shapes.Sort_laws.n_ = p.In_shapes.Sort_laws.n_ * w.In_shapes.Sort_laws.n_} = () in
    Edge_laws.one_of_all Edge_laws.Ending l w i a; Edge_laws.told_def Edge_laws.Ending a w; Edge_laws.counted l w; Edge_plain.counted_if_def true);
  follower l w
