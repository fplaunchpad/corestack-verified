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
let rec (same_edges @ total) (a : t option list) (i : t) (b : t option list) (j : t) (l : {l : arrow list | edges_from a i l && edges_from b j l}) (k : {k : t | 0Z <= k && k < 8Z * length l}) : {u : unit | out a (i + k) === out b (j + k)} =
  edges_from_def a i l; edges_from_def b j l; length_def l;
  match l with [] -> () | e :: r ->
    edge_told_def a i e; edge_told_def b j e;
    if k < 2Z then same_fraction a i b j e.from_.px k else if k < 4Z then same_fraction a (i + 2Z) b (j + 2Z) e.from_.py (k - 2Z) else if k < 6Z then same_fraction a (i + 4Z) b (j + 4Z) e.to_.px (k - 4Z)
    else if k < 8Z then same_fraction a (i + 6Z) b (j + 6Z) e.to_.py (k - 6Z) else same_edges a (i + 8Z) b (j + 8Z) r (k - 8Z)
(* An outline that is in two questions has the same values in both answers. *)
let (alone_told @ total) (q : question) (r : {r : question | r.fill = q.fill}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j}) (o : {o : outline option | outline_at q.lands i === Some o && outline_at r.lands j === Some o}) (k : {k : t | 0Z <= k && k < how_wide q.fill o}) :
    {u : unit | let a = Question_spec.reply (asked q) in let b = Question_spec.reply (asked r) in not (out a 0Z === Some 0Z) || not (out b 0Z === Some 0Z) || out a (place_of q i + k) === out b (place_of r j + k)} =
  told_at q i; told_at r j; let a = Question_spec.reply (asked q) in let b = Question_spec.reply (asked r) in let m = place_of q i in let n = place_of r j in let l = edges_of q.fill o in
  outline_told_def q.fill a m o; outline_told_def r.fill b n o; how_wide_def q.fill o; reason_is_def a m o (length l); reason_is_def b n o (length l);
  let why = match o with None -> 1Z | Some _ -> if length l = 0Z then 2Z else 0Z in gives_def a m why; gives_def b n why; gives_def a (m + 1Z) (length l); gives_def b (n + 1Z) (length l);
  reply_is q; reply_is r; if why_refused q = 0Z && why_refused r = 0Z && 2Z <= k then same_edges a (m + 2Z) b (n + 2Z) l (k - 2Z) else ()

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
(* The values of the edge number [j], from 0 on. *)
let rec (edge_at_told @ total) (a : t option list) (i : t) (l : {l : arrow list | edges_from a i l}) (j : t) (e : {e : arrow | Edge_plain.edge_at l j === Some e}) : {u : unit | 0Z <= j && edge_told a (i + 8Z * j) e} =
  edges_from_def a i l; Edge_plain.edge_at_def l j; match l with [] -> () | _ :: r -> if j = 0Z then () else edge_at_told a (i + 8Z) r (j - 1Z) e
