(* The rings of one part as lists of edges: each is closed and not empty, passes no corner twice, and touches those before it in at most one corner. *)
open Bigint
open Edge_spec
open Edge_plain
open Touch_check
open Touch_laws

(* A ring, and its place in the order in which the rings of the part are put together. *)
type placed = { edges : arrow list; place : t }

let[@def] rec follow (first : point) (l : arrow list) : bool = match l with [] -> false | a :: rest -> (match rest with [] -> same_spot a.to_ first | b :: _ -> same_spot a.to_ b.from_ && follow first rest)
let[@def] closed (l : arrow list) : bool = match l with [] -> false | a :: _ -> follow a.from_ l
let[@def] rec all_closed (l : placed list) : bool = match l with [] -> true | r :: rest -> closed r.edges && all_closed rest
let[@def] rec corners_and (k : t) (l : arrow list) (more : entry list) : entry list = match l with [] -> more | a :: rest -> { spot = a.from_; turn = k } :: corners_and k rest more
let[@def] rec all_corners (l : placed list) : entry list = match l with [] -> [] | r :: rest -> corners_and r.place r.edges (all_corners rest)
(* One entry for each ring, for the places alone. *)
let[@def] rec places (l : placed list) : entry list = match l with [] -> [] | r :: rest -> (match r.edges with [] -> places rest | a :: _ -> { spot = a.from_; turn = r.place } :: places rest)
let[@def] rings_right (l : placed list) : bool = all_closed l && few_touch (all_corners l) && (let p = put_in_order true (places l) in all_right p && strictly true p)

let[@def] rec ring_no (l : placed list) (i : t) : placed option = match l with [] -> None | r :: rest -> if i = 0Z then Some r else ring_no rest (i - 1Z)
let[@def transparent] at_place (r : placed) (a : arrow) : entry = { spot = a.from_; turn = r.place }

let rec (corner_there @ total) (k : t) (l : arrow list) (more : entry list) (i : t) (a : {a : arrow | edge_at l i === Some a}) : {u : unit | 0Z < times_in { spot = a.from_; turn = k } (corners_and k l more)} =
  let x = { spot = a.from_; turn = k } in edge_at_def l i; corners_and_def k l more; times_in_def x (corners_and k l more);
  match l with [] -> () | b :: rest -> let y = { spot = b.from_; turn = k } in entry_same y x; times_up x (corners_and k rest more); if i = 0Z then () else corner_there k rest more (i - 1Z) a
let rec (more_there @ total) (x : entry) (k : t) (l : arrow list) (more : entry list) : {u : unit | times_in x more <= times_in x (corners_and k l more)} =
  corners_and_def k l more; times_in_def x (corners_and k l more); match l with [] -> () | _ :: rest -> more_there x k rest more
let rec (among_all @ total) (l : placed list) (n : t) (r : {r : placed | ring_no l n === Some r}) (i : t) (a : {a : arrow | edge_at r.edges i === Some a}) : {u : unit | 0Z < times_in (at_place r a) (all_corners l)} =
  ring_no_def l n; all_corners_def l; match l with [] -> () | s :: rest -> if n = 0Z then corner_there r.place r.edges (all_corners rest) i a else (among_all rest (n - 1Z) r i a; more_there (at_place r a) s.place s.edges (all_corners rest))
(* The same corner at two places of a ring counts twice. *)
let rec (twice_there @ total) (k : t) (l : arrow list) (more : entry list) (i : {i : t | 0Z <= i}) (j : {j : t | i < j}) (a : {a : arrow | edge_at l i === Some a}) (b : {b : arrow | edge_at l j === Some b && b.from_ === a.from_}) :
    {u : unit | 1Z < times_in { spot = a.from_; turn = k } (corners_and k l more)} =
  let x = { spot = a.from_; turn = k } in edge_at_def l i; edge_at_def l j; corners_and_def k l more; times_in_def x (corners_and k l more);
  match l with [] -> () | c :: rest -> let y = { spot = c.from_; turn = k } in entry_same y x; if i = 0Z then corner_there k rest more (j - 1Z) b else (twice_there k rest more (i - 1Z) (j - 1Z) a b; times_up x (corners_and k rest more))
let rec (twice_among @ total) (l : placed list) (n : t) (r : {r : placed | ring_no l n === Some r}) (i : {i : t | 0Z <= i}) (j : {j : t | i < j}) (a : {a : arrow | edge_at r.edges i === Some a}) (b : {b : arrow | edge_at r.edges j === Some b && b.from_ === a.from_}) :
    {u : unit | 1Z < times_in (at_place r a) (all_corners l)} =
  ring_no_def l n; all_corners_def l; match l with [] -> () | s :: rest -> if n = 0Z then twice_there r.place r.edges (all_corners rest) i j a b else (twice_among rest (n - 1Z) r i j a b; more_there (at_place r a) s.place s.edges (all_corners rest))

(* {1 What the check says, by the numbers of rings and edges} *)

(* Condition 6. *)
let (no_corner_twice @ total) (l : {l : placed list | rings_right l}) (n : t) (r : {r : placed | ring_no l n === Some r}) (i : {i : t | 0Z <= i}) (j : {j : t | i < j}) (a : {a : arrow | edge_at r.edges i === Some a}) (b : {b : arrow | edge_at r.edges j === Some b}) :
    {u : unit | not (one_spot a.from_ b.from_)} =
  rings_right_def l; among_all l n r i a; among_all l n r j b; if one_spot a.from_ b.from_ then (one_visit (all_corners l) (at_place r a) (at_place r b); twice_among l n r i j a b) else ()
(* Condition 9: the ring [r] has the corners of its edges [a] and [b] in common with rings before it, so they are one edge. *)
let (one_in_common @ total) (l : {l : placed list | rings_right l}) (n : t) (r : {r : placed | ring_no l n === Some r}) (i : {i : t | 0Z <= i}) (j : {j : t | i < j}) (a : {a : arrow | edge_at r.edges i === Some a}) (b : {b : arrow | edge_at r.edges j === Some b})
    (n1 : t) (s : {s : placed | ring_no l n1 === Some s && s.place < r.place}) (k : t) (c : {c : arrow | edge_at s.edges k === Some c}) (n2 : t) (v : {v : placed | ring_no l n2 === Some v && v.place < r.place}) (m : t) (d : {d : arrow | edge_at v.edges m === Some d}) :
    {u : unit | not (one_spot c.from_ a.from_ && one_spot d.from_ b.from_)} =
  rings_right_def l; among_all l n r i a; among_all l n r j b; among_all l n1 s k c; among_all l n2 v m d; no_corner_twice l n r i j a b; 
  if one_spot c.from_ a.from_ && one_spot d.from_ b.from_ then (one_touch (all_corners l) (at_place r a) (at_place r b) (at_place s c) (at_place v d); one_spot_def a.from_ a.from_) else ()

(* {1 The order is one}  No two rings have one place in it, and no ring is empty. *)
let rec (closed_told @ total) (l : {l : placed list | all_closed l}) (n : t) (r : {r : placed | ring_no l n === Some r}) : {u : unit | closed r.edges} = all_closed_def l; ring_no_def l n; match l with [] -> () | _ :: rest -> if n = 0Z then () else closed_told rest (n - 1Z) r
let[@def] first_entry (r : placed) : entry option = match r.edges with [] -> None | a :: _ -> Some { spot = a.from_; turn = r.place }
let rec (place_there @ total) (l : placed list) (n : t) (r : {r : placed | ring_no l n === Some r}) (x : {x : entry | first_entry r === Some x}) : {u : unit | 0Z < times_in x (places l)} =
  ring_no_def l n; places_def l; first_entry_def r; times_in_def x (places l);
  match l with [] -> () | s :: rest -> times_up x (places rest); entry_same x x; if n = 0Z then () else place_there rest (n - 1Z) r x
let rec (two_places @ total) (l : placed list) (n : {n : t | 0Z <= n}) (m : {m : t | n < m}) (r : {r : placed | ring_no l n === Some r}) (s : {s : placed | ring_no l m === Some s}) (x : {x : entry | first_entry r === Some x && first_entry s === Some x}) : {u : unit | 1Z < times_in x (places l)} =
  ring_no_def l n; ring_no_def l m; places_def l; first_entry_def r; times_in_def x (places l);
  match l with [] -> () | _ :: rest -> times_up x (places rest); entry_same x x; if n = 0Z then place_there rest (m - 1Z) s x else two_places rest (n - 1Z) (m - 1Z) r s x
let (places_apart @ total) (l : {l : placed list | rings_right l}) (n : {n : t | 0Z <= n}) (m : {m : t | n < m}) (r : {r : placed | ring_no l n === Some r}) (s : {s : placed | ring_no l m === Some s}) : {u : unit | r.place <> s.place} =
  rings_right_def l; closed_told l n r; closed_told l m s; closed_def r.edges; closed_def s.edges; first_entry_def r; first_entry_def s; let p = put_in_order true (places l) in
  match r.edges with [] -> () | a :: _ -> (match s.edges with [] -> () | b :: _ ->
    let x = { spot = a.from_; turn = r.place } in let y = { spot = b.from_; turn = s.place } in place_there l n r x; place_there l m s y; order_kept true x (places l); order_kept true y (places l); entry_same x y;
    if same_entry x y then (two_places l n m r s x; each_once true p x) else (one_first true p x y; goes_before_def true x y; goes_before_def true y x))

(* A closed ring is the one that goes round its corners. *)
let rec (follow_told @ total) (first : point) (l : {l : arrow list | follow first l}) : {u : unit | Round_spec.on_from first (Round_spec.corners_of l) === l} =
  follow_def first l; Round_spec.corners_of_def l; Round_spec.on_from_def first (Round_spec.corners_of l);
  match l with [] -> () | a :: rest -> (match rest with [] -> Round_spec.corners_of_def rest; spot_same a.to_ first | b :: _ -> Round_spec.corners_of_def rest; spot_same a.to_ b.from_; follow_told first rest)
let (closed_round @ total) (l : {l : arrow list | closed l}) : {u : unit | Round_spec.round (Round_spec.corners_of l) === l} =
  closed_def l; Round_spec.corners_of_def l; Round_spec.round_def (Round_spec.corners_of l); match l with [] -> () | a :: _ -> follow_told a.from_ l
