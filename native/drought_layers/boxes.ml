(* The edges of an outline as one list for each part, and the box around them: two outlines whose boxes do not overlap share no point, so for a pixel of
   the one the other need not be looked at. *)
open Bigint
open Geometry_spec
open Layers

(* {1 Edges} *)

let[@def] rec joined (a : edge list) (b : edge list) : edge list = match a with [] -> b | e :: rest -> e :: joined rest b
let[@def] rec part_edges (p : part) : edge list = match p with [] -> [] | r :: rest -> joined (ring_edges r) (part_edges rest)
let[@def] rec pieces (o : outline) : piece list = match o with [] -> [] | p :: rest -> { odd = false; edges = part_edges p } :: pieces rest
let[@def] rec all_edges (l : piece list) : edge list = match l with [] -> [] | p :: rest -> joined p.edges (all_edges rest)

let rec (joined_odd @ total) (a : edge list) (b : edge list) (x : t) (y : t) : {u : unit | odd_crossed (joined a b) x y === differ (odd_crossed a x y) (odd_crossed b x y)} =
  joined_def a b; odd_crossed_def a x y; odd_crossed_def (joined a b) x y; match a with [] -> () | _ :: rest -> joined_odd rest b x y
let rec (part_edges_odd @ total) (p : part) (x : t) (y : t) : {u : unit | odd_crossed (part_edges p) x y === in_part p x y} =
  part_edges_def p; in_part_def p x y; odd_crossed_def [] x y; match p with [] -> () | r :: rest -> joined_odd (ring_edges r) (part_edges rest) x y; part_edges_odd rest x y
let rec (pieces_in @ total) (o : outline) (x : t) (y : t) : {u : unit | any_in (pieces o) x y === in_outline o x y} =
  pieces_def o; in_outline_def o x y; any_in_def (pieces o) x y; match o with [] -> () | p :: rest -> part_edges_odd p x y; pieces_in rest x y

let[@def transparent] comes (test : test) (l : edge list) (q : box) : bool = match test with Enter -> one_enters l q | Reach r -> one_near l r q
let[@def transparent] outline_comes (test : test) (o : outline) (q : box) : bool = match test with Enter -> outline_enters o q | Reach r -> outline_near o r q
let[@def transparent] part_comes (test : test) (p : part) (q : box) : bool = match test with Enter -> part_enters p q | Reach r -> part_near p r q
let rec (joined_hit @ total) (test : test) (a : edge list) (b : edge list) (q : box) : {u : unit | any_hit test (joined a b) q === (any_hit test a q || any_hit test b q)} =
  joined_def a b; any_hit_def test a q; any_hit_def test (joined a b) q; match a with [] -> () | _ :: rest -> joined_hit test rest b q
let rec (comes_is @ total) (test : test) (l : edge list) (q : box) : {u : unit | any_hit test l q === comes test l q} =
  any_hit_def test l q; (match test with Enter -> one_enters_def l q | Reach r -> one_near_def l r q); match l with [] -> () | e :: rest -> hit_def test e q; comes_is test rest q
let rec (part_edges_hit @ total) (test : test) (p : part) (q : box) : {u : unit | any_hit test (part_edges p) q === part_comes test p q} =
  part_edges_def p; any_hit_def test [] q; (match test with Enter -> part_enters_def p q | Reach r -> part_near_def p r q);
  match p with [] -> () | r :: rest -> joined_hit test (ring_edges r) (part_edges rest) q; comes_is test (ring_edges r) q; part_edges_hit test rest q
let rec (all_edges_hit @ total) (test : test) (o : outline) (q : box) : {u : unit | any_hit test (all_edges (pieces o)) q === outline_comes test o q} =
  pieces_def o; all_edges_def (pieces o); any_hit_def test [] q; (match test with Enter -> outline_enters_def o q | Reach r -> outline_near_def o r q);
  match o with [] -> () | p :: rest -> joined_hit test (part_edges p) (all_edges (pieces rest)) q; part_edges_hit test p q; all_edges_hit test rest q

(* {1 The box around edges} *)

type bounds = No_edge | Bounds of box
let[@def transparent] holds_corner (b : bounds) (c : corner) : bool =
  match b with No_edge -> false | Bounds b -> b.west <= c.Area_spec.x && c.Area_spec.x <= b.east && b.south <= c.Area_spec.y && c.Area_spec.y <= b.north
let[@def] rec around (b : bounds) (l : edge list) : bool = match l with [] -> true | e :: rest -> holds_corner b e.a && holds_corner b e.b && around b rest
let[@def transparent] wider (a : bounds) (b : bounds) : bool =
  match b with No_edge -> true | Bounds b -> (match a with No_edge -> false | Bounds a -> a.west <= b.west && b.east <= a.east && a.south <= b.south && b.north <= a.north)
let rec (around_wider @ total) (b : bounds) (a : {a : bounds | wider a b}) (l : {l : edge list | around b l}) : {u : unit | around a l} = around_def b l; around_def a l; match l with [] -> () | _ :: rest -> around_wider b a rest
let (with_corner @ total) (b : bounds) (c : corner) : {r : bounds | wider r b && holds_corner r c} =
  let x = c.Area_spec.x in let y = c.Area_spec.y in
  match b with
  | No_edge -> Bounds { west = x; east = x; south = y; north = y }
  | Bounds b -> Bounds { west = (if x < b.west then x else b.west); east = (if b.east < x then x else b.east); south = (if y < b.south then y else b.south); north = (if b.north < y then y else b.north) }
let rec (widened @ total) (b : bounds) (l : edge list) : {r : bounds | wider r b && around r l} =
  match l with
  | [] -> ghost_ (around_def b l); b
  | e :: rest -> let c = with_corner (with_corner b e.a) e.b in let r = widened c rest in ghost_ (around_def r l); r
let[@def] rec around_all (b : bounds) (l : piece list) : bool = match l with [] -> true | p :: rest -> around b p.edges && around_all b rest
let rec (around_all_wider @ total) (b : bounds) (a : {a : bounds | wider a b}) (l : {l : piece list | around_all b l}) : {u : unit | around_all a l} =
  around_all_def b l; around_all_def a l; match l with [] -> () | p :: rest -> around_wider b a p.edges; around_all_wider b a rest
let rec (widened_all @ total) (b : bounds) (l : piece list) : {r : bounds | wider r b && around_all r l} =
  match l with
  | [] -> ghost_ (around_all_def b l); b
  | p :: rest -> let c = widened b p.edges in let r = widened_all c rest in ghost_ (around_wider c r p.edges; around_all_def r l); r

(* {1 No point of an outline is out of its box} *)

let[@def transparent] in_bounds (b : bounds) (x : t) (y : t) : bool = match b with No_edge -> false | Bounds b -> b.west <= x && x < b.east && b.south <= y && y < b.north
(* Outside of these three sides no edge is crossed. *)
let (crossed_in @ total) (b : bounds) (e : {e : edge | holds_corner b e.a && holds_corner b e.b}) (x : t) (y : t) :
    {u : unit | not (crosses e x y) || (match b with No_edge -> false | Bounds b -> x < b.east && b.south <= y && y < b.north)} =
  crosses_def e x y; left_def e x y; match b with No_edge -> () | Bounds b ->
    let _ : {u : unit | (e.b.x - e.a.x) * (y - e.a.y) - (e.b.y - e.a.y) * (x - e.a.x) = (y - e.a.y) * (e.b.x - x) + (e.b.y - y) * (e.a.x - x)} = () in
    if b.east <= x then begin
      let u = y - e.a.y in let v = e.b.y - y in Point_laws.product u (x - e.b.x); Point_laws.product v (x - e.a.x);
      let _ : {w : unit | u * (e.b.x - x) = 0Z - u * (x - e.b.x) && v * (e.a.x - x) = 0Z - v * (x - e.a.x)} = () in () end else ()
let rec (odd_in @ total) (b : bounds) (l : {l : edge list | around b l}) (x : t) (y : t) : {u : unit | not (odd_crossed l x y) || (match b with No_edge -> false | Bounds b -> x < b.east && b.south <= y && y < b.north)} =
  around_def b l; odd_crossed_def l x y; match l with [] -> () | e :: rest -> crossed_in b e x y; odd_in b rest x y
(* West of all corners each edge with one end north of the ray is crossed, and along a ring these are even in number. *)
let (crossed_west @ total) (e : edge) (x : {x : t | x < e.a.x && x < e.b.x}) (y : t) : {u : unit | crosses e x y === differ (y < e.a.y) (y < e.b.y)} =
  crosses_def e x y; left_def e x y; let _ : {u : unit | (e.b.x - e.a.x) * (y - e.a.y) - (e.b.y - e.a.y) * (x - e.a.x) = (y - e.a.y) * (e.b.x - x) + (e.b.y - y) * (e.a.x - x)} = () in
  let u = y - e.a.y in let v = e.b.y - y in Point_laws.product u (e.b.x - x); Point_laws.product v (e.a.x - x);
  let _ : {w : unit | u * (e.b.x - x) = 0Z - (0Z - u) * (e.b.x - x) && v * (e.a.x - x) = 0Z - (0Z - v) * (e.a.x - x)} = () in Point_laws.product (0Z - u) (e.b.x - x); Point_laws.product (0Z - v) (e.a.x - x)
let rec (path_west @ total) (b : bounds) (first : corner) (from : corner) (later : {l : ring | around b (path first from l)}) (x : {x : t | match b with No_edge -> false | Bounds b -> x < b.west}) (y : t) :
    {u : unit | odd_crossed (path first from later) x y === differ (y < from.Area_spec.y) (y < first.Area_spec.y)} =
  let l = path first from later in path_def first from later; around_def b l; odd_crossed_def l x y; odd_crossed_def [] x y;
  match later with [] -> crossed_west { a = from; b = first } x y | c :: rest -> crossed_west { a = from; b = c } x y; path_west b first c rest x y
let rec (joined_around @ total) (b : bounds) (l : edge list) (m : {m : edge list | around b (joined l m)}) : {u : unit | around b l && around b m} =
  joined_def l m; around_def b l; around_def b (joined l m); match l with [] -> () | _ :: rest -> joined_around b rest m
let rec (part_west @ total) (b : bounds) (p : {p : part | around b (part_edges p)}) (x : {x : t | match b with No_edge -> false | Bounds b -> x < b.west}) (y : t) : {u : unit | not (in_part p x y)} =
  part_edges_def p; in_part_def p x y;
  match p with [] -> () | r :: rest ->
    joined_around b (ring_edges r) (part_edges rest); ring_edges_def r; odd_crossed_def [] x y; part_west b rest x y; match r with [] -> () | c :: later -> path_west b c c later x y
let rec (outline_in @ total) (b : bounds) (o : {o : outline | around_all b (pieces o)}) (x : t) (y : t) : {u : unit | not (in_outline o x y) || in_bounds b x y} =
  pieces_def o; around_all_def b (pieces o); in_outline_def o x y;
  match o with [] -> () | p :: rest -> outline_in b rest x y; part_edges_odd p x y; odd_in b (part_edges p) x y; (match b with No_edge -> () | Bounds w -> if x < w.west then part_west b p x y else ())
let[@def] apart_boxes (a : bounds) (b : bounds) : bool =
  match a, b with Bounds a, Bounds b -> a.east <= b.west || b.east <= a.west || a.north <= b.south || b.north <= a.south | _ -> true
