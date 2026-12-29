(* Section 4 quickly: for each row of a map only the edges that can matter in it are looked at. *)
open Bigint
open Shape_spec
open Map_spec
open Point_laws
open Distance_laws
open Frame_laws
open Quick_near

(* {1 In the outline}  A part is taken as one list of the edges of all its rings. *)

let[@def] rec part_lists (o : outline) : edge list list = match o with [] -> [] | p :: rest -> part_edges p :: part_lists rest
let[@def] rec one_odd (l : edge list list) (x : t) (y : t) : bool = match l with [] -> false | k :: rest -> odd_crossed k x y || one_odd rest x y
let rec (odd_two @ total) (k : edge list) (l : edge list) (x : t) (y : t) : {u : unit | odd_crossed (edges_and k l) x y === differ (odd_crossed k x y) (odd_crossed l x y)} =
  edges_and_def k l; odd_crossed_def k x y; odd_crossed_def (edges_and k l) x y; match k with [] -> () | _ :: rest -> odd_two rest l x y
let rec (part_is @ total) (p : part) (x : t) (y : t) : {u : unit | odd_crossed (part_edges p) x y === in_part p x y} =
  part_edges_def p; in_part_def p x y; odd_crossed_def [] x y; match p with [] -> () | r :: rest -> odd_two (ring_edges r) (part_edges rest) x y; part_is rest x y
let rec (outline_is @ total) (o : outline) (x : t) (y : t) : {u : unit | one_odd (part_lists o) x y === in_outline o x y} =
  part_lists_def o; one_odd_def (part_lists o) x y; in_outline_def o x y; match o with [] -> () | p :: rest -> part_is p x y; outline_is rest x y
(* Only edges with one end north of the row count in it. *)
let[@def] rec in_row (y : t) (l : edge list) : edge list = match l with [] -> [] | e :: rest -> if differ (y < e.a.y) (y < e.b.y) then e :: in_row y rest else in_row y rest
let rec (row_same @ total) (y : t) (l : edge list) (x : t) : {u : unit | odd_crossed (in_row y l) x y === odd_crossed l x y} =
  in_row_def y l; odd_crossed_def l x y; odd_crossed_def (in_row y l) x y; match l with [] -> () | e :: rest -> crosses_def e x y; row_same y rest x
let[@def] rec parts_in_row (y : t) (l : edge list list) : edge list list = match l with [] -> [] | k :: rest -> (match in_row y k with [] -> parts_in_row y rest | j -> j :: parts_in_row y rest)
let rec (parts_same @ total) (y : t) (l : edge list list) (x : t) : {u : unit | one_odd (parts_in_row y l) x y === one_odd l x y} =
  parts_in_row_def y l; one_odd_def l x y; one_odd_def (parts_in_row y l) x y; odd_crossed_def [] x y; match l with [] -> () | k :: rest -> row_same y k x; parts_same y rest x

(* {1 Near an edge, or entered by one} *)

let[@def] near_row (ky : t) (reach : t) (y : t) (e : edge) : bool = let r = units reach 2Z in 2Z * ky * least e.a.y e.b.y - r <= ky * y && ky * y <= 2Z * ky * most e.a.y e.b.y + r
let[@def] rec near_ones (ky : t) (reach : t) (y : t) (l : edge list) : edge list = match l with [] -> [] | e :: rest -> if near_row ky reach y e then e :: near_ones ky reach y rest else near_ones ky reach y rest
let rec (near_same @ total) (kx : up_0) (ky : up_0) (reach : up_0) (y : t) (l : edge list) (x : t) : {u : unit | one_near kx ky reach 2Z (near_ones ky reach y l) x y === one_near kx ky reach 2Z l x y} =
  near_ones_def ky reach y l; one_near_def kx ky reach 2Z l x y; one_near_def kx ky reach 2Z (near_ones ky reach y l) x y;
  match l with [] -> () | e :: rest ->
    near_same kx ky reach y rest x; near_row_def ky reach y e;
    if is_near kx ky reach 2Z e x y then begin
      let f = { west = least e.a.x e.b.x; east = most e.a.x e.b.x; south = least e.a.y e.b.y; north = most e.a.y e.b.y } in
      least_def e.a.x e.b.x; most_def e.a.x e.b.x; least_def e.a.y e.b.y; most_def e.a.y e.b.y; frames_def f e; near_edge f kx ky reach 2Z e x y; in_wide_def f kx ky reach 2Z x y end else ()
let[@def] rec entering_ones (south : t) (north : t) (l : edge list) : edge list =
  match l with [] -> [] | e :: rest -> if least e.a.y e.b.y < north && south < most e.a.y e.b.y then e :: entering_ones south north rest else entering_ones south north rest
let rec (entering_same @ total) (q : box) (l : edge list) : {u : unit | one_enters (entering_ones q.south q.north l) q === one_enters l q} =
  entering_ones_def q.south q.north l; one_enters_def l q; one_enters_def (entering_ones q.south q.north l) q; match l with [] -> () | e :: rest -> enters_def e q; entering_same q rest

(* {1 One row} *)

type lists = { parts : edge list list; others : edge list }
let[@def transparent] row_y (m : map) (r : t) : t = 2Z * m.y0 - (2Z * r + 1Z) * m.dy
let[@def] lists_right (b : body) (o : outline) (m : map) (r : t) (l : lists) : bool @ ghost = ghost_ (
  l.parts === parts_in_row (row_y m r) (part_lists (outline_times 2Z o))
  && l.others === (match b.take with Centre -> if 0Z < margin b then near_ones b.ky (margin b) (row_y m r) (all_edges o) else [] | Touched -> entering_ones (m.y0 - (r + 1Z) * m.dy) (m.y0 - r * m.dy) (all_edges o)))
type right_body = {b : body | 0Z <= b.kx && 0Z <= b.ky}
let (quick_takes @ total) (b : right_body) (o : outline @ ghost) (m : map) (r : t) (l : {l : lists | lists_right b o m r l}) (c : t) : {k : bool | k === takes b o m r c} =
  let x = 2Z * m.x0 + (2Z * c + 1Z) * m.dx in let y = row_y m r in
  ghost_ (takes_def b o m r c; lists_right_def b o m r l; parts_same y (part_lists (outline_times 2Z o)) x; outline_is (outline_times 2Z o) x y);
  one_odd l.parts x y
  || (match b.take with
      | Centre -> let g = margin b in 0Z < g && begin ghost_ (near_same b.kx b.ky g y (all_edges o) x); one_near b.kx b.ky g 2Z l.others x y end
      | Touched ->
        let q = { west = m.x0 + c * m.dx; east = m.x0 + (c + 1Z) * m.dx; south = m.y0 - (r + 1Z) * m.dy; north = m.y0 - r * m.dy } in ghost_ (entering_same q (all_edges o)); one_enters l.others q)
let rec (quick_row @ total) (b : right_body) (o : outline @ ghost) (m : map) (r : t) (l : {l : lists | lists_right b o m r l}) (c : t) (row : t option list) (f : found) : {k : found | k === row_found b o m r c row f} =
  ghost_ (row_found_def b o m r c row f); match row with [] -> f | v :: rest -> let later = quick_row b o m r l (c + 1Z) rest f in with_pixel (quick_takes b o m r l c) v later
let rec (quick_rows @ total) (b : right_body) (o : outline @ ghost) (parts : {l : edge list list | l === part_lists (outline_times 2Z o)}) (edges : {l : edge list | l === all_edges o}) (m : map) (r : t) (rows : t option list list) : {k : found | k === rows_found b o m r rows} =
  ghost_ (rows_found_def b o m r rows);
  match rows with
  | [] -> { best = None; taken = 0Z; known = 0Z }
  | row :: rest ->
    let later = quick_rows b o parts edges m (r + 1Z) rest in let y = row_y m r in let g = margin b in
    let l = { parts = parts_in_row y parts; others = (match b.take with Centre -> if 0Z < g then near_ones b.ky g y edges else [] | Touched -> entering_ones (m.y0 - (r + 1Z) * m.dy) (m.y0 - r * m.dy) edges) } in
    ghost_ (lists_right_def b o m r l); quick_row b o m r l 0Z row later
let (quick_map @ total) (b : right_body) (o : outline) (m : map) : {k : found | k === map_found b o m} = ghost_ (map_found_def b o m); quick_rows b o (part_lists (outline_times 2Z o)) (all_edges o) m 0Z m.rows
