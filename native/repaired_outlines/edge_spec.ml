(* The repaired outline as it is given out: a list of edges between corners that are pairs of fractions, in order. Definition. The pieces of border_spec.ml say
   their ends by the line of a side and a height, and here each end is a corner in lowest terms. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Border_spec

type point = { px : Area_spec.fraction; py : Area_spec.fraction }
(* It has the points of the shape on its left. *)
type arrow = { from_ : point; to_ : point }

let[@def] point_of (e : side) (y : item) : point =
  { px = Area_spec.reduced { Area_spec.n = place e y; d = e.rise * y.below }; py = Area_spec.reduced { Area_spec.n = y.above; d = y.below } }
let[@def] arrow_of (p : piece) : arrow =
  match p with
  | Slanted (o, y) -> let e = o.wall.along in let low = point_of e o.from in let high = point_of e y in if o.wall.north then { from_ = low; to_ = high } else { from_ = high; to_ = low }
  | Level (y, e, f) -> { from_ = point_of e y; to_ = point_of f y }
let[@def] rec arrows_of (l : piece list) : arrow list = match l with [] -> [] | p :: rest -> arrow_of p :: arrows_of rest

(* {1 Order}  By the latitude and then the longitude of the first corner, and then of the second. *)

let[@def] is_less (a : Area_spec.fraction) (b : Area_spec.fraction) : bool = a.Area_spec.n * b.Area_spec.d < b.Area_spec.n * a.Area_spec.d
let[@def] not_after (a : arrow) (b : arrow) : bool =
  let p = a.from_ in let q = b.from_ in let r = a.to_ in let s = b.to_ in
  if is_less p.py q.py then true else if is_less q.py p.py then false
  else if is_less p.px q.px then true else if is_less q.px p.px then false
  else if is_less r.py s.py then true else if is_less s.py r.py then false
  else not (is_less s.px r.px)
let[@def] rec length (l : arrow list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + length rest
let rec (length_up @ total) (l : arrow list) : {u : unit | 0Z <= length l} = length_def l; match l with [] -> () | _ :: rest -> length_up rest
let[@def] rec joined (k : arrow list) (l : arrow list) : arrow list =
  match k with
  | [] -> l
  | a :: k_later ->
    (match l with
     | [] -> k
     | b :: l_later ->
       ghost_ (length_def k; length_def l; length_up k_later; length_up l_later);
       if not_after a b then a :: joined k_later (b :: l_later) else b :: joined (a :: k_later) l_later)
[@@decreases length k + length l]
let[@def] rec joined_by_two (l : arrow list list) : arrow list list =
  match l with [] -> [] | k :: later -> (match later with [] -> [ k ] | m :: rest -> joined k m :: joined_by_two rest)
let[@def] rec all_joined (l : arrow list list) : arrow list = match l with [] -> [] | k :: later -> joined k (all_joined later)
let[@def] rec joined_in (rounds : t) (l : arrow list list) : arrow list = if 0Z < rounds then joined_in (rounds - 1Z) (joined_by_two l) else all_joined l
[@@decreases if 0Z < rounds then rounds else 0Z]
let[@def] rec each_alone (l : arrow list) : arrow list list = match l with [] -> [] | a :: later -> [ a ] :: each_alone later
let[@def] in_order (l : arrow list) : arrow list = joined_in 32Z (each_alone l)

(* The edges of a repaired outline. *)
let[@def] repaired (fill : fill) (o : outline) : arrow list = in_order (arrows_of (border fill o))
