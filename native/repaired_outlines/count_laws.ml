(* What a piece counts for at a point, and what a list of pieces adds up to there. All that is said of the border is said by such counts, for every point. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Sort_laws
open Border_spec

(* {1 Where a point is}  against a height, and against a corner: the place of a line at a height. *)

let[@def] beneath (y : item) (w : height_spot) : bool = y.above * w.n_ < w.y_ * y.below
let[@def] level (y : item) (w : height_spot) : bool = y.above * w.n_ = w.y_ * y.below
let[@def] is_corner (e : side) (y : item) (w : height_spot) : bool = level y w && on_line_of e w

(* {1 What is counted}  The turns that a piece gives a point to its west; the pieces that begin there less those that end; those of which it is an inner point;
   those that have it at all; those that have it as an end; and of these the ones with the direction ([dx], [dy]). *)

type query = Turns | Net | Inside | Touching | Ends | Ends_along of t * t
let[@def transparent] one_if (b : bool) : t = if b then 1Z else 0Z
let[@def transparent] sign (north : bool) : t = if north then 1Z else -1Z
let[@def] along_way (e : side) (dx : t) (dy : t) : bool = dy <> 0Z && e.lean * dy = e.rise * dx
(* A wall that has no upper end. *)
let[@def] carried (q : query) (w : height_spot) (o : opened) : t =
  let e = o.wall.along in let low = beneath o.from w || level o.from w in
  match q with
  | Turns -> if low && west_of_side e w then sign o.wall.north else 0Z
  | Net -> if is_corner e o.from w then sign o.wall.north else 0Z
  | Inside -> one_if (beneath o.from w && on_line_of e w)
  | Touching -> one_if (low && on_line_of e w)
  | Ends -> one_if (is_corner e o.from w)
  | Ends_along (dx, dy) -> one_if (is_corner e o.from w && along_way e dx dy)
(* Its part from the height [y] on is taken away, but for the end that it has there. *)
let[@def] measure (q : query) (w : height_spot) (p : piece) : t =
  match p with
  | Slanted (o, y) ->
    let e = o.wall.along in let c = is_corner e y w in
    if not (beneath y w) && not (level y w) then carried q w o
    else (match q with Turns -> 0Z | Net -> if c then 0Z - sign o.wall.north else 0Z | Inside -> 0Z | Touching -> one_if c | Ends -> one_if c | Ends_along (dx, dy) -> one_if (c && along_way e dx dy))
  | Level (y, e, f) ->
    if level y w then
      (match q with
       | Turns -> 0Z
       | Net -> one_if (on_line_of e w) - one_if (on_line_of f w)
       | Inside -> one_if ((west_of_side e w && east_of_side f w) || (east_of_side e w && west_of_side f w))
       | Touching -> one_if (on_line_of e w || on_line_of f w || (west_of_side e w && east_of_side f w) || (east_of_side e w && west_of_side f w))
       | Ends -> one_if (on_line_of e w) + one_if (on_line_of f w)
       | Ends_along (_, dy) -> if dy = 0Z then one_if (on_line_of e w) + one_if (on_line_of f w) else 0Z)
    else 0Z
let[@def] rec total (q : query) (w : height_spot) (l : piece list) : t = match l with [] -> 0Z | p :: rest -> measure q w p + total q w rest
let[@def] rec all_carried (q : query) (w : height_spot) (l : opened list) : t = match l with [] -> 0Z | o :: rest -> carried q w o + all_carried q w rest
let[@def] in_all (q : query) (w : height_spot) (m : met) : t = total q w m.pieces + all_carried q w m.opens

let rec (total_and @ total) (q : query) (w : height_spot) (l : piece list) (more : piece list) : {u : unit | total q w (pieces_and l more) = total q w l + total q w more} =
  pieces_and_def l more; total_def q w l; total_def q w (pieces_and l more); match l with [] -> () | _ :: rest -> total_and q w rest more
