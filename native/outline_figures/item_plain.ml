(* Words for the laws about section 4: one ridge of a list by its number, counted from 1, and a list of polygons with one more. *)
open Bigint
open Land_spec
open Plain
open Named_spec
open Named_plain

let[@def] rec ridge_at (i : t) (l : part list) : part option = match l with [] -> None | w :: r -> if i = 1Z then Some w else ridge_at (i - 1Z) r
(* The new polygon has the number [i]. *)
let[@def] rec with_polygon (i : t) (o : outline) (l : outline list) : outline list option =
  if i = 1Z then Some (o :: l) else match l with [] -> None | p :: r -> (match with_polygon (i - 1Z) o r with None -> None | Some m -> Some (p :: m))
(* The question with other polygons, and with another `round`. *)
let[@def] with_polygons (l : outline list) (q : named) : named =
  { margin = q.margin; round = q.round; order = q.order; least = q.least; top = q.top; unit_ = q.unit_; region = q.region; polygons = l; ridges = q.ridges; places = q.places }
let[@def] with_round (n : t) (q : named) : named =
  { margin = q.margin; round = n; order = q.order; least = q.least; top = q.top; unit_ = q.unit_; region = q.region; polygons = q.polygons; ridges = q.ridges; places = q.places }
(* How many are named. *)
let[@def] named_count (q : named) : t = let n = large_count q q.polygons in if n < q.top then n else q.top
(* One more than the number of large ones in front of the polygon [o] with the number [p]. *)
let[@def] rank (q : named) (o : outline) (p : t) : t = front_count q (ground_in q o) p 1Z q.polygons + 1Z
(* The values behind the first [n]. *)
let[@def] rec behind_of (n : t) (a : t option list) : t option list = if n <= 0Z then a else match a with [] -> [] | _ :: b -> behind_of (n - 1Z) b
