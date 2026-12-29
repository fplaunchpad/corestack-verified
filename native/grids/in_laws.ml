(* What was passed east of a point says the same as the words of outline_spec.ml do for the point. *)
open Bigint
open Outline_spec
open Cell_spec
open Point_laws
open Parity_laws
open Sort_laws
open Row_laws
open Side_laws
open Held_laws

(* {1 An outline taken n times} *)

let[@def transparent] ends_times (n : t) (c : corner) : corner = { x = n * c.x; y = n * c.y }
let rec (path_times @ total) (w : height_spot) (first : corner) (p : corner) (r : ring) :
    {u : unit | odd_at w.n_ (path first p r) w.x_ w.y_ === odd_crossed (path (ends_times w.n_ first) (ends_times w.n_ p) (ring_times w.n_ r)) w.x_ w.y_} =
  let n = w.n_ in let x = w.x_ in let y = w.y_ in let f = ends_times n first in let q = ends_times n p in let l = path first p r in let m = path f q (ring_times n r) in
  path_def first p r; ring_times_def n r; path_def f q (ring_times n r); odd_at_def n l x y; odd_crossed_def m x y; odd_at_def n [] x y; odd_crossed_def [] x y;
  match r with [] -> times_def n { a = p; b = first } | c :: rest -> times_def n { a = p; b = c }; path_times w first c rest
let (ring_told @ total) (w : height_spot) (r : ring) : {u : unit | odd_at w.n_ (ring_edges r) w.x_ w.y_ === odd_crossed (ring_edges (ring_times w.n_ r)) w.x_ w.y_} =
  let n = w.n_ in ring_edges_def r; ring_times_def n r; ring_edges_def (ring_times n r); odd_at_def n [] w.x_ w.y_; odd_crossed_def [] w.x_ w.y_; match r with [] -> () | c :: rest -> path_times w c c rest
let rec (part_in @ total) (w : height_spot) (g : part) : {u : unit | part_at w.n_ g w.x_ w.y_ === in_part (part_times w.n_ g) w.x_ w.y_} =
  part_at_def w.n_ g w.x_ w.y_; part_times_def w.n_ g; in_part_def (part_times w.n_ g) w.x_ w.y_; match g with [] -> () | r :: rest -> ring_told w r; part_in w rest
let rec (outline_in @ total) (w : height_spot) (o : outline) : {u : unit | outline_at w.n_ o w.x_ w.y_ === in_outline (outline_times w.n_ o) w.x_ w.y_} =
  outline_at_def w.n_ o w.x_ w.y_; outline_times_def w.n_ o; in_outline_def (outline_times w.n_ o) w.x_ w.y_; match o with [] -> () | g :: rest -> part_in w g; outline_in w rest

(* {1 By the number of sides} *)

(* The part whose number of sides is odd. *)
let rec (part_odd @ total) (o : outline) (p : t) (side_step : side_step) (w : {w : height_spot | outline_at w.n_ o w.x_ w.y_}) : {k : t | odd_part o p side_step k w && 0Z <= (k - p) * side_step} =
  ghost_ (outline_at_def w.n_ o w.x_ w.y_);
  match o with [] -> p | g :: rest -> if part_at w.n_ g w.x_ w.y_ then begin ghost_ (odd_part_def o p side_step p w); p end else begin let k = part_odd rest (p + side_step) side_step w in ghost_ (odd_part_def o p side_step k w); k end
let rec (odd_is_in @ total) (o : outline) (p : t) (side_step : side_step) (k : t) (w : {w : height_spot | odd_part o p side_step k w}) : {u : unit | outline_at w.n_ o w.x_ w.y_ && 0Z <= (k - p) * side_step} =
  odd_part_def o p side_step k w; outline_at_def w.n_ o w.x_ w.y_; match o with [] -> () | g :: rest -> if k = p then () else odd_is_in rest (p + side_step) side_step k w
let rec (first_one @ total) (l : {l : t list | one_of_first l}) : {k : t | 0Z <= k && has_number l k} =
  ghost_ (one_of_first_def l); match l with [] -> 0Z | p :: rest -> if 0Z <= p then begin ghost_ (has_number_def l p); p end else begin let k = first_one rest in ghost_ (has_number_def l k); k end
let rec (second_one @ total) (l : {l : t list | one_of_second l}) : {k : t | k < 0Z && has_number l k} =
  ghost_ (one_of_second_def l); match l with [] -> -1Z | p :: rest -> if p < 0Z then begin ghost_ (has_number_def l p); p end else begin let k = second_one rest in ghost_ (has_number_def l k); k end
let rec (has_first @ total) (l : t list) (k : {k : t | has_number l k}) : {u : unit | if k < 0Z then one_of_second l else one_of_first l} =
  has_number_def l k; one_of_first_def l; one_of_second_def l; match l with [] -> () | p :: rest -> if p = k then () else has_first rest k

(* The sum over the sides of both, for part [k]: from 0 up it is one of the first outline, and below 0 one of the second. *)
let (odd_of_both @ total) (o : pair_of) (k : t) (w : height_spot) : {u : unit | odd (tally (k) (sides_of_both o) w) === (if 0Z <= k then odd_part o.one 0Z 1Z k w else odd_part o.two (-1Z) (-1Z) k w)} =
  let l = outline_sides (-1Z) (-1Z) o.two [] in sides_of_both_def o; outline_sides_told k 0Z 1Z o.one l w; outline_sides_told k (-1Z) (-1Z) o.two [] w; tally_def k [] w;
  let m = tally k (sides_of_both o) w - tally k l w in outline_adds_def k 0Z 1Z o.one w m; outline_adds_def k (-1Z) (-1Z) o.two w (tally k l w); odd_def 0Z; odd_sum m (tally k l w);
  if 0Z <= k then (if odd_part o.two (-1Z) (-1Z) k w then odd_is_in o.two (-1Z) (-1Z) k w else ()) else (if odd_part o.one 0Z 1Z k w then odd_is_in o.one 0Z 1Z k w else ())
let (has_odd @ total) (g : range) (w : height_spot) (h : {h : held_by | fits g h w}) (k : t) : {u : unit | has_number (held_of g h) k === (if 0Z <= k then odd_part g.pair.one 0Z 1Z k w else odd_part g.pair.two (-1Z) (-1Z) k w)} =
  agreed g w h k; agrees_def (held_of g h) k (tally k (sides_of_both g.pair) w); odd_of_both g.pair k w; odd_def (tally k (sides_of_both g.pair) w)
let (first_filled_told @ total) (g : range) (w : height_spot) (h : {h : held_by | fits g h w}) : {u : unit | one_of_first (held_of g h) === in_outline (outline_times w.n_ g.pair.one) w.x_ w.y_} =
  let l = held_of g h in let o = g.pair.one in outline_in w o;
  if one_of_first l then begin let k = first_one l in has_odd g w h k; odd_is_in o 0Z 1Z k w end
  else if outline_at w.n_ o w.x_ w.y_ then begin let k = part_odd o 0Z 1Z w in has_odd g w h k; has_first l k end else ()
let (second_told @ total) (g : range) (w : height_spot) (h : {h : held_by | fits g h w}) : {u : unit | one_of_second (held_of g h) === in_outline (outline_times w.n_ g.pair.two) w.x_ w.y_} =
  let l = held_of g h in let o = g.pair.two in outline_in w o;
  if one_of_second l then begin let k = second_one l in has_odd g w h k; odd_is_in o (-1Z) (-1Z) k w end
  else if outline_at w.n_ o w.x_ w.y_ then begin let k = part_odd o (-1Z) (-1Z) w in has_odd g w h k; has_first l k end else ()
