(* What the pixels that touch an outline and those of the mask are, in points of the plane whose coordinates are fractions, and in the words of
   plain_maps.ml. A point is (x / n, y / n) for whole numbers x, y and n above 0. *)
open Bigint
open Geometry_spec
open Map_spec
open Plain
open Plain_maps
open Point_laws

(* {1 Sides} *)

let rec (path_sides @ total) (first : corner) (p : corner) (r : ring) (e : edge) : {u : unit | Parity_laws.has_edge (path first p r) e === (side_of p r e || Parity_laws.same_edge { a = last_corner p r; b = first } e)} =
  let l = path first p r in path_def first p r; Parity_laws.has_edge_def l e; Parity_laws.has_edge_def [] e; side_of_def p r e; last_corner_def p r; match r with [] -> () | c :: rest -> path_sides first c rest e
let rec (part_sides @ total) (p : part) (e : edge) : {u : unit | Parity_laws.part_has p e === part_side p e} =
  Parity_laws.part_has_def p e; part_side_def p e;
  match p with [] -> () | r :: rest ->
    part_sides rest e; ring_edges_def r; Parity_laws.has_edge_def [] e; (match r with [] -> () | c :: later -> path_sides c c later e; side_of_def (last_corner c later) r e)
let rec (sides_are @ total) (o : outline) (e : edge) : {u : unit | Parity_laws.outline_has o e === is_side o e} =
  Parity_laws.outline_has_def o e; is_side_def o e; match o with [] -> () | p :: rest -> sides_are rest e; part_sides p e

let rec (path_times @ total) (n : t) (first : corner) (p : corner) (r : ring) (x : t) (y : t) :
    {u : unit | Parity_laws.odd_at n (path first p r) x y === odd_crossed (path (Parity_laws.corner_times n first) (Parity_laws.corner_times n p) (ring_times n r)) x y} =
  let f = Parity_laws.corner_times n first in let q = Parity_laws.corner_times n p in let l = path first p r in let m = path f q (ring_times n r) in
  path_def first p r; ring_times_def n r; path_def f q (ring_times n r); Parity_laws.odd_at_def n l x y; odd_crossed_def m x y; Parity_laws.odd_at_def n [] x y; odd_crossed_def [] x y;
  match r with [] -> Parity_laws.times_def n { a = p; b = first } | c :: rest -> Parity_laws.times_def n { a = p; b = c }; path_times n first c rest x y
let rec (parts_times @ total) (n : t) (p : part) (x : t) (y : t) : {u : unit | Parity_laws.part_at n p x y === in_part (part_times n p) x y} =
  Parity_laws.part_at_def n p x y; part_times_def n p; in_part_def (part_times n p) x y;
  match p with [] -> () | r :: rest ->
    parts_times n rest x y; ring_edges_def r; ring_times_def n r; ring_edges_def (ring_times n r); Parity_laws.odd_at_def n [] x y; odd_crossed_def [] x y; (match r with [] -> () | c :: later -> path_times n c c later x y)
let rec (outlines_times @ total) (n : t) (o : outline) (x : t) (y : t) : {u : unit | Parity_laws.outline_at n o x y === is_in (outline_times n o) x y} =
  Parity_laws.outline_at_def n o x y; outline_times_def n o; is_in_def (outline_times n o) x y; Answer_laws.is_in_is (outline_times n o) x y; in_outline_def (outline_times n o) x y;
  match o with [] -> () | p :: rest -> outlines_times n rest x y; parts_times n p x y; Answer_laws.is_in_is (outline_times n rest) x y

(* {1 Points of a side}  [k] / [n] of the way from its first end. *)

let[@def] on_side (o : outline) (e : edge) (k : t) (n : t) (x : t) (y : t) : bool =
  is_side o e && 0Z < n && 0Z <= k && k <= n && x = n * e.a.x + k * (e.b.x - e.a.x) && y = n * e.a.y + k * (e.b.y - e.a.y)
type point = { side : edge; k : t; n : t; x : t; y : t }

(* {1 Section 2}  A pixel is touched exactly when its centre is in the outline, or a point of a side is strictly within its square. *)

let[@def] strictly_within (l : t list) (p : t) (n : t) (x : t) (y : t) : bool =
  let s = number_at l 2Z in let across = number_at l 6Z in let west = number_at l 3Z + (p mod across) * s in let north = number_at l 4Z - (p / across) * s in
  n * west < x && x < n * (west + s) && n * (north - s) < y && y < n * north
type fine = {l : t list | not (odd_grid (number_at l 2Z) (number_at l 3Z) (number_at l 4Z))}
let (touched_so @ total) (l : fine) (o : outline) (p : t) (w : {w : point | on_side o w.side w.k w.n w.x w.y && strictly_within l p w.n w.x w.y}) : {u : unit | is_touched l o p} =
  let g = grid_of l in let r = p / g.across in let c = p mod g.across in grid_of_def l; odd_grid_def g.side g.x0 g.y0;
  on_side_def o w.side w.k w.n w.x w.y; strictly_within_def l p w.n w.x w.y; is_touched_def l o p; sides_are o w.side; pixel_def g r c; strictly_in_def (pixel g r c) w.n w.x w.y; enters_by w.side (pixel g r c) w.k w.n; Meaning_laws.outline_counts o w.side (pixel g r c) 0Z
let (touched_by @ total) (l : fine) (o : outline) (p : {p : t | is_touched l o p && not (centre_is_in l o p)}) : {w : point | on_side o w.side w.k w.n w.x w.y && strictly_within l p w.n w.x w.y} =
  let g = grid_of l in let r = p / g.across in let c = p mod g.across in let q = pixel g r c in
  ghost_ (grid_of_def l; odd_grid_def g.side g.x0 g.y0; is_touched_def l o p; pixel_def g r c);
  let e = Meaning_laws.edge_that_enters o q in let s = entering_point e q in let x = s.n * e.a.x + s.k * (e.b.x - e.a.x) in let y = s.n * e.a.y + s.k * (e.b.y - e.a.y) in
  ghost_ (sides_are o e; on_side_def o e s.k s.n x y; strictly_in_def q s.n x y; strictly_within_def l p s.n x y); { side = e; k = s.k; n = s.n; x; y }

(* {1 Section 5}  A pixel is in the mask exactly when a point (x, y) that belongs to the outline and a point (u, v) of its square, both over [n], are at
   most the reach apart. A point belongs to the outline when it is in it or on a side. *)

type close = { on : point option; m : t; px : t; py : t; u : t; v : t }
let[@def] is_close (l : t list) (o : outline) (r : t) (c : t) (w : close) : bool =
  let s = number_at l 1Z in let west = number_at l 2Z + c * s in let north = number_at l 3Z - r * s in let far = w.m * number_at l 4Z in
  0Z < w.m && w.m * west <= w.u && w.u <= w.m * (west + s) && w.m * (north - s) <= w.v && w.v <= w.m * north
  && (w.u - w.px) * (w.u - w.px) + (w.v - w.py) * (w.v - w.py) <= far * far
  && (match w.on with None -> is_in (outline_times w.m o) w.px w.py | Some z -> on_side o z.side z.k w.m w.px w.py)
type wide = {l : t list | not (odd_grid (number_at l 1Z) (number_at l 2Z) (number_at l 3Z)) && 0Z <= number_at l 4Z}
let (mask_grid @ total) (l : wide) : {g : grid | g === { side = number_at l 1Z; x0 = number_at l 2Z; y0 = number_at l 3Z; down = 0Z; across = 0Z } && 0Z < g.side && g.side mod 2Z = 0Z} =
  ghost_ (odd_grid_def (number_at l 1Z) (number_at l 2Z) (number_at l 3Z)); { side = number_at l 1Z; x0 = number_at l 2Z; y0 = number_at l 3Z; down = 0Z; across = 0Z }
let (near_so @ total) (l : wide) (o : outline) (r : t) (c : t) (w : {w : close | is_close l o r c w}) : {u : unit | near_enough l o r c} =
  let g = mask_grid l in let q = pixel g r c in let reach = number_at l 4Z in is_close_def l o r c w; pixel_def g r c; in_box_def q w.m w.u w.v; outlines_times w.m o w.px w.py;
  square_def (w.u - w.px); square_def (w.v - w.py); square_def (w.m * reach); Answer_laws.near_is l g o r c;
  let how = match w.on with None -> Meaning_laws.In | Some z -> on_side_def o z.side z.k w.m w.px w.py; sides_are o z.side; Meaning_laws.On (z.side, z.k) in
  let k = { Meaning_laws.n_ = w.m; how; x_ = w.px; y_ = w.py; u = w.u; v = w.v } in Meaning_laws.is_close_def o reach q k; Meaning_laws.masked_so g reach o r c k
let (near_by @ total) (l : wide) (o : outline) (r : t) (c : {c : t | near_enough l o r c}) : {w : close | is_close l o r c w} =
  let g = mask_grid l in let q = ghost_ (pixel g r c) in let reach = number_at l 4Z in ghost_ (Answer_laws.near_is l g o r c);
  let k = Meaning_laws.masked_by g reach o r c in
  let on = match k.how with Meaning_laws.In -> None | Meaning_laws.On (e, a) -> Some { side = e; k = a; n = k.n_; x = k.x_; y = k.y_ } in
  let w = { on; m = k.n_; px = k.x_; py = k.y_; u = k.u; v = k.v } in
  ghost_ (Meaning_laws.is_close_def o reach q k; pixel_def g r c; in_box_def q w.m w.u w.v; outlines_times w.m o w.px w.py; square_def (w.u - w.px); square_def (w.v - w.py); square_def (w.m * reach); is_close_def l o r c w;
    match k.how with Meaning_laws.In -> () | Meaning_laws.On (e, a) -> sides_are o e; on_side_def o e a w.m w.px w.py); w

(* {1 In and out}  Of two points over [n] one is in the outline and the other is not. Then a point of a side is on the straight way between them. The ray
   to the east by which points are counted plays no part in this. *)
type passage = { through : edge; at : t; of_way : t; m : t }
let (parted @ total) (o : outline) (n : t) (p : corner) (q : {q : corner | not (is_in (outline_times n o) p.Area_spec.x p.Area_spec.y === is_in (outline_times n o) q.Area_spec.x q.Area_spec.y)}) :
    {w : passage | is_side o w.through && 0Z < w.m && 0Z <= w.at && w.at <= w.m && 0Z <= w.of_way && w.of_way <= w.m
      && w.m * p.Area_spec.x + w.of_way * (q.Area_spec.x - p.Area_spec.x) = n * (w.m * w.through.a.x + w.at * (w.through.b.x - w.through.a.x))
      && w.m * p.Area_spec.y + w.of_way * (q.Area_spec.y - p.Area_spec.y) = n * (w.m * w.through.a.y + w.at * (w.through.b.y - w.through.a.y))} =
  let g = { a = p; b = q } in ghost_ (outlines_times n o p.Area_spec.x p.Area_spec.y; outlines_times n o q.Area_spec.x q.Area_spec.y);
  let h = Parity_laws.outline_hit n g o in let e = h.of_ in let m = h.at_.over in
  ghost_ (sides_are o e; Parity_laws.is_meeting_def g (Parity_laws.times n e) h.at_; Parity_laws.times_def n e;
    let same (a : t) (b : t) : {u : unit | m * (n * a) + h.at_.on_e * (n * b - n * a) = n * (m * a + h.at_.on_e * (b - a))} = () in same e.a.x e.b.x; same e.a.y e.b.y);
  { through = e; at = h.at_.on_e; of_way = h.at_.on_g; m }
