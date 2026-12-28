(* What a touched pixel and a pixel of the mask are, in points of the plane. Every point whose coordinates are fractions counts: with another it is written
   over one [n]. A point of an edge is given by the way from its first end, as in point_laws.ml. *)
open Bigint
open Geometry_spec
open Map_spec
open Point_laws
open Distance_laws
open Parity_laws

(* {1 Outlines and their edges} *)

let (same_enters @ total) (e : edge) (f : {f : edge | same_edge e f}) (q : box) (reach : t) : {u : unit | enters e q === enters f q && near e reach q === near f reach q} =
  let point (c : corner) (d : {d : corner | c.Area_spec.x = d.Area_spec.x && c.Area_spec.y = d.Area_spec.y}) : {u : unit | c === d} = () in point e.a f.a; point e.b f.b
let rec (edge_counts @ total) (l : edge list) (e : {e : edge | has_edge l e}) (q : box) (reach : t) : {u : unit | (not (enters e q) || one_enters l q) && (not (near e reach q) || one_near l reach q)} =
  has_edge_def l e; one_enters_def l q; one_near_def l reach q; match l with [] -> () | f :: rest -> if same_edge f e then same_enters f e q reach else edge_counts rest e q reach
let rec (part_counts @ total) (p : part) (e : {e : edge | part_has p e}) (q : box) (reach : t) : {u : unit | (not (enters e q) || part_enters p q) && (not (near e reach q) || part_near p reach q)} =
  part_has_def p e; part_enters_def p q; part_near_def p reach q; match p with [] -> () | r :: rest -> if has_edge (ring_edges r) e then edge_counts (ring_edges r) e q reach else part_counts rest e q reach
let rec (outline_counts @ total) (o : outline) (e : {e : edge | outline_has o e}) (q : box) (reach : t) : {u : unit | (not (enters e q) || outline_enters o q) && (not (near e reach q) || outline_near o reach q)} =
  outline_has_def o e; outline_enters_def o q; outline_near_def o reach q; match o with [] -> () | p :: rest -> if part_has p e then part_counts p e q reach else outline_counts rest e q reach

let rec (one_that_enters @ total) (l : edge list) (q : {q : box | one_enters l q}) : {e : edge | has_edge l e && enters e q} =
  ghost_ (one_enters_def l q); match l with [] -> let c = { Area_spec.x = 0Z; y = 0Z } in { a = c; b = c } | f :: rest -> if enters f q then begin ghost_ (has_edge_def l f); f end else begin let e = one_that_enters rest q in ghost_ (has_edge_def l e); e end
let rec (part_that_enters @ total) (p : part) (q : {q : box | part_enters p q}) : {e : edge | part_has p e && enters e q} =
  ghost_ (part_enters_def p q); match p with [] -> let c = { Area_spec.x = 0Z; y = 0Z } in { a = c; b = c } | r :: rest -> let e = if one_enters (ring_edges r) q then one_that_enters (ring_edges r) q else part_that_enters rest q in ghost_ (part_has_def p e); e
let rec (edge_that_enters @ total) (o : outline) (q : {q : box | outline_enters o q}) : {e : edge | outline_has o e && enters e q} =
  ghost_ (outline_enters_def o q); match o with [] -> let c = { Area_spec.x = 0Z; y = 0Z } in { a = c; b = c } | p :: rest -> let e = if part_enters p q then part_that_enters p q else edge_that_enters rest q in ghost_ (outline_has_def o e); e
let rec (one_that_is_near @ total) (l : edge list) (reach : t) (q : {q : box | one_near l reach q}) : {e : edge | has_edge l e && near e reach q} =
  ghost_ (one_near_def l reach q); match l with [] -> let c = { Area_spec.x = 0Z; y = 0Z } in { a = c; b = c } | f :: rest -> if near f reach q then begin ghost_ (has_edge_def l f); f end else begin let e = one_that_is_near rest reach q in ghost_ (has_edge_def l e); e end
let rec (part_that_is_near @ total) (p : part) (reach : t) (q : {q : box | part_near p reach q}) : {e : edge | part_has p e && near e reach q} =
  ghost_ (part_near_def p reach q); match p with [] -> let c = { Area_spec.x = 0Z; y = 0Z } in { a = c; b = c } | r :: rest -> let e = if one_near (ring_edges r) reach q then one_that_is_near (ring_edges r) reach q else part_that_is_near rest reach q in ghost_ (part_has_def p e); e
let rec (edge_that_is_near @ total) (o : outline) (reach : t) (q : {q : box | outline_near o reach q}) : {e : edge | outline_has o e && near e reach q} =
  ghost_ (outline_near_def o reach q); match o with [] -> let c = { Area_spec.x = 0Z; y = 0Z } in { a = c; b = c } | p :: rest -> let e = if part_near p reach q then part_that_is_near p reach q else edge_that_is_near rest reach q in ghost_ (outline_has_def o e); e

(* {1 A pixel that is touched} *)

type even_grid = {g : grid | 0Z < g.side && g.side mod 2Z = 0Z}
let[@def transparent] centre_x (g : grid) (c : t) : t = g.x0 + c * g.side + g.side / 2Z
let[@def transparent] centre_y (g : grid) (r : t) : t = g.y0 - r * g.side - g.side / 2Z
let (pixel_is @ total) (g : even_grid) (r : t) (c : t) : {u : unit | let q = pixel g r c in q.west = g.x0 + c * g.side && q.east = q.west + g.side && q.north = g.y0 - r * g.side && q.south = q.north - g.side
    && q.west < centre_x g c && centre_x g c < q.east && q.south < centre_y g r && centre_y g r < q.north} = pixel_def g r c

(* Its centre is in the outline, or here is an edge of the outline and a point of it strictly within the square. *)
type touch = By_centre | By_edge of edge * spot
let (touched_by @ total) (g : even_grid) (o : outline) (r : t) (c : {c : t | touches g o r c}) :
    {w : touch | match w with By_centre -> in_outline o (centre_x g c) (centre_y g r)
      | By_edge (e, s) -> outline_has o e && on_way s.k s.n && strictly_in (pixel g r c) s.n (x_at e s.k s.n) (y_at e s.k s.n)} =
  ghost_ (touches_def g o r c; centre_in_def g o r c; pixel_is g r c);
  if centre_in g o r c then By_centre else begin let e = edge_that_enters o (pixel g r c) in By_edge (e, entering_point e (pixel g r c)) end
(* Each such point makes the pixel a touched one. *)
let (touches_so @ total) (g : even_grid) (o : outline) (r : t) (c : t) (e : {e : edge | outline_has o e}) (k : t) (n : {n : t | on_way k n && strictly_in (pixel g r c) n (x_at e k n) (y_at e k n)}) : {u : unit | touches g o r c} =
  touches_def g o r c; enters_by e (pixel g r c) k n; outline_counts o e (pixel g r c) 0Z

(* {1 The way from a point of an outline to the centre of a square} *)

(* A point (x, y) over n that is in the outline, and a square with a point (u, v) over n; its centre is not in the outline. On the way to the centre is
   a point of an edge, and it is no farther from some point of the square than (x, y) from (u, v). *)
let (shrunk @ total) (k : t) (m : {m : t | on_way k m}) (d : t) : {w : unit | square ((m - k) * d) <= square (m * d)} =
  let p = (m - k) * d in let q = m * d in square_def p; square_def q; product (m - k) d; product m d; not_below k (m - k); not_below k m; square_up d;
  let _ : {w : unit | q * q - p * p = (k * (m - k) + k * m) * (d * d)} = () in not_below (k * (m - k) + k * m) (d * d)
let (part_way @ total) (k : t) (m : {m : t | on_way k m}) (low : t) (high : t) (u : {u : t | low <= u && u <= high}) (w : {w : t | low <= w && w <= high}) : {r : t | r = m * u + k * (w - u) && m * low <= r && r <= m * high} =
  ghost_ (not_below (m - k) (u - low); not_below k (w - low); not_below (m - k) (high - u); not_below k (high - w);
    let _ : {x : unit | m * u + k * (w - u) - m * low = (m - k) * (u - low) + k * (w - low) && m * high - (m * u + k * (w - u)) = (m - k) * (high - u) + k * (high - w)} = () in ());
  m * u + k * (w - u)
let (scaled_square @ total) (m : t) (d : t) : {w : unit | square (m * d) = square m * square d} = square_def (m * d); square_def m; square_def d
let (common_n @ total) (n : t) (m : t) (k : t) (a : t) (b : t) : {w : unit | m * (n * a) + k * (n * b - n * a) = (n * m) * a + (n * k) * (b - a)} = ()
let (apart_by @ total) (m : t) (k : t) (x : t) (u : t) (c : t) : {w : unit | (m * u + k * (c - u)) - (m * x + k * (c - x)) = (m - k) * (u - x)} = ()
let (way_in @ total) (o : outline) (reach : up_0) (q : wide) (cx : {c : t | q.west <= c && c <= q.east}) (cy : {c : t | q.south <= c && c <= q.north && not (in_outline o cx c)})
    (n : above_0) (x : t) (y : {y : t | outline_at n o x y}) (u : t) (v : {v : t | in_box q n u v && square (u - x) + square (v - y) <= square (n * reach)}) : {w : unit | outline_near o reach q} =
  let g = { a = { Area_spec.x = x; y }; b = { Area_spec.x = n * cx; y = n * cy } } in
  outline_whole n o cx cy;
  let h = outline_hit n g o in let e = h.of_ in let m = h.at_.over in let k = h.at_.on_g in let j = h.at_.on_e in
  is_meeting_def g (times n e) h.at_; times_def n e; in_box_def q n u v;
  scaled n q.west cx; scaled n cx q.east; scaled n q.south cy; scaled n cy q.north;
  let px = part_way k m (n * q.west) (n * q.east) u (n * cx) in let py = part_way k m (n * q.south) (n * q.north) v (n * cy) in
  common_n n m j e.a.x e.b.x; common_n n m j e.a.y e.b.y; apart_by m k x u (n * cx); apart_by m k y v (n * cy);
  shrunk k m (u - x); shrunk k m (v - y); scaled_square m (u - x); scaled_square m (v - y); scaled_square m (n * reach); square_def m; not_below m m;
  not_below (square m) (square (n * reach) - (square (u - x) + square (v - y)));
  let nm = n * m in product n m; scaled n 0Z j; scaled n j m;
  let _ : {w : unit | m * (n * q.west) = nm * q.west && m * (n * q.east) = nm * q.east && m * (n * q.south) = nm * q.south && m * (n * q.north) = nm * q.north && m * (n * reach) = nm * reach} = () in
  in_box_def q nm px py; near_by e reach q (n * j) nm px py; outline_counts o e q reach

(* {1 A pixel of the mask}  A point that belongs to the outline and one of the square are at most [reach] apart. A point over n belongs to the outline when
   it is in it, or when it is the point of an edge at [k]. *)
type belongs = In | On of edge * t
type close = { n_ : t; how : belongs; x_ : t; y_ : t; u : t; v : t }
let[@def] is_close (o : outline) (reach : t) (q : box) (w : close) : bool =
  0Z < w.n_ && in_box q w.n_ w.u w.v && square (w.u - w.x_) + square (w.v - w.y_) <= square (w.n_ * reach)
  && (match w.how with In -> outline_at w.n_ o w.x_ w.y_ | On (e, k) -> outline_has o e && on_way k w.n_ && w.x_ = w.n_ * e.a.x + k * (e.b.x - e.a.x) && w.y_ = w.n_ * e.a.y + k * (e.b.y - e.a.y))
let (masked_so @ total) (g : even_grid) (reach : up_0) (o : outline) (r : t) (c : t) (w : {w : close | is_close o reach (pixel g r c) w}) : {u : unit | masked g reach o r c} =
  is_close_def o reach (pixel g r c) w; masked_def g reach o r c; pixel_is g r c; centre_in_def g o r c;
  match w.how with
  | In -> if in_outline o (centre_x g c) (centre_y g r) then () else way_in o reach (pixel g r c) (centre_x g c) (centre_y g r) w.n_ w.x_ w.y_ w.u w.v
  | On (e, k) -> near_by e reach (pixel g r c) k w.n_ w.u w.v; outline_counts o e (pixel g r c) reach
let (masked_by @ total) (g : even_grid) (reach : up_0) (o : outline) (r : t) (c : {c : t | masked g reach o r c}) : {w : close | is_close o reach (pixel g r c) w} =
  ghost_ (masked_def g reach o r c; pixel_is g r c; centre_in_def g o r c);
  if centre_in g o r c then begin
    let x = centre_x g c in let y = centre_y g r in let w = { n_ = 1Z; how = In; x_ = x; y_ = y; u = x; v = y } in
    ghost_ (outline_whole 1Z o x y; is_close_def o reach (pixel g r c) w; in_box_def (pixel g r c) 1Z x y; square_def 0Z; square_def reach; not_below reach reach); w
  end else begin
    let e = edge_that_is_near o reach (pixel g r c) in let p = near_point e reach (pixel g r c) in let n = p.at_.n in let k = p.at_.k in
    let w = { n_ = n; how = On (e, k); x_ = n * e.a.x + k * (e.b.x - e.a.x); y_ = n * e.a.y + k * (e.b.y - e.a.y); u = p.px; v = p.py } in
    ghost_ (is_pair_def e reach (pixel g r c) p; is_close_def o reach (pixel g r c) w); w
  end
