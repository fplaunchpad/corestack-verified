(* What [on_edge], [share_point] and [is_nearest] mean: a point of the edge, a point of both edges, and the nearest whole number. *)
open Bigint
open Shape_spec
open Cell_spec
open Point_laws
open Parity_laws

(* {1 A point on an edge} *)

let (on_edge_by @ total) (e : edge) (x : t) (y : t) (k : t) (n : {n : t | on_way k n && n * x = x_at e k n && n * y = y_at e k n}) : {u : unit | on_edge e x y} =
  on_edge_def e x y; between e.a.x e.b.x k n; between e.a.y e.b.y k n; scaled n (least e.a.x e.b.x) x; scaled n x (most e.a.x e.b.x); scaled n (least e.a.y e.b.y) y; scaled n y (most e.a.y e.b.y);
  left_from e k n x y; product n (left e x y)
type share = { k_ : t; n_ : t }
let (point_of_edge @ total) (e : edge) (x : t) (y : {y : t | on_edge e x y}) : {s : share | on_way s.k_ s.n_ && s.n_ * x = x_at e s.k_ s.n_ && s.n_ * y = y_at e s.k_ s.n_} =
  ghost_ (on_edge_def e x y; left_def e x y; least_def e.a.x e.b.x; most_def e.a.x e.b.x; least_def e.a.y e.b.y; most_def e.a.y e.b.y);
  let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in let u = x - e.a.x in let v = y - e.a.y in
  let _ : {w : unit | dx * v = dy * u} = () in
  if 0Z < dx then { k_ = u; n_ = dx } else if dx < 0Z then { k_ = 0Z - u; n_ = 0Z - dx } else if 0Z < dy then { k_ = v; n_ = dy } else if dy < 0Z then { k_ = 0Z - v; n_ = 0Z - dy } else { k_ = 0Z; n_ = 1Z }

(* {1 A point of two edges} *)

let (same_line @ total) (gx : t) (gy : t) (p : t) (q : {q : t | p = q}) (r : t) (s : {s : t | r = s}) : {u : unit | gx * p - gy * r = gx * q - gy * s} = ()
let (mixed @ total) (gx : t) (gy : t) (u : t) (v : t) (hx : t) (hy : t) (j : t) (n : t) : {w : unit | (n - j) * (gx * u - gy * v) + j * (gx * (u + hy) - gy * (v + hx)) = gx * (n * u + j * hy) - gy * (n * v + j * hx)} = ()
let (flat @ total) (gx : t) (gy : t) (i : t) : {w : unit | gx * (i * gy) - gy * (i * gx) = 0Z} = ()
let (opposite @ total) (n : t) (j : {j : t | on_way j n}) (p : t) (q : {q : t | (n - j) * p + j * q = 0Z}) : {w : unit | not (one_side p q)} = product (n - j) p; product j q
let (weighed @ total) (n : t) (j : t) (p : t) (q : t) (r : {r : t | p = r}) (s : {s : t | q = s}) : {w : unit | (n - j) * p + j * q = (n - j) * r + j * s} = ()
let (left_moved @ total) (g : edge) (c : corner) (u : {u : t | u = c.y - g.a.y}) (v : {v : t | v = c.x - g.a.x}) : {w : unit | left g c.x c.y = (g.b.x - g.a.x) * u - (g.b.y - g.a.y) * v} = left_def g c.x c.y
(* When a point of [h] is on [g], the ends of [h] are not strictly on one side of the line of [g]. *)
let (along @ total) (g : edge) (h : edge) (i : t) (j : t) (n : {n : t | on_way i n && on_way j n && x_at g i n = x_at h j n && y_at g i n = y_at h j n}) : {w : unit | not (one_side (left g h.a.x h.a.y) (left g h.b.x h.b.y))} =
  let gx = g.b.x - g.a.x in let gy = g.b.y - g.a.y in let u = h.a.y - g.a.y in let v = h.a.x - g.a.x in let hx = h.b.x - h.a.x in let hy = h.b.y - h.a.y in
  left_moved g h.a u v; left_moved g h.b (u + hy) (v + hx); mixed gx gy u v hx hy j n; weighed n j (left g h.a.x h.a.y) (left g h.b.x h.b.y) (gx * u - gy * v) (gx * (u + hy) - gy * (v + hx));
  same_line gx gy (n * u + j * hy) (i * gy) (n * v + j * hx) (i * gx); flat gx gy i; opposite n j (left g h.a.x h.a.y) (left g h.b.x h.b.y)
let (share_by @ total) (e : edge) (f : edge) (m : {m : meeting | is_meeting e f m}) : {u : unit | share_point e f} =
  is_meeting_def e f m; share_point_def e f; let n = m.over in let k = m.on_g in let j = m.on_e in
  between e.a.x e.b.x k n; between e.a.y e.b.y k n; between f.a.x f.b.x j n; between f.a.y f.b.y j n;
  scaled n (least e.a.x e.b.x) (most f.a.x f.b.x); scaled n (least f.a.x f.b.x) (most e.a.x e.b.x); scaled n (least e.a.y e.b.y) (most f.a.y f.b.y); scaled n (least f.a.y f.b.y) (most e.a.y e.b.y);
  along e f k j n; along f e j k n
let (at_corner @ total) (e : edge) (f : edge) (x : t) (y : {y : t | on_edge e x y && on_edge f x y}) : {m : meeting | is_meeting e f m} =
  let s = point_of_edge e x y in let r = point_of_edge f x y in let m = { on_g = s.k_ * r.n_; on_e = r.k_ * s.n_; over = s.n_ * r.n_ } in
  ghost_ (is_meeting_def e f m; product s.n_ r.n_; Distance_laws.not_below s.k_ r.n_; Distance_laws.not_below r.k_ s.n_; scaled r.n_ s.k_ s.n_; scaled s.n_ r.k_ r.n_;
    let over (n : t) (p : t) (a : t) (d : t) (k : t) (x : {x : t | n * x = n * a + k * d}) : {u : unit | (n * p) * x = (n * p) * a + (k * p) * d} = let _ : {u : unit | (n * p) * x = p * (n * x) && p * (n * a + k * d) = (n * p) * a + (k * p) * d} = () in () in
    over s.n_ r.n_ e.a.x (e.b.x - e.a.x) s.k_ x; over s.n_ r.n_ e.a.y (e.b.y - e.a.y) s.k_ y; over r.n_ s.n_ f.a.x (f.b.x - f.a.x) r.k_ x; over r.n_ s.n_ f.a.y (f.b.y - f.a.y) r.k_ y); m
(* On the line of an edge that is not upright, a point that is not beyond its ends to the east or west is on the edge. *)
let (on_by_x @ total) (e : {e : edge | e.a.x <> e.b.x}) (x : {x : t | least e.a.x e.b.x <= x && x <= most e.a.x e.b.x}) (y : {y : t | left e x y = 0Z}) : {u : unit | on_edge e x y} =
  on_edge_def e x y; left_def e x y; least_def e.a.x e.b.x; most_def e.a.x e.b.x; least_def e.a.y e.b.y; most_def e.a.y e.b.y;
  let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in let p = x - e.a.x in let q = y - e.a.y in
  let _ : {u : unit | dx * q = dy * p} = () in product dy p; product dy (dx - p); product dx q; product dx (dy - q); let _ : {u : unit | dx * (dy - q) = dy * (dx - p)} = () in ()
let (on_by_y @ total) (e : {e : edge | e.a.y <> e.b.y}) (x : t) (y : {y : t | left e x y = 0Z && least e.a.y e.b.y <= y && y <= most e.a.y e.b.y}) : {u : unit | on_edge e x y} =
  on_edge_def e x y; left_def e x y; least_def e.a.x e.b.x; most_def e.a.x e.b.x; least_def e.a.y e.b.y; most_def e.a.y e.b.y;
  let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in let p = x - e.a.x in let q = y - e.a.y in
  let _ : {u : unit | dx * q = dy * p} = () in product dx q; product dx (dy - q); product dy p; product dy (dx - p); let _ : {u : unit | dy * (dx - p) = dx * (dy - q)} = () in ()
let (end_on @ total) (e : edge) : {u : unit | on_edge e e.a.x e.a.y && on_edge e e.b.x e.b.y} = on_edge_by e e.a.x e.a.y 0Z 1Z; on_edge_by e e.b.x e.b.y 1Z 1Z
(* Two edges on one line whose boxes meet: an end of one is on the other. *)
let (end_shared @ total) (e : edge) (f : {f : edge | share_point e f && left e f.a.x f.a.y = 0Z && left e f.b.x f.b.y = 0Z && left f e.a.x e.a.y = 0Z && left f e.b.x e.b.y = 0Z}) :
    {u : unit | on_edge e f.a.x f.a.y || on_edge e f.b.x f.b.y || on_edge f e.a.x e.a.y || on_edge f e.b.x e.b.y} =
  share_point_def e f; least_def e.a.x e.b.x; most_def e.a.x e.b.x; least_def e.a.y e.b.y; most_def e.a.y e.b.y; least_def f.a.x f.b.x; most_def f.a.x f.b.x; least_def f.a.y f.b.y; most_def f.a.y f.b.y;
  let is_in (p : t) (a : t) (b : t) : {r : bool | r === (least a b <= p && p <= most a b)} = least a b <= p && p <= most a b in
  if e.a.x = e.b.x && e.a.y = e.b.y then begin on_edge_def f e.a.x e.a.y end
  else if f.a.x = f.b.x && f.a.y = f.b.y then begin on_edge_def e f.a.x f.a.y end
  else if e.a.x <> e.b.x then begin
    left_def e f.a.x f.a.y; left_def e f.b.x f.b.y; let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in let gx = f.b.x - f.a.x in let gy = f.b.y - f.a.y in
    let _ : {u : unit | dx * gy = dy * gx} = () in product dx gy; product dy gx;
    if is_in f.a.x e.a.x e.b.x then on_by_x e f.a.x f.a.y else if is_in f.b.x e.a.x e.b.x then on_by_x e f.b.x f.b.y else on_by_x f e.a.x e.a.y end
  else begin
    left_def e f.a.x f.a.y; left_def e f.b.x f.b.y; let dy = e.b.y - e.a.y in let gx = f.b.x - f.a.x in let _ : {u : unit | dy * gx = 0Z} = () in product dy gx;
    if is_in f.a.y e.a.y e.b.y then on_by_y e f.a.x f.a.y else if is_in f.b.y e.a.y e.b.y then on_by_y e f.b.x f.b.y else on_by_y f e.a.x e.a.y end
let (shared_point @ total) (e : edge) (f : {f : edge | share_point e f}) : {m : meeting | is_meeting e f m} =
  let m = ends_of f e in ghost_ (share_point_def e f; shares_def m; balanced_def m);
  if m.c <> 0Z then meet f e m
  else begin
    ghost_ (end_shared e f; end_on e; end_on f);
    if on_edge e f.a.x f.a.y then at_corner e f f.a.x f.a.y else if on_edge e f.b.x f.b.y then at_corner e f f.b.x f.b.y else if on_edge f e.a.x e.a.y then at_corner e f e.a.x e.a.y else at_corner e f e.b.x e.b.y
  end

(* {1 The nearest} *)

(* [r] is the largest whole number that is at most p / q + 1/2. *)
let[@def transparent] is_nearest (p : t) (q : t) (r : t) : bool = 0Z < q && 2Z * q * r <= 2Z * p + q && 2Z * p + q < 2Z * q * (r + 1Z)
(* n / d square units, of which 10^30 are a square degree, times kx ky / 100. *)
let (cm2_told @ total) (kx : t) (ky : t) (f : {f : fraction | 0Z < f.d}) : {u : unit | is_nearest (kx * ky * f.n) (100_000_000_000_000_000_000_000_000_000_000Z * f.d) (in_cm2 kx ky f)} =
  in_cm2_def kx ky f; let below = ghost_ (100_000_000_000_000_000_000_000_000_000_000Z * f.d) in let _ : {u : unit | let p = 2Z * (kx * ky * f.n) + below in let r = p / (2Z * below) in r * (2Z * below) <= p && p < (r + 1Z) * (2Z * below)} = () in ()
