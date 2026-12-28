(* [near] of geometry_spec.ml in points: it holds when a point of the edge and a point of the box are at most [reach] apart. *)
open Bigint
open Geometry_spec
open Point_laws

let (squares @ total) (u : t) (v : t) : {w : unit | 0Z <= square u && ((0Z - v <= u && u <= v) || 0Z - v > v || square v < square u) && (not (0Z - v <= u && u <= v) || square u <= square v)} =
  square_def u; square_def v; product u u; let _ : {w : unit | v * v - u * u = (v - u) * (v + u)} = () in product (v - u) (v + u)

type up_0 = {n : t | 0Z <= n}
let (not_below @ total) (p : up_0) (q : up_0) : {u : unit | 0Z <= p * q} = ()
let (square_up @ total) (p : t) : {u : unit | 0Z <= p * p} = if 0Z <= p then not_below p p else not_below (0Z - p) (0Z - p)
let (of_two @ total) (p : up_0) (q : up_0) : {r : up_0 | r = p + q} = p + q
(* With nn = n^2: a square of n times a length is at most that of n times [reach], and so is one that is less by [c]. *)
let (at_most @ total) (nn : above_0) (v : t) (rr : t) (c : {c : t | 0Z <= c}) (sum : {s : t | nn * v = s - c && s <= nn * rr}) : {u : unit | v <= rr} = scaled nn rr v
let (at_most_long @ total) (nn : above_0) (v : t) (rr : t) (long : above_0) (c : {c : t | 0Z <= c}) (sum : {s : t | long * s = nn * v + c && s <= nn * rr}) : {u : unit | v <= rr * long} =
  scaled long sum (nn * rr); let _ : {u : unit | long * (nn * rr) = nn * (rr * long)} = () in scaled nn (rr * long) v
(* [u] and [v] from the first end to the point, [dx] and [dy] to the second end. *)
let[@def transparent] apart (u : t) (v : t) (dx : t) (dy : t) (k : t) (n : t) : t = (n * u - k * dx) * (n * u - k * dx) + (n * v - k * dy) * (n * v - k * dy)
let (before_it @ total) (u : t) (v : t) (dx : t) (dy : t) (k : t) (n : {n : t | on_way k n && u * dx + v * dy <= 0Z}) (rr : {r : t | apart u v dx dy k n <= n * n * r}) : {w : unit | u * u + v * v <= rr} =
  let along = u * dx + v * dy in let long = dx * dx + dy * dy in
  product n n; not_below n k; not_below (n * k) (0Z - along); not_below k k; square_up dx; square_up dy; not_below (k * k) long;
  let c = of_two ((k * k) * long) (2Z * ((n * k) * (0Z - along))) in
  let _ : {w : unit | n * n * (u * u + v * v) = apart u v dx dy k n - c} = () in at_most (n * n) (u * u + v * v) rr c (apart u v dx dy k n)
let (behind_it @ total) (u : t) (v : t) (dx : t) (dy : t) (k : t) (n : {n : t | on_way k n && dx * dx + dy * dy <= u * dx + v * dy}) (rr : {r : t | apart u v dx dy k n <= n * n * r}) :
    {w : unit | (u - dx) * (u - dx) + (v - dy) * (v - dy) <= rr} =
  let over = u * dx + v * dy - (dx * dx + dy * dy) in let long = dx * dx + dy * dy in let m = n - k in
  product n n; not_below n m; not_below (n * m) over; not_below m m; square_up dx; square_up dy; not_below (m * m) long;
  let c = of_two (2Z * ((n * m) * over)) ((m * m) * long) in
  let _ : {w : unit | n * n * ((u - dx) * (u - dx) + (v - dy) * (v - dy)) = apart u v dx dy k n - c} = () in at_most (n * n) ((u - dx) * (u - dx) + (v - dy) * (v - dy)) rr c (apart u v dx dy k n)
let (beside_it @ total) (u : t) (v : t) (dx : t) (dy : t) (k : t) (n : {n : t | on_way k n && 0Z < dx * dx + dy * dy}) (rr : {r : t | apart u v dx dy k n <= n * n * r}) :
    {w : unit | (dx * v - dy * u) * (dx * v - dy * u) <= rr * (dx * dx + dy * dy)} =
  let long = dx * dx + dy * dy in let rest = n * (u * dx + v * dy) - k * long in square_up rest; product n n;
  let _ : {w : unit | long * apart u v dx dy k n = n * n * ((dx * v - dy * u) * (dx * v - dy * u)) + rest * rest} = () in at_most_long (n * n) ((dx * v - dy * u) * (dx * v - dy * u)) rr long (rest * rest) (apart u v dx dy k n)

let (same_product @ total) (p : t) (q : t) (r : {r : t | p = r}) (s : {s : t | q = s}) : {u : unit | p * q = r * s} = ()
let (moved_square @ total) (n : t) (x : t) (a : t) (k : t) (d : t) : {w : unit | square (n * x - (n * a + k * d)) = (n * (x - a) - k * d) * (n * (x - a) - k * d)} =
  square_def (n * (x - a) - k * d); let _ : {w : unit | n * x - (n * a + k * d) = n * (x - a) - k * d} = () in ()
let (square_of_product @ total) (n : t) (r : t) : {w : unit | square (n * r) = n * n * (r * r)} = square_def (n * r)
let (closer @ total) (u : t) (v : {v : t | (0Z <= u && u <= v) || (v <= u && u <= 0Z)}) : {w : unit | square u <= square v} =
  square_def u; square_def v; let _ : {w : unit | v * v - u * u = (v - u) * (v + u)} = () in if 0Z <= v then not_below (v - u) (v + u) else not_below (u - v) (0Z - v - u)
let (within_by @ total) (e : edge) (reach : t) (x : t) (y : t) (k : t) (n : {n : t | on_way k n && square (n * x - x_at e k n) + square (n * y - y_at e k n) <= square (n * reach)}) : {u : unit | within e reach x y} =
  let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in let u = x - e.a.x in let v = y - e.a.y in
  moved_square n x e.a.x k dx; moved_square n y e.a.y k dy; square_of_product n reach;
  let rr : {r : t | r = reach * reach && apart u v dx dy k n <= n * n * r} = reach * reach in
  within_def e reach x y; left_def e x y; square_def dx; square_def dy; square_def u; square_def v; square_def (u - dx); square_def (v - dy); square_def reach; square_def (dx * v - dy * u);
  if u * dx + v * dy <= 0Z then before_it u v dx dy k n rr
  else if dx * dx + dy * dy <= u * dx + v * dy then behind_it u v dx dy k n rr
  else begin square_up dx; square_up dy; same_product (square reach) (square dx + square dy) rr (dx * dx + dy * dy); beside_it u v dx dy k n rr end

(* A point of the box, over [n]. *)
let (near_by @ total) (e : edge) (reach : up_0) (q : wide) (k : t) (n : {n : t | on_way k n}) (x : t) (y : {y : t | in_box q n x y && square (x - x_at e k n) + square (y - y_at e k n) <= square (n * reach)}) : {u : unit | near e reach q} =
  let ex = x_at e k n in let ey = y_at e k n in let far = n * reach in
  near_def e reach q; in_box_def q n x y; not_below n reach; squares (x - ex) far; squares (y - ey) far; squares 0Z far; square_def 0Z;
  let _ : {u : unit | n * (q.west - reach) = n * q.west - far && n * (q.east + reach) = n * q.east + far && n * (q.south - reach) = n * q.south - far && n * (q.north + reach) = n * q.north + far} = () in
  let west = { q with west = q.west - reach; east = q.east + reach } in let south = { q with south = q.south - reach; north = q.north + reach } in
  in_box_def west n ex ey; in_box_def south n ex ey;
  if n * q.south <= ey && ey <= n * q.north then meets_by e west k n
  else if n * q.west <= ex && ex <= n * q.east then meets_by e south k n
  else begin
    let cx = if ex < n * q.west then q.west else q.east in let cy = if ey < n * q.south then q.south else q.north in
    closer (n * cx - ex) (x - ex); closer (n * cy - ey) (y - ey); within_by e reach cx cy k n
  end

let (foot_square @ total) (dx : t) (dy : t) (c : t) (long : {l : above_0 | l = dx * dx + dy * dy}) (rr : {r : t | c * c <= r * long}) : {w : unit | (0Z - dy * c) * (0Z - dy * c) + (dx * c) * (dx * c) <= long * long * rr} =
  let _ : {w : unit | (0Z - dy * c) * (0Z - dy * c) + (dx * c) * (dx * c) = long * (c * c)} = () in scaled long (rr * long) (c * c); let _ : {w : unit | long * (rr * long) = long * long * rr} = () in ()
let (foot_is @ total) (dx : t) (dy : t) (u : t) (v : t) (long : {l : above_0 | l = square dx + square dy}) (rr : {r : t | (dx * v - dy * u) * (dx * v - dy * u) <= r * long}) (reach : {r : t | rr = square r}) :
    {w : unit | let along = u * dx + v * dy in (long * u - along * dx) * (long * u - along * dx) + (long * v - along * dy) * (long * v - along * dy) <= long * long * rr} =
  let along = u * dx + v * dy in let c = dx * v - dy * u in
  square_def dx; square_def dy; foot_square dx dy c long rr;
  let _ : {w : unit | long * u - along * dx = 0Z - dy * c && long * v - along * dy = dx * c} = () in
  same_product (long * u - along * dx) (long * u - along * dx) (0Z - dy * c) (0Z - dy * c); same_product (long * v - along * dy) (long * v - along * dy) (dx * c) (dx * c)
(* A point of the edge and one of the box, over the same [n]. *)
type pair = { at_ : spot; px : t; py : t }
let[@def] is_pair (e : edge) (reach : t) (q : box) (w : pair) : bool =
  let k = w.at_.k in let n = w.at_.n in on_way k n && in_box q n w.px w.py && square (w.px - (n * e.a.x + k * (e.b.x - e.a.x))) + square (w.py - (n * e.a.y + k * (e.b.y - e.a.y))) <= square (n * reach)
let (foot @ total) (e : edge) (reach : up_0) (x : t) (y : {y : t | within e reach x y}) :
    {s : spot | on_way s.k s.n && square (s.n * x - x_at e s.k s.n) + square (s.n * y - y_at e s.k s.n) <= square (s.n * reach)} =
  let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in let u = x - e.a.x in let v = y - e.a.y in let along = u * dx + v * dy in let long = square dx + square dy in
  ghost_ (within_def e reach x y);
  if along <= 0Z then { k = 0Z; n = 1Z } else if long <= along then { k = 1Z; n = 1Z }
  else begin
    ghost_ (
      let c = dx * v - dy * u in left_def e x y; square_def c;
      let rr : {r : t | r = square reach && c * c <= r * long} = square reach in
      foot_is dx dy u v long rr reach; square_of_product long reach; square_def reach; same_product (long * long) rr (long * long) (reach * reach);
      moved_square long x e.a.x along dx; moved_square long y e.a.y along dy);
    { k = along; n = long }
  end
let (in_middle @ total) (low : t) (v : t) (high : {h : t | low <= h}) (far : {f : t | 0Z <= f && low - f <= v && v <= high + f}) : {r : t | low <= r && r <= high && square (r - v) <= square far && (r = v || v < low || high < v)} =
  let r = if v < low then low else if high < v then high else v in ghost_ (squares (r - v) far; squares 0Z far; square_def 0Z); r
let (near_point @ total) (e : edge) (reach : up_0) (q : {q : wide | near e reach q}) : {w : pair | is_pair e reach q w} =
  ghost_ (near_def e reach q; square_def 0Z);
  let ok (s : {s : spot | on_way s.k s.n}) (px : t) (py : {y : t | in_box q s.n px y && square (px - x_at e s.k s.n) + square (y - y_at e s.k s.n) <= square (s.n * reach)}) : {w : pair | is_pair e reach q w} =
    let w = { at_ = s; px; py } in ghost_ (is_pair_def e reach q w); w in
  let corner (x : {x : t | x = q.west || x = q.east}) (y : {y : t | (y = q.south || y = q.north) && within e reach x y}) : {w : pair | is_pair e reach q w} =
    let s = foot e reach x y in ghost_ (in_box_def q s.n (s.n * x) (s.n * y); scaled s.n q.west q.east; scaled s.n q.south q.north); ok s (s.n * x) (s.n * y) in
  let sides (n : above_0) : {u : unit | let far = n * reach in 0Z <= far && n * (q.west - reach) = n * q.west - far && n * (q.east + reach) = n * q.east + far && n * (q.south - reach) = n * q.south - far && n * (q.north + reach) = n * q.north + far
      && n * q.west <= n * q.east && n * q.south <= n * q.north} = not_below n reach; scaled n q.west q.east; scaled n q.south q.north in
  let west = { q with west = q.west - reach; east = q.east + reach } in let south = { q with south = q.south - reach; north = q.north + reach } in
  if meets e west then begin
    let s = meeting_point e west in let x = x_at e s.k s.n in let y = y_at e s.k s.n in ghost_ (in_box_def west s.n x y; sides s.n);
    let px = in_middle (s.n * q.west) x (s.n * q.east) (s.n * reach) in ghost_ (in_box_def q s.n px y); ok s px y
  end else if meets e south then begin
    let s = meeting_point e south in let x = x_at e s.k s.n in let y = y_at e s.k s.n in ghost_ (in_box_def south s.n x y; sides s.n);
    let py = in_middle (s.n * q.south) y (s.n * q.north) (s.n * reach) in ghost_ (in_box_def q s.n x py); ok s x py
  end else if within e reach q.west q.north then corner q.west q.north
  else if within e reach q.east q.north then corner q.east q.north
  else if within e reach q.west q.south then corner q.west q.south
  else corner q.east q.south
