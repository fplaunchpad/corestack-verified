(* When an edge and a box have a point in common. A point of an edge is given by [k] and [n], with 0 <= k <= n and 0 < n: it lies k / n of the way
   from its first end to its second, so n times its x is n a.x + k (b.x - a.x), a whole number. All points of the plane whose coordinates are
   fractions can be written over one [n] so. *)
open Bigint
open Land_spec

type above_0 = {n : t | 0Z < n}
let[@def transparent] on_way (k : t) (n : t) : bool = 0Z <= k && k <= n && 0Z < n
let[@def transparent] x_at (e : edge) (k : t) (n : t) : t = n * e.a.x + k * (e.b.x - e.a.x)
let[@def transparent] y_at (e : edge) (k : t) (n : t) : t = n * e.a.y + k * (e.b.y - e.a.y)

(* {1 Signs} *)

let (product @ total) (p : t) (q : t) : {u : unit | ((0Z < p && 0Z < q) || (p < 0Z && q < 0Z)) === (0Z < p * q) && (p = 0Z || q = 0Z) === (p * q = 0Z)} = ()
(* n times the cross product, from a point of the edge. *)
let (left_from @ total) (e : edge) (k : t) (n : t) (x : t) (y : t) :
    {u : unit | n * left e x y = (e.b.x - e.a.x) * (n * y - y_at e k n) - (e.b.y - e.a.y) * (n * x - x_at e k n)} =
  left_def e x y;
  let dx = ghost_ (e.b.x - e.a.x) in let dy = ghost_ (e.b.y - e.a.y) in
  let _ : {u : unit | n * (dx * (y - e.a.y) - dy * (x - e.a.x)) = dx * (n * y - (n * e.a.y + k * dy)) - dy * (n * x - (n * e.a.x + k * dx))} = () in ()
let (between @ total) (a : t) (b : t) (k : t) (n : {n : t | on_way k n}) : {u : unit | let v = n * a + k * (b - a) in n * least a b <= v && v <= n * most a b} =
  least_def a b; most_def a b; product k (b - a); product (n - k) (b - a);
  let _ : {u : unit | n * b = n * a + k * (b - a) + (n - k) * (b - a)} = () in ()
let (scaled @ total) (n : above_0) (p : t) (q : t) : {u : unit | (p < q) === (n * p < n * q) && (p <= q) === (n * p <= n * q)} = product n (q - p); let _ : {u : unit | n * (q - p) = n * q - n * p} = () in ()

(* {1 A box and an edge}  [meets] holds when a point of the edge is in the box or on its sides. *)

type box = { west : t; east : t; south : t; north : t }
(* The edge is not wholly on one side of the box, and the box is not wholly on one side of its line. *)
let[@def] meets (e : edge) (q : box) : bool =
  let nw = left e q.west q.north in let ne = left e q.east q.north in let sw = left e q.west q.south in let se = left e q.east q.south in
  least e.a.x e.b.x <= q.east && q.west <= most e.a.x e.b.x && least e.a.y e.b.y <= q.north && q.south <= most e.a.y e.b.y
  && (nw <= 0Z || ne <= 0Z || sw <= 0Z || se <= 0Z) && (0Z <= nw || 0Z <= ne || 0Z <= sw || 0Z <= se)

let[@def] in_box (q : box) (n : t) (x : t) (y : t) : bool = n * q.west <= x && x <= n * q.east && n * q.south <= y && y <= n * q.north
let (meets_by @ total) (e : edge) (q : box) (k : t) (n : {n : t | on_way k n && in_box q n (x_at e k n) (y_at e k n)}) : {u : unit | meets e q} =
  let x = x_at e k n in let y = y_at e k n in let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in
  meets_def e q; in_box_def q n x y; between e.a.x e.b.x k n; between e.a.y e.b.y k n;
  scaled n (least e.a.x e.b.x) q.east; scaled n q.west (most e.a.x e.b.x); scaled n (least e.a.y e.b.y) q.north; scaled n q.south (most e.a.y e.b.y);
  left_from e k n q.west q.north; left_from e k n q.east q.north; left_from e k n q.west q.south; left_from e k n q.east q.south;
  product dx (n * q.north - y); product dx (n * q.south - y); product dy (n * q.west - x); product dy (n * q.east - x);
  product n (left e q.west q.north); product n (left e q.east q.north); product n (left e q.west q.south); product n (left e q.east q.south)

(* {1 The other way round: such a point} *)

(* p / q, for q above 0. *)
type ratio = { p : t; q : above_0 }
let (larger @ total) (a : ratio) (b : ratio) : {r : ratio | (r === a || r === b) && a.p * r.q <= r.p * a.q && b.p * r.q <= r.p * b.q} = if a.p * b.q < b.p * a.q then b else a
let (smaller @ total) (a : ratio) (b : ratio) : {r : ratio | (r === a || r === b) && r.p * a.q <= a.p * r.q && r.p * b.q <= b.p * r.q} = if a.p * b.q < b.p * a.q then a else b
let (chained @ total) (a : ratio) (b : {b : ratio | a.p * b.q <= b.p * a.q}) (c : {c : ratio | b.p * c.q <= c.p * b.q}) : {u : unit | a.p * c.q <= c.p * a.q} =
  let _ : {u : unit | (a.p * c.q) * b.q = (a.p * b.q) * c.q && (c.p * a.q) * b.q = (c.p * b.q) * a.q && (b.p * a.q) * c.q = (b.p * c.q) * a.q} = () in
  scaled b.q (a.p * c.q) (c.p * a.q); scaled c.q (a.p * b.q) (b.p * a.q); scaled a.q (b.p * c.q) (c.p * b.q)
let (chained_down @ total) (a : ratio) (b : {b : ratio | a.p * b.q <= b.p * a.q}) (c : {c : ratio | b.p * c.q <= c.p * b.q}) : {u : unit | a.p * c.q <= c.p * a.q} =
  let _ : {u : unit | (a.p * c.q) * b.q = (a.p * b.q) * c.q && (c.p * a.q) * b.q = (c.p * b.q) * a.q && (b.p * a.q) * c.q = (b.p * c.q) * a.q} = () in
  scaled b.q (a.p * c.q) (c.p * a.q); scaled c.q (a.p * b.q) (b.p * a.q); scaled a.q (b.p * c.q) (c.p * b.q)
let (middle_of @ total) (a : ratio) (b : {b : ratio | a.p * b.q <= b.p * a.q}) : {r : ratio | a.p * r.q <= r.p * a.q && r.p * b.q <= b.p * r.q} =
  let q : above_0 = ghost_ (product a.q b.q); 2Z * (a.q * b.q) in let r = { p = a.p * b.q + b.p * a.q; q } in
  ghost_ (scaled a.q (a.p * b.q) (b.p * a.q); scaled b.q (a.p * b.q) (b.p * a.q);
    let _ : {u : unit | a.p * r.q = a.q * (a.p * b.q) + a.q * (a.p * b.q) && r.p * a.q = a.q * (a.p * b.q) + a.q * (b.p * a.q)
      && b.p * r.q = b.q * (b.p * a.q) + b.q * (b.p * a.q) && r.p * b.q = b.q * (a.p * b.q) + b.q * (b.p * a.q)} = () in ());
  r

(* One direction of an edge from [a] to [b], measured along the way of the edge: the box begins after [enter] and ends after [leave] of [long]. *)
type axis = { enter : t; leave : t; long : t }
let (axis_of @ total) (a : t) (b : t) (low : t) (high : {h : t | low <= h && least a b <= h && low <= most a b}) :
    {r : axis | r === (if a <= b then { enter = low - a; leave = high - a; long = b - a } else { enter = a - high; leave = a - low; long = a - b }) && 0Z <= r.long && r.enter <= r.leave && r.enter <= r.long && 0Z <= r.leave} =
  ghost_ (least_def a b; most_def a b); if a <= b then { enter = low - a; leave = high - a; long = b - a } else { enter = a - high; leave = a - low; long = a - b }
let (between_axis @ total) (a : t) (b : t) (low : t) (high : t) (r : {r : axis | r === (if a <= b then { enter = low - a; leave = high - a; long = b - a } else { enter = a - high; leave = a - low; long = a - b })
      && r.enter <= r.leave && r.enter <= r.long && 0Z <= r.leave}) (s : {s : ratio | r.long = 0Z || (r.enter * s.q <= s.p * r.long && s.p * r.long <= r.leave * s.q)}) :
    {u : unit | let v = s.q * a + s.p * (b - a) in s.q * low <= v && v <= s.q * high} =
  let n = s.q in let k = s.p in scaled n low a; scaled n a high;
  let _ : {u : unit | r.enter * n = (if a <= b then n * low - n * a else n * a - n * high) && r.leave * n = (if a <= b then n * high - n * a else n * a - n * low) && k * r.long = (if a <= b then k * (b - a) else 0Z - k * (b - a))} = () in ()

(* The part of the way for which the edge is between the sides, from both directions. *)
let (common @ total) (x : axis) (y : {y : axis | 0Z <= x.long && 0Z <= y.long && x.enter <= x.leave && x.enter <= x.long && 0Z <= x.leave && y.enter <= y.leave && y.enter <= y.long && 0Z <= y.leave
      && (x.long = 0Z || y.long = 0Z || (x.enter * y.long <= y.leave * x.long && y.enter * x.long <= x.leave * y.long))}) :
    {s : ratio | 0Z <= s.p && s.p <= s.q && (x.long = 0Z || (x.enter * s.q <= s.p * x.long && s.p * x.long <= x.leave * s.q))
      && (y.long = 0Z || (y.enter * s.q <= s.p * y.long && s.p * y.long <= y.leave * s.q))} =
  let none = { p = 0Z; q = 1Z } in let all = { p = 1Z; q = 1Z } in
  if x.long = 0Z then
    if y.long = 0Z then none
    else begin
      let yl = { p = y.enter; q = y.long } in let yh = { p = y.leave; q = y.long } in ghost_ (scaled y.long y.enter y.leave);
      let low = larger none yl in let high = smaller all yh in let m = middle_of low high in ghost_ (chained none low m; chained yl low m; chained_down m high all; chained_down m high yh); m
    end
  else begin
    let xl = { p = x.enter; q = x.long } in let xh = { p = x.leave; q = x.long } in ghost_ (scaled x.long x.enter x.leave);
    let low = larger none xl in let high = smaller all xh in
    if y.long = 0Z then begin let m = middle_of low high in ghost_ (chained none low m; chained xl low m; chained_down m high all; chained_down m high xh); m end
    else begin
      let yl = { p = y.enter; q = y.long } in let yh = { p = y.leave; q = y.long } in ghost_ (scaled y.long y.enter y.leave);
      let low2 = larger low yl in let high2 = smaller high yh in let m = middle_of low2 high2 in
      ghost_ (chained low low2 m; chained yl low2 m; chained_down m high2 high; chained_down m high2 yh;
        chained none low m; chained xl low m; chained_down m high all; chained_down m high xh); m
    end
  end

type share = { k : t; n : t }
let (common_point @ total) (e : edge) (q : {q : box | q.west <= q.east && q.south <= q.north && least e.a.x e.b.x <= q.east && q.west <= most e.a.x e.b.x
      && least e.a.y e.b.y <= q.north && q.south <= most e.a.y e.b.y
      && (e.a.x = e.b.x || e.a.y = e.b.y || ((left e q.west q.north <= 0Z || left e q.east q.north <= 0Z || left e q.west q.south <= 0Z || left e q.east q.south <= 0Z)
        && (0Z <= left e q.west q.north || 0Z <= left e q.east q.north || 0Z <= left e q.west q.south || 0Z <= left e q.east q.south)))}) :
    {s : share | on_way s.k s.n && s.n * q.west <= x_at e s.k s.n && x_at e s.k s.n <= s.n * q.east && s.n * q.south <= y_at e s.k s.n && y_at e s.k s.n <= s.n * q.north} =
  let x = axis_of e.a.x e.b.x q.west q.east in let y = axis_of e.a.y e.b.y q.south q.north in
  ghost_ (left_def e q.west q.north; left_def e q.east q.north; left_def e q.west q.south; left_def e q.east q.south;
    let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in product dx (q.north - q.south); product dy (q.east - q.west);
    let _ : {u : unit | dx * (q.north - e.a.y) = dx * (q.south - e.a.y) + dx * (q.north - q.south) && dy * (q.east - e.a.x) = dy * (q.west - e.a.x) + dy * (q.east - q.west)} = () in
    let _ : {u : unit | x.enter * y.long = (if 0Z <= dy then (if 0Z <= dx then dy * (q.west - e.a.x) else 0Z - dy * (q.east - e.a.x)) else (if 0Z <= dx then 0Z - dy * (q.west - e.a.x) else dy * (q.east - e.a.x)))} = () in
    let _ : {u : unit | x.leave * y.long = (if 0Z <= dy then (if 0Z <= dx then dy * (q.east - e.a.x) else 0Z - dy * (q.west - e.a.x)) else (if 0Z <= dx then 0Z - dy * (q.east - e.a.x) else dy * (q.west - e.a.x)))} = () in
    let _ : {u : unit | y.enter * x.long = (if 0Z <= dx then (if 0Z <= dy then dx * (q.south - e.a.y) else 0Z - dx * (q.north - e.a.y)) else (if 0Z <= dy then 0Z - dx * (q.south - e.a.y) else dx * (q.north - e.a.y)))} = () in
    let _ : {u : unit | y.leave * x.long = (if 0Z <= dx then (if 0Z <= dy then dx * (q.north - e.a.y) else 0Z - dx * (q.south - e.a.y)) else (if 0Z <= dy then 0Z - dx * (q.north - e.a.y) else dx * (q.south - e.a.y)))} = () in ());
  let s = common x y in
  ghost_ (between_axis e.a.x e.b.x q.west q.east x s; between_axis e.a.y e.b.y q.south q.north y s);
  { k = s.p; n = s.q }

let (meeting_point @ total) (e : edge) (q : {q : box | q.west <= q.east && q.south <= q.north && meets e q}) : {s : share | on_way s.k s.n && in_box q s.n (x_at e s.k s.n) (y_at e s.k s.n)} =
  ghost_ (meets_def e q); let s = common_point e q in ghost_ (in_box_def q s.n (x_at e s.k s.n) (y_at e s.k s.n)); s
