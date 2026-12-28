(* What [enters], [near] and [crosses] of geometry_spec.ml mean in points. A point of an edge is given by [k] and [n], with 0 <= k <= n and 0 < n: it lies k / n
   of the way from its first end to its second, so n times its x is n a.x + k (b.x - a.x), a whole number. All points of the plane whose coordinates are
   fractions can be written over one [n] so. *)
open Bigint
open Geometry_spec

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

(* {1 A box and an edge}  [enters] holds when a point of the edge is strictly within the box, and [meets] when one is within it or on its sides. *)

let[@def] strictly_in (q : box) (n : t) (x : t) (y : t) : bool = n * q.west < x && x < n * q.east && n * q.south < y && y < n * q.north
let[@def] in_box (q : box) (n : t) (x : t) (y : t) : bool = n * q.west <= x && x <= n * q.east && n * q.south <= y && y <= n * q.north
let (enters_by @ total) (e : edge) (q : box) (k : t) (n : {n : t | on_way k n && strictly_in q n (x_at e k n) (y_at e k n)}) : {u : unit | enters e q} =
  let x = x_at e k n in let y = y_at e k n in let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in
  enters_def e q; strictly_in_def q n x y; between e.a.x e.b.x k n; between e.a.y e.b.y k n;
  scaled n (least e.a.x e.b.x) q.east; scaled n q.west (most e.a.x e.b.x); scaled n (least e.a.y e.b.y) q.north; scaled n q.south (most e.a.y e.b.y);
  left_from e k n q.west q.north; left_from e k n q.east q.north; left_from e k n q.west q.south; left_from e k n q.east q.south;
  product dx (n * q.north - y); product dx (n * q.south - y); product dy (n * q.west - x); product dy (n * q.east - x);
  product n (left e q.west q.north); product n (left e q.east q.north); product n (left e q.west q.south); product n (left e q.east q.south)
let (meets_by @ total) (e : edge) (q : box) (k : t) (n : {n : t | on_way k n && in_box q n (x_at e k n) (y_at e k n)}) : {u : unit | meets e q} =
  let x = x_at e k n in let y = y_at e k n in let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in
  meets_def e q; in_box_def q n x y; between e.a.x e.b.x k n; between e.a.y e.b.y k n;
  scaled n (least e.a.x e.b.x) q.east; scaled n q.west (most e.a.x e.b.x); scaled n (least e.a.y e.b.y) q.north; scaled n q.south (most e.a.y e.b.y);
  left_from e k n q.west q.north; left_from e k n q.east q.north; left_from e k n q.west q.south; left_from e k n q.east q.south;
  product dx (n * q.north - y); product dx (n * q.south - y); product dy (n * q.west - x); product dy (n * q.east - x);
  product n (left e q.west q.north); product n (left e q.east q.north); product n (left e q.west q.south); product n (left e q.east q.south)

(* {1 The other way round: such a point}  With [strict] the limits are left out. *)

let[@def transparent] less (strict : bool) (p : t) (q : t) : bool = if strict then p < q else p <= q
(* p / q, for q above 0. *)
type ratio = { p : t; q : above_0 }
let[@def transparent] under (strict : bool) (a : ratio) (b : ratio) : bool = less strict (a.p * b.q) (b.p * a.q)
let (larger @ total) (a : ratio) (b : ratio) : {r : ratio | (r === a || r === b) && under false a r && under false b r} = if a.p * b.q < b.p * a.q then b else a
let (smaller @ total) (a : ratio) (b : ratio) : {r : ratio | (r === a || r === b) && under false r a && under false r b} = if a.p * b.q < b.p * a.q then a else b
let (chained @ total) (strict : bool) (a : ratio) (b : {b : ratio | under false a b}) (c : {c : ratio | under strict b c}) : {u : unit | under strict a c} =
  let _ : {u : unit | (a.p * c.q) * b.q = (a.p * b.q) * c.q && (c.p * a.q) * b.q = (c.p * b.q) * a.q && (b.p * a.q) * c.q = (b.p * c.q) * a.q} = () in
  scaled b.q (a.p * c.q) (c.p * a.q); scaled c.q (a.p * b.q) (b.p * a.q); scaled a.q (b.p * c.q) (c.p * b.q)
let (chained_down @ total) (strict : bool) (a : ratio) (b : {b : ratio | under strict a b}) (c : {c : ratio | under false b c}) : {u : unit | under strict a c} =
  let _ : {u : unit | (a.p * c.q) * b.q = (a.p * b.q) * c.q && (c.p * a.q) * b.q = (c.p * b.q) * a.q && (b.p * a.q) * c.q = (b.p * c.q) * a.q} = () in
  scaled b.q (a.p * c.q) (c.p * a.q); scaled c.q (a.p * b.q) (b.p * a.q); scaled a.q (b.p * c.q) (c.p * b.q)
let (middle_of @ total) (strict : bool) (a : ratio) (b : {b : ratio | under strict a b}) : {r : ratio | under strict a r && under strict r b} =
  let q : above_0 = ghost_ (product a.q b.q); 2Z * (a.q * b.q) in let r = { p = a.p * b.q + b.p * a.q; q } in
  ghost_ (scaled a.q (a.p * b.q) (b.p * a.q); scaled b.q (a.p * b.q) (b.p * a.q);
    let _ : {u : unit | a.p * r.q = a.q * (a.p * b.q) + a.q * (a.p * b.q) && r.p * a.q = a.q * (a.p * b.q) + a.q * (b.p * a.q)
      && b.p * r.q = b.q * (b.p * a.q) + b.q * (b.p * a.q) && r.p * b.q = b.q * (a.p * b.q) + b.q * (b.p * a.q)} = () in ());
  r

(* One direction of an edge from [a] to [b], measured along the way of the edge: the box begins after [enter] and ends after [leave] of [long]. *)
type axis = { enter : t; leave : t; long : t }
let (axis_of @ total) (strict : bool) (a : t) (b : t) (low : t) (high : {h : t | less strict low h && less strict (least a b) h && less strict low (most a b)}) :
    {r : axis | r === (if a <= b then { enter = low - a; leave = high - a; long = b - a } else { enter = a - high; leave = a - low; long = a - b }) && 0Z <= r.long && less strict r.enter r.leave && less strict r.enter r.long && less strict 0Z r.leave} =
  ghost_ (least_def a b; most_def a b); if a <= b then { enter = low - a; leave = high - a; long = b - a } else { enter = a - high; leave = a - low; long = a - b }
let (between_axis @ total) (strict : bool) (a : t) (b : t) (low : t) (high : t) (r : {r : axis | r === (if a <= b then { enter = low - a; leave = high - a; long = b - a } else { enter = a - high; leave = a - low; long = a - b })
      && less strict r.enter r.leave && less strict r.enter r.long && less strict 0Z r.leave}) (s : {s : ratio | r.long = 0Z || (less strict (r.enter * s.q) (s.p * r.long) && less strict (s.p * r.long) (r.leave * s.q))}) :
    {u : unit | let v = s.q * a + s.p * (b - a) in less strict (s.q * low) v && less strict v (s.q * high)} =
  let n = s.q in let k = s.p in scaled n low a; scaled n a high;
  let _ : {u : unit | r.enter * n = (if a <= b then n * low - n * a else n * a - n * high) && r.leave * n = (if a <= b then n * high - n * a else n * a - n * low) && k * r.long = (if a <= b then k * (b - a) else 0Z - k * (b - a))} = () in ()

(* The part of the way for which the edge is between the sides, from both directions. *)
let (common @ total) (strict : bool) (x : axis) (y : {y : axis | 0Z <= x.long && 0Z <= y.long && less strict x.enter x.leave && less strict x.enter x.long && less strict 0Z x.leave && less strict y.enter y.leave && less strict y.enter y.long && less strict 0Z y.leave
      && (x.long = 0Z || y.long = 0Z || (less strict (x.enter * y.long) (y.leave * x.long) && less strict (y.enter * x.long) (x.leave * y.long)))}) :
    {s : ratio | 0Z <= s.p && s.p <= s.q && (x.long = 0Z || (less strict (x.enter * s.q) (s.p * x.long) && less strict (s.p * x.long) (x.leave * s.q)))
      && (y.long = 0Z || (less strict (y.enter * s.q) (s.p * y.long) && less strict (s.p * y.long) (y.leave * s.q)))} =
  let none = { p = 0Z; q = 1Z } in let all = { p = 1Z; q = 1Z } in
  if x.long = 0Z then
    if y.long = 0Z then none
    else begin
      let yl = { p = y.enter; q = y.long } in let yh = { p = y.leave; q = y.long } in ghost_ (scaled y.long y.enter y.leave);
      let low = larger none yl in let high = smaller all yh in let m = middle_of strict low high in ghost_ (chained strict none low m; chained strict yl low m; chained_down strict m high all; chained_down strict m high yh); m
    end
  else begin
    let xl = { p = x.enter; q = x.long } in let xh = { p = x.leave; q = x.long } in ghost_ (scaled x.long x.enter x.leave);
    let low = larger none xl in let high = smaller all xh in
    if y.long = 0Z then begin let m = middle_of strict low high in ghost_ (chained strict none low m; chained strict xl low m; chained_down strict m high all; chained_down strict m high xh); m end
    else begin
      let yl = { p = y.enter; q = y.long } in let yh = { p = y.leave; q = y.long } in ghost_ (scaled y.long y.enter y.leave);
      let low2 = larger low yl in let high2 = smaller high yh in let m = middle_of strict low2 high2 in
      ghost_ (chained strict low low2 m; chained strict yl low2 m; chained_down strict m high2 high; chained_down strict m high2 yh;
        chained strict none low m; chained strict xl low m; chained_down strict m high all; chained_down strict m high xh); m
    end
  end

type spot = { k : t; n : t }
let (common_point @ total) (strict : bool) (e : edge) (q : {q : box | less strict q.west q.east && less strict q.south q.north && less strict (least e.a.x e.b.x) q.east && less strict q.west (most e.a.x e.b.x)
      && less strict (least e.a.y e.b.y) q.north && less strict q.south (most e.a.y e.b.y)
      && (e.a.x = e.b.x || e.a.y = e.b.y || ((less strict (left e q.west q.north) 0Z || less strict (left e q.east q.north) 0Z || less strict (left e q.west q.south) 0Z || less strict (left e q.east q.south) 0Z)
        && (less strict 0Z (left e q.west q.north) || less strict 0Z (left e q.east q.north) || less strict 0Z (left e q.west q.south) || less strict 0Z (left e q.east q.south))))}) :
    {s : spot | on_way s.k s.n && less strict (s.n * q.west) (x_at e s.k s.n) && less strict (x_at e s.k s.n) (s.n * q.east) && less strict (s.n * q.south) (y_at e s.k s.n) && less strict (y_at e s.k s.n) (s.n * q.north)} =
  let x = axis_of strict e.a.x e.b.x q.west q.east in let y = axis_of strict e.a.y e.b.y q.south q.north in
  ghost_ (left_def e q.west q.north; left_def e q.east q.north; left_def e q.west q.south; left_def e q.east q.south;
    let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in product dx (q.north - q.south); product dy (q.east - q.west);
    let _ : {u : unit | dx * (q.north - e.a.y) = dx * (q.south - e.a.y) + dx * (q.north - q.south) && dy * (q.east - e.a.x) = dy * (q.west - e.a.x) + dy * (q.east - q.west)} = () in
    let _ : {u : unit | x.enter * y.long = (if 0Z <= dy then (if 0Z <= dx then dy * (q.west - e.a.x) else 0Z - dy * (q.east - e.a.x)) else (if 0Z <= dx then 0Z - dy * (q.west - e.a.x) else dy * (q.east - e.a.x)))} = () in
    let _ : {u : unit | x.leave * y.long = (if 0Z <= dy then (if 0Z <= dx then dy * (q.east - e.a.x) else 0Z - dy * (q.west - e.a.x)) else (if 0Z <= dx then 0Z - dy * (q.east - e.a.x) else dy * (q.west - e.a.x)))} = () in
    let _ : {u : unit | y.enter * x.long = (if 0Z <= dx then (if 0Z <= dy then dx * (q.south - e.a.y) else 0Z - dx * (q.north - e.a.y)) else (if 0Z <= dy then 0Z - dx * (q.south - e.a.y) else dx * (q.north - e.a.y)))} = () in
    let _ : {u : unit | y.leave * x.long = (if 0Z <= dx then (if 0Z <= dy then dx * (q.north - e.a.y) else 0Z - dx * (q.south - e.a.y)) else (if 0Z <= dy then 0Z - dx * (q.north - e.a.y) else dx * (q.south - e.a.y)))} = () in ());
  let s = common strict x y in
  ghost_ (between_axis strict e.a.x e.b.x q.west q.east x s; between_axis strict e.a.y e.b.y q.south q.north y s);
  { k = s.p; n = s.q }

type wide = {q : box | q.west < q.east && q.south < q.north}
let (entering_point @ total) (e : edge) (q : {q : wide | enters e q}) : {s : spot | on_way s.k s.n && strictly_in q s.n (x_at e s.k s.n) (y_at e s.k s.n)} =
  ghost_ (enters_def e q; left_def e q.west q.north); let s = common_point true e q in ghost_ (strictly_in_def q s.n (x_at e s.k s.n) (y_at e s.k s.n)); s
let (meeting_point @ total) (e : edge) (q : {q : box | q.west <= q.east && q.south <= q.north && meets e q}) : {s : spot | on_way s.k s.n && in_box q s.n (x_at e s.k s.n) (y_at e s.k s.n)} =
  ghost_ (meets_def e q); let s = common_point false e q in ghost_ (in_box_def q s.n (x_at e s.k s.n) (y_at e s.k s.n)); s
