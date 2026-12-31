(* What one edge does close to a point. Edges and points are in whole numbers here, and a point close to another one is a fraction: (x, y) with [m] stands for
   (x / m, y / m), and the edge is taken [m] times. *)
open Bigint
open In_shapes
open Shape_spec
open Point_laws

(* {1 Words} *)

let[@def transparent] wide (e : edge) : t = e.b.x - e.a.x
let[@def transparent] high (e : edge) : t = e.b.y - e.a.y
(* Above 0 when the point is to the left of the edge, and 0 when it is on its line. *)
let[@def] beside (e : edge) (m : t) (x : t) (y : t) : t = wide e * (y - m * e.a.y) - high e * (x - m * e.a.x)
(* 1 for an edge that goes north and passes east of the point, -1 for one that goes south there, else 0. *)
let[@def] turn (e : edge) (m : t) (x : t) (y : t) : t =
  if m * e.a.y <= y && y < m * e.b.y && 0Z < beside e m x y then 1Z else if m * e.b.y <= y && y < m * e.a.y && beside e m x y < 0Z then -1Z else 0Z
let[@def transparent] amid (p : t) (q : t) (v : t) : bool = (p <= v && v <= q) || (q <= v && v <= p)
let[@def] on (e : edge) (m : t) (x : t) (y : t) : bool = beside e m x y = 0Z && amid (m * e.a.x) (m * e.b.x) x && amid (m * e.a.y) (m * e.b.y) y

(* A direction, as a corner: so much to the east and so much to the north. The first is not 0 when the second is. *)
let[@def transparent] is_way (d : corner) : bool = d.x <> 0Z || d.y <> 0Z
(* Seen in the direction [d], [p] is before [q]. *)
let[@def] before (d : corner) (p : corner) (q : corner) : bool = if 0Z < d.y then p.y < q.y else if d.y < 0Z then q.y < p.y else if 0Z < d.x then p.x < q.x else q.x < p.x
let[@def] bend (e : edge) (d : corner) : t = wide e * d.y - high e * d.x
let[@def transparent] sign (v : t) : t = if 0Z < v then 1Z else if v < 0Z then -1Z else 0Z
(* 1 when the edge leaves the point [p] in the direction [d], -1 when it comes to [p] from there, else 0. *)
let[@def] leaves (e : edge) (p : corner) (d : corner) : t =
  if beside e 1Z p.x p.y = 0Z && bend e d = 0Z then (if not (before d p e.a) && before d p e.b then 1Z else if not (before d p e.b) && before d p e.a then -1Z else 0Z) else 0Z

(* {1 Close to a point} *)

let[@def transparent] short (v : t) (m : t) : bool = v < m && 0Z - m < v
let (sign_near @ total) (m : t) (a : t) (c : {c : t | short c m}) : {u : unit | let v = m * a + c in (0Z < v) === (0Z < a || (a = 0Z && 0Z < c)) && (v < 0Z) === (a < 0Z || (a = 0Z && c < 0Z))} =
  if 0Z < a then (let _ : {u : unit | m * a = m + m * (a - 1Z)} = () in product m (a - 1Z)) else if a < 0Z then (let _ : {u : unit | m * a = m * (a + 1Z) - m} = () in product m (a + 1Z)) else ()
(* The height [a] beside one that is a little above or below [p]. *)
let (height_near @ total) (m : t) (a : t) (p : t) (c : {c : t | short c m}) : {u : unit | (m * a < m * p + c) === (a < p || (a = p && 0Z < c)) && (m * a = m * p + c) === (a = p && c = 0Z)} =
  sign_near m (p - a) c; let _ : {u : unit | m * (p - a) = m * p - m * a} = () in ()
let (beside_near @ total) (e : edge) (n : t) (m : t) (x : t) (y : t) (i : t) (j : t) : {u : unit | beside e (n * m) (m * x + i) (m * y + j) = m * beside e n x y + (wide e * j - high e * i)} =
  beside_def e (n * m) (m * x + i) (m * y + j); beside_def e n x y; let v = wide e in let h = high e in let k = y - n * e.a.y in let l = x - n * e.a.x in
  let _ : {u : unit | m * y + j - (n * m) * e.a.y = m * k + j && m * x + i - (n * m) * e.a.x = m * l + i} = () in
  let _ : {u : unit | v * (m * k + j) = m * (v * k) + v * j && h * (m * l + i) = m * (h * l) + h * i} = () in
  let _ : {u : unit | m * (v * k - h * l) = m * (v * k) - m * (h * l)} = () in ()

(* [m] is large enough for the edge and the direction. *)
let[@def] enough (e : edge) (d : corner) (m : t) : bool = 1Z < m && short d.x m && short d.y m && short (wide e) m && short (high e) m && short (bend e d) m && short (high e * d.x) m

(* {1 A direction that is not level}  Between a point a little to the west and one a little to the east the turns change by the edge that is there. *)

let[@def transparent] step (m : t) (p : corner) (d : corner) : corner = { x = m * p.x + d.x; y = m * p.y + d.y }
let (step_beside @ total) (e : edge) (p : corner) (d : corner) (m : {m : t | enough e d m}) :
    {u : unit | let q = step m p d in let v = beside e m q.x q.y in let w = beside e 1Z p.x p.y in v = m * w + bend e d && (0Z < v) === (0Z < w || (w = 0Z && 0Z < bend e d)) && (v < 0Z) === (w < 0Z || (w = 0Z && bend e d < 0Z))} =
  enough_def e d m; bend_def e d; beside_near e 1Z m p.x p.y d.x d.y; let _ : {u : unit | 1Z * m = m} = () in sign_near m (beside e 1Z p.x p.y) (bend e d)
let (west_and_east @ total) (e : edge) (p : corner) (d : {d : corner | d.y <> 0Z}) (m : {m : t | enough e d m}) :
    {u : unit | let q = step m p d in let n = m * m in let y = m * q.y in
      turn e n (m * q.x - 1Z) y - turn e n (m * q.x + 1Z) y = sign d.y * leaves e p d && not (on e n (m * q.x - 1Z) y) && not (on e n (m * q.x + 1Z) y)} =
  let q = step m p d in let n = m * m in let y = m * q.y in let h = high e in enough_def e d m; step_beside e p d m; let v = beside e m q.x q.y in
  beside_near e m m q.x q.y (-1Z) 0Z; beside_near e m m q.x q.y 1Z 0Z; sign_near m v h; sign_near m v (0Z - h);
  height_near m e.a.y p.y d.y; height_near m e.b.y p.y d.y; let _ : {u : unit | n * e.a.y = m * (m * e.a.y) && n * e.b.y = m * (m * e.b.y)} = () in
  height_near m (m * e.a.y) q.y 0Z; height_near m (m * e.b.y) q.y 0Z;
  turn_def e n (m * q.x - 1Z) y; turn_def e n (m * q.x + 1Z) y; on_def e n (m * q.x - 1Z) y; on_def e n (m * q.x + 1Z) y; leaves_def e p d; before_def d p e.a; before_def d p e.b; ()

(* {1 A level direction}  Between a point a little to the south and one a little to the north the turns change by the level edge that is there, and by the ends of edges
   that lie at this height further to the east. *)

let[@def] past (p : corner) (d : corner) (m : t) (c : corner) : bool = c.y = p.y && m * p.x + d.x < m * c.x
let[@def transparent] one_if (b : bool) : t = if b then 1Z else 0Z
let (at_the_end @ total) (e : edge) (m : {m : t | 0Z < m}) (x : t) (y : t) :
    {u : unit | (not (y = m * e.a.y) || beside e m x y = high e * (m * e.a.x - x)) && (not (y = m * e.b.y) || beside e m x y = high e * (m * e.b.x - x))} =
  beside_def e m x y; let v = wide e in let h = high e in
  (if y = m * e.a.y then (let _ : {u : unit | v * (y - m * e.a.y) = 0Z && h * (m * e.a.x - x) = 0Z - h * (x - m * e.a.x)} = () in ()) else ());
  if y = m * e.b.y then (let _ : {u : unit | y - m * e.a.y = m * h && v * (m * h) = h * (m * v) && m * e.b.x - x = m * v - (x - m * e.a.x)} = () in
    let _ : {u : unit | h * (m * v - (x - m * e.a.x)) = h * (m * v) - h * (x - m * e.a.x)} = () in ()) else ()
let (south_and_north @ total) (e : edge) (p : corner) (d : {d : corner | d.y = 0Z && d.x <> 0Z}) (m : {m : t | enough e d m}) :
    {u : unit | let q = step m p d in let n = m * m in let x = m * q.x in
      turn e n x (m * q.y + 1Z) - turn e n x (m * q.y - 1Z) = sign d.x * leaves e p d + one_if (past p d m e.a) - one_if (past p d m e.b)
      && not (on e n x (m * q.y + 1Z)) && not (on e n x (m * q.y - 1Z))} =
  let q = step m p d in let n = m * m in let x = m * q.x in let h = high e in let v = wide e in enough_def e d m; step_beside e p d m; bend_def e d; product h d.x; let w = beside e m q.x q.y in
  beside_near e m m q.x q.y 0Z 1Z; beside_near e m m q.x q.y 0Z (-1Z); sign_near m w v; sign_near m w (0Z - v);
  at_the_end e m q.x q.y; product h (m * e.a.x - q.x); product h (m * e.b.x - q.x); height_near m e.a.y p.y 0Z; height_near m e.b.y p.y 0Z; height_near m e.a.x p.x d.x; height_near m e.b.x p.x d.x;
  let _ : {u : unit | n * e.a.y = m * (m * e.a.y) && n * e.b.y = m * (m * e.b.y)} = () in
  height_near m (m * e.a.y) q.y 1Z; height_near m (m * e.b.y) q.y 1Z; height_near m (m * e.a.y) q.y (-1Z); height_near m (m * e.b.y) q.y (-1Z);
  let up = m * q.y + 1Z in let down = m * q.y - 1Z in turn_def e n x up; turn_def e n x down; on_def e n x up; on_def e n x down; past_def p d m e.a; past_def p d m e.b;
  leaves_def e p d; before_def d p e.a; before_def d p e.b; beside_def e 1Z p.x p.y;
  (if h = 0Z then (let _ : {u : unit | beside e 1Z p.x p.y = v * (p.y - e.a.y)} = () in product v (p.y - e.a.y)) else ())
