(* The score without a root: a whole number is reached exactly when it is at most the one that the code finds. *)
open Bigint
open Asked_spec
open Rain_spec
open Plain_rain

let (squares_grow @ total) (p : t) (q : t) : {u : unit | not (0Z <= p && p <= q) || p * p <= q * q} = if 0Z <= p && p <= q then begin let _ : {u : unit | 0Z <= p * (q - p)} = () in let _ : {u : unit | 0Z <= q * (q - p)} = () in () end else ()
let (square_up @ total) (p : t) : {u : unit | 0Z <= p * p && (p = 0Z || 1Z <= p * p)} = if 0Z < p then squares_grow 1Z p else squares_grow 1Z (0Z - p)
let (product_up @ total) (p : {p : t | 0Z < p}) (q : {q : t | 0Z < q}) : {u : unit | 0Z < p * q} = ()
let (scaled_order @ total) (p : t) (q : t) (y : {y : t | 0Z < y}) : {u : unit | (p <= q) === (p * y <= q * y)} = if p <= q then (let _ : {u : unit | 0Z <= (q - p) * y} = () in ()) else (let _ : {u : unit | 0Z < (p - q) * y} = () in ())

let (down_is @ total) (s : {s : t | 0Z <= s}) : {u : unit | let f = root_down s in 0Z <= f && f * f <= s && s < (f + 1Z) * (f + 1Z)} =
  root_down_def s; let _ : {u : unit | s + 1Z <= (s + 2Z) * (s + 2Z)} = () in Value_laws.root_is (s + 1Z) (-1Z) (s + 2Z)
let (up_is @ total) (s : {s : t | 0Z <= s}) : {u : unit | let c = root_up s in 0Z <= c && s <= c * c && (c = 0Z || (c - 1Z) * (c - 1Z) < s)} =
  root_up_def s; let _ : {u : unit | s <= (s + 1Z) * (s + 1Z)} = () in Value_laws.root_is s (-1Z) (s + 1Z)

(* 4 a^2 d^2 v y, whose root is z a / b times 2 b y, and that root as a whole number: from 0 on rounded down, and below 0 away from 0. *)
let[@def] under (s : scale) (v : t) (d : t) (y : t) : t = 4Z * (s.a * s.a) * (d * d) * v * y
let[@def] foot (s : scale) (v : t) (d : t) (y : t) : t = if 0Z <= d then root_down (under s v d y) else 0Z - root_up (under s v d y)
let (under_up @ total) (s : {s : scale | 1Z <= s.a}) (v : {v : t | 1Z <= v}) (d : t) (y : {y : t | 0Z < y}) : {u : unit | 0Z <= under s v d y && (d = 0Z || 0Z < under s v d y)} =
  under_def s v d y; square_up s.a; square_up d;
  if d = 0Z then () else begin product_up (4Z * (s.a * s.a)) (d * d); product_up (4Z * (s.a * s.a) * (d * d)) v; product_up (4Z * (s.a * s.a) * (d * d) * v) y end
let (square_of_product @ total) (e : t) (y : t) : {u : unit | e * e * y * y = (e * y) * (e * y) && (0Z - e * y) * (0Z - e * y) = (e * y) * (e * y)} = ()
let (reach_is @ total) (s : {s : scale | 1Z <= s.a && 1Z <= s.b}) (v : {v : t | 1Z <= v}) (d : t) (y : {y : t | 0Z < y}) (k : t) : {u : unit | reaches s v d y k === ((2Z * k - 1Z) * s.b * y <= foot s v d y)} =
  let e = (2Z * k - 1Z) * s.b in let g = 4Z * (s.a * s.a) * (d * d) * v in let u = under s v d y in
  reaches_def s v d y k; foot_def s v d y; under_def s v d y; under_up s v d y; square_of_product e y; scaled_order (e * e * y) g y; scaled_order g (e * e * y) y; scaled_order e 0Z y; scaled_order 0Z e y;
  if 0Z <= d then begin
    down_is u; let f = root_down u in if 0Z < e then (if e * y <= f then squares_grow (e * y) f else squares_grow (f + 1Z) (e * y)) else () end
  else begin
    up_is u; let c = root_up u in square_up c; if 0Z < e then () else (let w = 0Z - e * y in if c <= w then squares_grow c w else squares_grow w (c - 1Z)) end
let (floor_is @ total) (m : t) (n : {n : t | 0Z < n}) : {u : unit | (m / n) * n <= m && m < (m / n + 1Z) * n} = ()
let (halves @ total) (k : t) (g : t) (f : t) : {u : unit | ((2Z * k - 1Z) * g <= f) === (k * (2Z * g) <= f + g)} = ()
let (same_product @ total) (k : t) (b : t) (y : t) : {u : unit | (2Z * k - 1Z) * b * y = (2Z * k - 1Z) * (b * y)} = ()
let (score_right @ total) (s : {s : scale | 1Z <= s.a && 1Z <= s.b}) (v : {v : t | 1Z <= v}) (d : t) (y : {y : t | 0Z < y}) : {u : unit | is_score s v d y (score s v d y)} =
  let k = score s v d y in let g = s.b * y in let f = foot s v d y in product_up s.b y;
  score_def s v d y; foot_def s v d y; under_def s v d y; is_score_def s v d y k; reach_is s v d y k; reach_is s v d y (k + 1Z);
  floor_is (f + g) (2Z * g); halves k g f; halves (k + 1Z) g f; same_product k s.b y; same_product (k + 1Z) s.b y
(* Below a number that is reached each one is. *)
let (reach_falls @ total) (s : {s : scale | 1Z <= s.a && 1Z <= s.b}) (v : {v : t | 1Z <= v}) (d : t) (y : {y : t | 0Z < y}) (k : t) (l : {l : t | k <= l && reaches s v d y l}) : {u : unit | reaches s v d y k} =
  reach_is s v d y k; reach_is s v d y l; product_up s.b y; scaled_order (2Z * k - 1Z) (2Z * l - 1Z) (s.b * y); same_product k s.b y; same_product l s.b y
let (score_one @ total) (s : {s : scale | 1Z <= s.a && 1Z <= s.b}) (v : {v : t | 1Z <= v}) (d : t) (y : {y : t | 0Z < y}) (k : {k : t | is_score s v d y k}) (l : {l : t | is_score s v d y l}) : {u : unit | k = l} =
  is_score_def s v d y k; is_score_def s v d y l; if k < l then reach_falls s v d y (k + 1Z) l else if l < k then reach_falls s v d y (l + 1Z) k else ()
