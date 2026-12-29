(* Products and their signs, and points of an edge. A point of an edge is given by [k] and [n], with 0 <= k <= n and 0 < n: it lies k / n of the way from its
   first end to its second, so n times its x is n a.x + k (b.x - a.x), a whole number. *)
open Bigint
open Outline_spec

type above_0 = {n : t | 0Z < n}
let[@def transparent] on_way (k : t) (n : t) : bool = 0Z <= k && k <= n && 0Z < n
let[@def transparent] x_at (e : edge) (k : t) (n : t) : t = n * e.a.x + k * (e.b.x - e.a.x)
let[@def transparent] y_at (e : edge) (k : t) (n : t) : t = n * e.a.y + k * (e.b.y - e.a.y)

(* {1 Signs} *)

let (product @ total) (p : t) (q : t) : {u : unit | ((0Z < p && 0Z < q) || (p < 0Z && q < 0Z)) === (0Z < p * q) && (p = 0Z || q = 0Z) === (p * q = 0Z)} = ()
let (scaled @ total) (n : above_0) (p : t) (q : t) : {u : unit | (p < q) === (n * p < n * q) && (p <= q) === (n * p <= n * q)} = product n (q - p); let _ : {u : unit | n * (q - p) = n * q - n * p} = () in ()
