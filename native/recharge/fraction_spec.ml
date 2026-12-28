(* Exact fractions and rounding. Definition. *)
open Bigint

type above = {n : t | 0Z < n}
(* n / d *)
type fraction = { n : t; d : above }

let[@def] times (a : above) (b : above) : above = a * b
let[@def] plus (a : fraction) (b : fraction) : fraction = let e : t = a.d in let g : t = b.d in { n = a.n * g + b.n * e; d = times a.d b.d }
let[@def] minus (a : fraction) (b : fraction) : fraction = let e : t = a.d in let g : t = b.d in { n = a.n * g - b.n * e; d = times a.d b.d }
let[@def] less (a : fraction) (b : fraction) : bool = let e : t = a.d in let g : t = b.d in a.n * g < b.n * e
let[@def] middle (a : fraction) (b : fraction) : fraction = let e : t = a.d in let g : t = b.d in { n = a.n * g + b.n * e; d = times 2Z (times a.d b.d) }
let[@def] whole (n : t) : fraction = { n; d = 1Z }
let[@def] scaled (k : t) (a : fraction) : fraction = { n = k * a.n; d = a.d }
let[@def] over (a : fraction) (k : above) : fraction = { n = a.n; d = times a.d k }

(* The largest whole number that is at most n / d + 1/2. *)
let[@def] nearest (a : fraction) : t = let d : t = a.d in (2Z * a.n + d) / (2Z * d)
