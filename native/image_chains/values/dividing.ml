(* The rounding of a fraction whose numbers are very long, as the exact mean of 10,000 images has them. The division of Bigint takes a time that grows with the square of
   their length. Here the time grows with their length and with that of the answer: the number below is doubled until it is too large, and each step back adds one digit. *)
open Bigint

(* How far [y] is doubled ends when it is above [x]. *)
let rec (divided @ total) (x : {x : t | 0Z <= x}) (y : {y : t | 0Z < y}) : {r : t | 0Z <= r && r * y <= x && x < r * y + y} =
  if x < y then 0Z else let r = 2Z * divided x (2Z * y) in if r * y + y <= x then r + 1Z else r
[@@decreases if x < y then 0Z else x - y + 1Z]
let (one_quotient @ total) (x : t) (y : {y : t | 0Z < y}) (r : {r : t | r * y <= x && x < r * y + y}) : {u : unit | r = x / y} =
  let q = x / y in let _ : {u : unit | q * y <= x && x < q * y + y} = () in
  if q < r then (let _ : {u : unit | r * y = q * y + (r - q) * y && y <= (r - q) * y} = () in ()) else if r < q then (let _ : {u : unit | q * y = r * y + (q - r) * y && y <= (q - r) * y} = () in ()) else ()
let (quotient @ total) (x : t) (y : {y : t | 0Z < y}) : {r : t | r = x / y} =
  if 0Z <= x then (let r = divided x y in ghost_ (one_quotient x y r); r)
  else begin let r = divided (y - 1Z - x) y in let s = 0Z - r in ghost_ (let _ : {u : unit | s * y = 0Z - r * y} = () in one_quotient x y s); s end
let (rounded @ total) (v : Frac_spec.frac) (s : Frac_spec.scale) : {r : t | r = Frac_spec.rounded v s} =
  ghost_ (Frac_spec.rounded_def v s); let p = v.Frac_spec.top * s.Frac_spec.a in let q = v.Frac_spec.low * s.Frac_spec.b in ghost_ (Cell_spec.nearest_def p q); if 0Z < q then quotient (2Z * p + q) (2Z * q) else Cell_spec.nearest p q
