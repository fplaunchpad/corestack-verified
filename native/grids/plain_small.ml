(* The second statement of sections 5, 11 and 12. *)
open Bigint
open Plain
type square_of_tangent = Small_spec.tangent

(* {1 Section 5}  Of the two areas a e - b d and b d - a e the one that is above 0. *)

let[@def] turned_area (a : t) (b : t) (d : t) (e : t) : t = if b * d < a * e then a * e - b * d else b * d - a * e
let[@def] pixel_said (a : t) (b : t) (d : t) (e : t) : t list = [ rounded (turned_area a b d e) 100_000_000_000_000Z ]
let[@def] far_out (v : t) : bool = out (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z
let[@def] pixel_reasons (a : t) (b : t) (d : t) (e : t) : reason list = [ { given_out = [ 50Z ]; holds_ = far_out a || far_out b || far_out d || far_out e }; { given_out = [ 51Z ]; holds_ = a * e = b * d } ]

(* {1 Section 11} *)

let[@def] dry_said (c : t option) : t list = maybe_said (match c with None -> None | Some c -> Some (rounded (c * 7_500Z) (17_500Z - c)))
let[@def] dry_reasons (c : t option) : reason list = [ { given_out = [ 110Z ]; holds_ = maybe_out 0Z c 10_000Z } ]

(* {1 Section 12}  The number is put together from powers of two: each is added when what comes out is still small enough. *)

let[@def] small_enough (x : square_of_tangent) (d : t) : bool = let v = 2Z * d - 1Z in v * v * x.Small_spec.under <= 4_000_000_000_000Z * x.Small_spec.over_
let[@def] rec put_together (x : square_of_tangent) (power : t) (d : t) : t =
  if power <= 0Z then d else put_together x (power / 2Z) (if small_enough x (d + power) then d + power else d)
[@@decreases if power <= 0Z then 0Z else power]
let[@def] slope_said (x : square_of_tangent option) : t list = maybe_said (match x with None -> None | Some x -> Some (put_together x 8_589_934_592Z 0Z))
(* The largest number from [k] down that divides both, 1 when there is no other. *)
let[@def] divides_both (k : t) (a : t) (b : t) : bool = a mod k = 0Z && b mod k = 0Z
let[@def] rec largest_common (a : t) (b : t) (k : t) : t = if k <= 1Z then 1Z else if divides_both k a b then k else largest_common a b (k - 1Z)
[@@decreases if k <= 1Z then 0Z else k]
let[@def] slope_out (x : square_of_tangent) : bool =
  let a = x.Small_spec.over_ in let b = x.Small_spec.under in a < 0Z || 242_000_000Z * b < a || 16_000_000_000_000_000_000_000_000Z < b / largest_common a b b
let[@def] slope_reasons (x : square_of_tangent option) : reason list = [ { given_out = [ 120Z ]; holds_ = (match x with None -> false | Some x -> slope_out x) } ]
