(* A guess of the distance in whole metres for the square of the straight line, in numbers of the machine. Nothing is known of it, and nearest_spec.ml
   tests it. It is good up to some 1,000 km: with [u] half the straight line, the angle is 2 arcsin u, and
   arcsin u = u + u^3 / 6 + 3 u^5 / 40 + 15 u^7 / 336 + 105 u^9 / 3456. *)

(* The square root of [v], rounded down, from the binary digit [b] on. *)
let[@def] rec root (v : int) (r : int) (b : int) : int = if b <= 0 then r else root v (if (r + b) * (r + b) <= v then r + b else r) (Int.Refined.div b 2)
[@@decreases let b : int = b in if 0 < b then b else 0]
let[@def] small (v : Bigint.t) : int = match Bigint.to_int_opt v with Some n -> n | None -> 0
(* The straight line in units of 10^-9, for its square in units of 10^-72. *)
let[@def] line (g : Bigint.t) : int = root (small (Bigint.div g 1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z)) 0 1_073_741_824
let[@def] arc (u : int) : int =
  let one = 1_000_000_000 in let ( / ) (a : int) (b : {b : int | 0 < b}) = Int.Refined.div a b in
  let s = u * u / one in let a = u * s / one in let b = a * s / one in let c = b * s / one in let d = c * s / one in
  u + a / 6 + 3 * b / 40 + 15 * c / 336 + 105 * d / 3_456
(* Twice the radius is 12,742,017.6 m. *)
let[@def] metres (g : Bigint.t) : Bigint.t = Bigint.of_int (Int.Refined.div (arc (Int.Refined.div (line g + 1) 2) * 127_420_176 + 5_000_000_000) 10_000_000_000)
