(* About 1 / √n for the first guess of the value of a gap. Nothing is proved about these numbers but that they are made: a bad guess costs time only. *)

let[@def] over (s : int) (r : int) : int = if r = 0 then 0 else Int.Refined.div s r
(* A power of two whose square is at least [n], when [fuel] is enough. *)
let[@def] rec power (n : int) (p : int) (fuel : int) : int = if fuel <= 0 || n <= p * p then p else power n (2 * p) (fuel - 1)
[@@decreases let fuel : int = fuel in if fuel <= 0 then 0 else fuel]
(* Closer to the root of [s], by the rule of Newton. *)
let[@def] rec closer (s : int) (r : int) (fuel : int) : int = if fuel <= 0 then r else closer s (over (r + over s r) 2) (fuel - 1)
[@@decreases let fuel : int = fuel in if fuel <= 0 then 0 else fuel]
(* 2 10^9 / √n, with machine numbers. *)
let[@def] small_weight (n : int) : int = closer (over 4_000_000_000_000_000_000 n) (over 2_000_000_000 (power n 1 40)) 5
(* The same with more digits, for large values: 10^20 / √n. *)
let[@def] rec long_closer (s : Bigint.t) (r : Bigint.t) (fuel : int) : Bigint.t = if fuel <= 0 then r else long_closer s (Bigint.div (Bigint.add r (Bigint.div s r)) 2Z) (fuel - 1)
[@@decreases let fuel : int = fuel in if fuel <= 0 then 0 else fuel]
let[@def] weight (long : bool) (n : Bigint.t) : Bigint.t =
  match Bigint.to_int_opt n with
  | None -> 0Z
  | Some m ->
    let w = Bigint.of_int (small_weight m) in
    if long then long_closer (Bigint.div 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z n) (Bigint.mul 50_000_000_000Z w) 2 else w
