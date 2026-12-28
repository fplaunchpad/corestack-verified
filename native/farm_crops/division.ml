(* Division in numbers of the machine where they are large enough, as the division of numbers without a bound is slow. *)
type divisor = {d : int | 0 < d}
let (by @ total) (v : Bigint.t) (d : divisor) : {r : Bigint.t | Bigint.equal r (Bigint.div v (Bigint.of_int d))} =
  match Bigint.to_int_opt v with Some n when 0 <= n -> Bigint.of_int (Int.Refined.div n d) | _ -> Bigint.div v (Bigint.of_int d)
let (rest_by @ total) (v : Bigint.t) (d : divisor) : {r : Bigint.t | Bigint.equal r (Bigint.modulo v (Bigint.of_int d))} =
  match Bigint.to_int_opt v with Some n when 0 <= n -> Bigint.of_int (Int.Refined.rem n d) | _ -> Bigint.modulo v (Bigint.of_int d)
