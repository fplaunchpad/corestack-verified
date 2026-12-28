(* The square of a number and of the number with the other sign, in the numbers of the machine. *)
let (same @ total) (x : {x : int | -2_000 <= x && x <= 2_000}) : {u : unit | x * x = (- x) * (- x)} =
  let z = x land 1 in if z = 2 then () else ()
