(* Rain without an upper limit. *)
let sum (a : {r : int | 0 <= r}) (b : {r : int | 0 <= r}) : {t : int | 0 <= t} = a + b
