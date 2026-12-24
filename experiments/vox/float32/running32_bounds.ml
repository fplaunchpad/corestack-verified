open Spec32
(* Bounds only. *)
let slide (rain : rain) (d : {d : int | 5 <= d && d < Iarray.length rain})
    (total : float32) : float32 =
  sub (add total (get rain d)) (get rain (d - 5))
