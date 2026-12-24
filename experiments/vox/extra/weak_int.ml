open Spec
open Fresh
(* The contract says only that the total is not negative. *)
let slide (rain : rain) (d : {d : int | 5 <= d && d < Iarray.length rain})
    (total : {t : int | 0 <= t}) : {t : int | 0 <= t} =
  total + get rain d - get rain (d - 5)
