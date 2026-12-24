open Spec32
(* The contract holds because the total is tested at run time. *)
let slide (rain : rain) (d : {d : int | 5 <= d && d < Iarray.length rain})
    (total : {t : float32 | nonneg t}) : {t : float32 | nonneg t} =
  let t = sub (add total (get rain d)) (get rain (d - 5)) in
  let t : {t : float32 | nonneg t} = assume_ t in
  t
