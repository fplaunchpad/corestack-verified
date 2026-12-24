open Spec32
let slide (rain : rain) (d : {d : int | 5 <= d && d < Iarray.length rain})
    (total : {t : float32 | nonneg t}) : {t : float32 | nonneg t} =
  let next = get rain d in
  let oldest = get rain (d - 5) in
  ghost_ (add_nonneg total next);
  sub (add total next) oldest
