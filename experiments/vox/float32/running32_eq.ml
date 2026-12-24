open Spec32
let slide (rain : rain) (d : {d : int | 5 <= d && d < Iarray.length rain})
    (total : {t : float32 | t === five rain d}) : {t : float32 | t === five rain (d + 1)} =
  ghost_ (five_def rain d; five_def rain (d + 1));
  sub (add total (get rain d)) (get rain (d - 5))
