(* Reads one day too early. *)
let slide (rain : float iarray) (d : {d : int | 5 <= d && d < Iarray.length rain}) (total : float) : float =
  total +. Iarray.Refined.get rain d -. Iarray.Refined.get rain (d - 6)
