(* Partial function, no claim about the value: only the bounds are checked. *)
let slide (rain : float iarray) (d : {d : int | 5 <= d && d < Iarray.length rain}) (total : float) : float =
  total +. Iarray.Refined.get rain d -. Iarray.Refined.get rain (d - 5)
