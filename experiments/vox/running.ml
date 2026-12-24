open Spec
open Fresh

(* Moves the total from the days before [d] to the days before [d + 1]. *)
let (slide @ total) (rain : rain)
    (d : {d : int | 5 <= d && d < Iarray.length rain})
    (total : {t : int | t = five rain d}) :
    {t : int | t = five rain (d + 1) && 0 <= t && t <= 5_000_000} =
  let next = get rain d in
  let oldest = get rain (d - 5) in
  ghost_ (five_def rain d; five_def rain (d + 1); five_range rain (d + 1));
  total + next - oldest

let rec (loop @ total) (rain : rain)
    (d : {d : int | 5 <= d && d <= Iarray.length rain})
    (total : {t : int | t = five rain d && 0 <= t}) :
    {r : wetness list | r === classes rain d} =
  ghost_ (classes_def rain d);
  if d = Iarray.length rain then []
  else
    let w = classify total in
    let rest = loop rain (d + 1) (slide rain d total) in
    w :: rest
[@@decreases let d : int = d in Iarray.length rain - d]

let (run @ total) (rain : rain) (d : {d : int | 5 <= d && d <= Iarray.length rain}) :
    {r : wetness list | r === classes rain d} =
  loop rain d (window rain d)
