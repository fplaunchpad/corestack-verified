open Spec

let (get @ total) (rain : rain) (i : {i : int | 0 <= i && i < Iarray.length rain}) :
    {v : int | v = at rain i && 0 <= v && v <= 1_000_000} =
  let v = Iarray.Refined.get rain i in
  ghost_ (at_def rain i);
  v

(* The rain of the five days before [d], added afresh. *)
let (window @ total) (rain : rain) (d : {d : int | 5 <= d && d <= Iarray.length rain}) :
    {t : int | t = five rain d && 0 <= t && t <= 5_000_000} =
  let a = get rain (d - 5) in
  let b = get rain (d - 4) in
  let c = get rain (d - 3) in
  let e = get rain (d - 2) in
  let f = get rain (d - 1) in
  ghost_ (five_def rain d);
  a + b + c + e + f

let (classify @ total) (p5 : {t : int | 0 <= t}) : {w : wetness | w === wetness p5} =
  ghost_ (wetness_def p5);
  if p5 <= 3500 then Dry else if p5 <= 5250 then Average else Wet

let rec (run @ total) (rain : rain) (d : {d : int | 5 <= d && d <= Iarray.length rain}) :
    {r : wetness list | r === classes rain d} =
  ghost_ (classes_def rain d);
  if d = Iarray.length rain then []
  else
    let w = classify (window rain d) in
    let rest = run rain (d + 1) in
    w :: rest
[@@decreases let d : int = d in Iarray.length rain - d]
