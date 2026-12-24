(* Trusted: these primitives are total. Vox gives them no meaning. *)
external add : float32 -> float32 -> float32 @@ total = "%addfloat32"
external sub : float32 -> float32 -> float32 @@ total = "%subfloat32"
external le : float32 -> float32 -> bool @@ total = "%lessequal"
external of_int : int -> float32 @@ total = "%float32ofint"

(* Rain in millimetres. *)
let[@def] nonneg (x : float32) = le (of_int 0) x

(* Trusted: the rounded sum of two nonnegative numbers is nonnegative. *)
external add_nonneg : (a : float32) -> (b : float32) ->
  {u : unit | not (nonneg a && nonneg b) || nonneg (add a b)} @@ total
  = "trusted_add_nonneg"

type rain = {x : float32 | nonneg x} iarray

let[@def] at (rain : rain) (i : int) =
  if 0 <= i && i < Iarray.length rain then
    let j : {i : int | 0 <= i && i < Iarray.length rain} = i in
    let v : float32 = Iarray.Refined.get rain j in
    v
  else of_int 0

let (get @ total) (rain : rain) (i : {i : int | 0 <= i && i < Iarray.length rain}) :
    {v : float32 | v === at rain i && nonneg v} =
  let v = Iarray.Refined.get rain i in
  ghost_ (at_def rain i);
  v

(* The rounded sum, oldest day first, of the five days before day [d]. *)
let[@def] five (rain : rain) (d : int) =
  add (add (add (add (at rain (d - 5)) (at rain (d - 4)))
    (at rain (d - 3))) (at rain (d - 2))) (at rain (d - 1))

type wetness = Dry | Average | Wet
let[@def] wetness (p5 : float32) =
  if le p5 (of_int 35) then Dry
  else if le (add p5 p5) (of_int 105) then Average else Wet

let[@def] rec classes (rain : rain) (d : int) =
  if 0 <= d && d < Iarray.length rain then
    wetness (five rain d) :: classes rain (d + 1)
  else []
[@@decreases
  let d : int = d in
  if 0 <= d && d < Iarray.length rain then Iarray.length rain - d else 0]
