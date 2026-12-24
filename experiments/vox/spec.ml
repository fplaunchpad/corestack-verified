(* Rain in hundredths of a millimetre, one value a day. *)
type rain = {r : int | 0 <= r && r <= 1_000_000} iarray

(* Specification. *)
let[@def] at (rain : rain) (i : int) =
  if 0 <= i && i < Iarray.length rain then
    let j : {i : int | 0 <= i && i < Iarray.length rain} = i in
    let v : int = Iarray.Refined.get rain j in
    v
  else 0

let (at_range @ total) (rain : rain) (i : int) :
    {u : unit | 0 <= at rain i && at rain i <= 1_000_000} =
  at_def rain i;
  if 0 <= i && i < Iarray.length rain then
    let j : {i : int | 0 <= i && i < Iarray.length rain} = i in
    let v = Iarray.Refined.get rain j in
    let _ : {w : int | 0 <= w && w <= 1_000_000} = v in
    ()
  else ()

(* The rain of the five days before day [d]. *)
let[@def] five (rain : rain) (d : int) =
  at rain (d - 5) + at rain (d - 4) + at rain (d - 3)
  + at rain (d - 2) + at rain (d - 1)

let (five_range @ total) (rain : rain) (d : int) :
    {u : unit | 0 <= five rain d && five rain d <= 5_000_000} =
  five_def rain d;
  at_range rain (d - 5); at_range rain (d - 4); at_range rain (d - 3);
  at_range rain (d - 2); at_range rain (d - 1);
  ()

type wetness = Dry | Average | Wet

(* Limits of 35 mm and 52.5 mm. *)
let[@def] wetness (p5 : int) =
  if p5 <= 3500 then Dry else if p5 <= 5250 then Average else Wet

(* The class of every day from [d] to the end of the series. *)
let[@def] rec classes (rain : rain) (d : int) =
  if 0 <= d && d < Iarray.length rain then
    wetness (five rain d) :: classes rain (d + 1)
  else []
[@@decreases
  let d : int = d in
  if 0 <= d && d < Iarray.length rain then Iarray.length rain - d else 0]
