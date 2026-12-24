open Spec32
external to_float : float32 -> float = "%floatoffloat32"
let mm = [| 0.; 0.; 0.; 0.; 0.; 0.3; 0.1; 0.; 0.; 0.; 0.; 0.; 100.; 0. |]
external of_float : float -> float32 = "%float32offloat"
let day x : {x : float32 | nonneg x} = let v = of_float x in assume_ v
let rain : rain = Iarray.init (Array.length mm)
  (fun (i : int) : {x : float32 | nonneg x} -> day mm.(i))
let window d =
  let d : {d : int | 5 <= d && d <= Iarray.length rain} = assume_ d in
  Fresh32.window rain d
let () =
  let first = window 5 in
  let total = ref (first : float32) in
  let checked = ref true in
  for i = 5 to Array.length mm - 2 do
    let d : {d : int | 5 <= d && d < Iarray.length rain} = assume_ i in
    (if !checked then
      try
        let t = !total in
        let t : {t : float32 | nonneg t} = assume_ t in
        ignore (Running32_checked.slide rain d t)
      with Assert_failure _ ->
        checked := false; Printf.printf "day %d: run-time check fails\n" (i + 1));
    total := Running32_bounds.slide rain d !total;
    Printf.printf "day %d: rain %g running %g fresh %g\n" (i + 1) mm.(i + 1)
      (to_float !total) (to_float (window (i + 1)))
  done
