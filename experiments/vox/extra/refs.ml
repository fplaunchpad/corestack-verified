open Spec
open Running
(* A total held in a mutable variable. *)
let last (rain : rain) (d : {d : int | 5 <= d && d < Iarray.length rain}) =
  let total = ref (Fresh.window rain d : int) in
  for i = d to Iarray.length rain - 1 do
    total := slide rain i !total
  done;
  !total
