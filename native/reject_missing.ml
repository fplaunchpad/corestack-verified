(* Negative control. Counting a missing observation as three crops. *)
let (weight @ total) (code : {x : int | x = 255}) :
    {w : int | w = 0} =
  if code = 255 then 3 else 0
