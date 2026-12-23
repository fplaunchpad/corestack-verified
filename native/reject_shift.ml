(* Negative control. Same width and 10 m resolution, origins 1 m apart. *)
let (same_grid @ total) (w : {x : int | x = 6}) (origin : {x : int | x = 500000})
    (scale : {x : int | x = 10}) (v : {x : int | x = 6})
    (other : {x : int | x = 500001}) (step : {x : int | x = 10}) :
    {ok : bool | not ok || (w = v && origin = other && scale = step)} =
  w = v && scale = step
