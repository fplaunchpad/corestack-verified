(* The way in for a caller that is not trusted. *)
open Zone

let value (raw : int iarray) (i : int) : int =
  if 0 <= i && i < Iarray.length raw then Iarray.Refined.get raw i else failwith "too short"

(* [raw] holds the rows one after the other, each of [width] values from the land
   cover map, or -1 outside the watershed. [ground] holds the area of a pixel of
   each row. *)
let zone (raw : int iarray) (width : int) (ground : int iarray) : rows =
  let n = Iarray.length ground in
  if width < 1 || width > 40_000 then failwith "width";
  if n > 40_000 || Iarray.length raw <> n * width then failwith "shape";
  Input.rows n (fun r -> Input.row width (fun i -> let v = value raw (r * width + i) in if v < -1 then failwith "value" else v >= 0) (fun i -> value raw (r * width + i)))

let areas (raw : int iarray) (width : int) (ground : int iarray) : int list =
  let z = zone raw width ground in
  let a = Input.areas (Iarray.length ground) (fun r -> value ground r) in
  if Iarray.length a <> Iarray.length z then failwith "shape" else
  let #{ Kernel.a = c1; b = c2; c = c3 } = Kernel.totals z a 1 2 3 in
  let #{ Kernel.a = c4; b = c5; c = c6 } = Kernel.totals z a 4 5 6 in
  let #{ Kernel.a = c7; b = c8; c = c9 } = Kernel.totals z a 7 8 9 in
  let #{ Kernel.a = c10; b = c11; c = c12 } = Kernel.totals z a 10 11 12 in
  let #{ Kernel.a = c13; b = c14; c = _ } = Kernel.totals z a 13 14 0 in
  [c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14]
