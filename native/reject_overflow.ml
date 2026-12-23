(* Negative control. The sum can wrap before the comparison. *)
let (tile_end @ total) (width : {w : int | w > 0})
    (start : {s : int | 0 <= s && s < width})
    (size : {n : int | n > 0})
    : {e : int | start < e && e <= width} =
  if start + size <= width then start + size else width
