(* The code of what the questions share. *)
open Numbers
open Common_spec

let (up_of @ total) (n : int) (d : int) : {u : int | u = up n d} = ghost_ (up_def n d); if n <= 0 || d <= 0 || 1_000_000_000_000 < n || 1_000_000_000_000 < d then 0 else Rounding.divide Rounding.Down (n + d - 1) d

let rec (all_in_of @ total) (s : string) (least : int) (most : int) (i : int) (stop : int) : {t : bool | t = all_in (View.contents s) least most i stop} =
  ghost_ (all_in_def (View.contents s) least most i stop);
  if 0 <= i && i < stop then begin let v = num_of s i in if least <= v && v <= most then all_in_of s least most (i + 1) stop else false end else true
[@@decreases let i : int = i in let stop : int = stop in if 0 <= i && i < stop then stop - i else 0]

(* The number at a place of a range that was looked at. *)
let rec (in_range @ total) (b : bytes) (least : int) (most : int) (i : {i : int | 0 <= i}) (stop : {n : int | all_in b least most i n}) (k : {k : int | i <= k && k < stop}) :
    {u : unit | least <= num b k && num b k <= most} =
  all_in_def b least most i stop; if k = i then () else in_range b least most (i + 1) stop k
[@@decreases let i : int = i in let k : int = k in k - i]
