(* What the questions share: rounding, days, and what is written. Definition. *)
open Numbers

(* The smallest whole number that is at least n / d, for n from 0 on. *)
let[@def] up (n : int) (d : int) = if n <= 0 || d <= 0 || 1_000_000_000_000 < n || 1_000_000_000_000 < d then 0 else Rounding.divide Rounding.Down (n + d - 1) d

let[@def] smaller (a : int) (b : int) = if a < b then a else b
let[@def] larger (a : int) (b : int) = if a < b then b else a

(* All numbers of the file from place [i] up to and without [stop] are from [least] to [most]. *)
let[@def] rec all_in (b : bytes) (least : int) (most : int) (i : int) (stop : int) =
  if 0 <= i && i < stop then least <= num b i && num b i <= most && all_in b least most (i + 1) stop else true
[@@decreases let i : int = i in let stop : int = stop in if 0 <= i && i < stop then stop - i else 0]

let[@def] flag (v : int) = v = 0 || v = 1

(* 366 days or 365. *)
let[@def] leap (year : int) = Int.Refined.rem year 4 = 0 && (Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)
let[@def] days_in (year : int) = if leap year then 366 else 365

(* A part of the rain grid lies on the grid, and has 1 to 1,000 rows and columns. *)
let[@def] on_grid (row : int) (col : int) (down : int) (across : int) =
  0 <= row && 0 <= col && 1 <= down && down <= 1_000 && 1 <= across && across <= 1_000 && row <= 4_000 - down && col <= 7_200 - across

(* {1 What is written}  A line has a refusal with its reason, whole numbers, or a mark for a cell without an answer. *)
type line = Refused of int | Numbers of Bigint.t list | Nothing
