(* What other programs call. Every value is checked when the program runs. *)
open Balance_spec

type answer = { accepted : bool; periods : period list }

let refused = { accepted = false; periods = [] }

(* Every value from [i] on is missing or from 0 to [most]. *)
let rec (fine @ total) (s : int iarray) (most : int) (i : {i : int | 0 <= i}) : bool =
  if i < Iarray.length s then
    let v : int = Iarray.Refined.get s i in
    -1 <= v && v <= most && fine s most (i + 1)
  else true
[@@decreases let i : int = i in if i < Iarray.length s then Iarray.length s - i else 0]

let rec (length @ total) (ps : period list) (m : int) : int =
  match ps with [] -> m | _ :: rest -> length rest (m + 1)

(* [rain] and [runoff] have a value for each day, [et] one for each period of
   [len] days, with one more for the days that are left at the end. [start] is the
   storage before day 0. *)
let run (rain : int iarray) (runoff : int iarray) (et : int iarray) (len : int) (start : int) : answer =
  let n = Iarray.length rain in
  if n <= 40_000 && Iarray.length runoff = n && 1 <= len && len <= 40_000
    && -1_000_000_000_000_000 <= start && start <= 1_000_000_000_000_000
    && fine rain 10_000_000 0 && fine runoff 10_000_000 0 && fine et 1_000_000_000 0
  then
    let ps = Balance_kernel.run rain runoff et n len 0 0 true start in
    if length ps 0 = Iarray.length et then { accepted = true; periods = ps } else refused
  else refused
