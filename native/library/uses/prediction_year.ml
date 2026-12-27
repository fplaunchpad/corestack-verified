(* Entry 251, crop-prediction-year-assignment: the year from 1 July that has the most of an
   interval, the earlier one for a tie, and -1 for no interval. Times are in seconds since 1970,
   for the years 1970 to 2098. *)

(* 1 July of the year 1970 + y. 1972 is the first leap year, and 2000 is one. *)
let[@def] july (y : int) = (y * 365 + (if 0 <= y then Int.Refined.div (y + 2) 4 else 0) + 181) * 86_400

(* How much of the interval from [s] to [e] lies in year [y]. Not more than 0 when nothing does. *)
let[@def] overlap : int -> (int -> (int -> int) @ total) @ total = fun s e y ->
  let a : int = july y in
  let b : int = july (y + 1) in
  (if e < b then e else b) - (if s < a then a else s)

let[@def] no_key (y : int) = 0
let rule : Best.rule = { Best.largest = true; tie = Best.First; range = { Values.low = 1; high = 4_611_686_018_427_387_903 } }

let[@def] year (s : int) (e : int) =
  if e <= s then -1
  else
    let y : int = Best.best rule ((overlap s) e) no_key 129 in
    if y < 0 then -1 else 1970 + y

let (year_of @ total) (s : int) (e : int) : {y : int | y = year s e} =
  ghost_ (year_def s e);
  if e <= s then -1
  else
    let score = (overlap s) e in
    let y = Best.best_of rule score no_key 129 in
    if y < 0 then -1 else 1970 + y
