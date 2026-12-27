(* Facts about the dates and the sums of [Join_spec]. *)
open Join_spec

type year = {j : int | 0 <= j && j <= 80}

(* Seasons follow each other without a gap. *)
let (order @ total) (j : year) :
    {u : unit | start j 0 = july j && start j 0 < start j 1 && start j 1 < start j 2
      && start j 2 < start j 3 && start j 3 = july (j + 1)
      && (july (j + 1) - july j = 365 || july (j + 1) - july j = 366)} =
  start_def j 0; start_def j 1; start_def j 2; start_def j 3; july_def j; july_def (j + 1)

let rec (july_grows @ total) (i : year) (j : {j : int | i <= j && j <= 80}) :
    {u : unit | july i <= july j} =
  if i = j then () else begin order (j - 1); july_grows i (j - 1) end
[@@decreases let j : int = j in j]

(* A day is in the year that starts before it and ends after it. *)
let rec (year_is @ total) (d : int) (j : year) (i : {i : int | 0 <= i && i <= j}) :
    {u : unit | july j > d || d >= july (j + 1) || year_of d i = j} =
  year_of_def d i;
  if i = j then () else begin
    july_grows (i + 1) j; year_is d j (i + 1)
  end
[@@decreases let i : int = i in let j : int = j in j - i]

let (season_is @ total) (d : int) (j : year) (s : {s : int | 0 <= s && s <= 2}) :
    {u : unit | start j s > d || d >= start j (s + 1) || (year_of d 0 = j && season_of d j = s)} =
  order j; year_is d j 0; season_of_def d j
