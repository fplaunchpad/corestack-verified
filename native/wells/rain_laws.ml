(* The rain of a day, said hour by hour: which rate there is for each of its 24 hours. *)
open Values
open Exact
open Rain

(* The number of cell [c] in image [k]. *)
let[@def] stands (h : hourly) (k : int) (c : int) = match Vox_iarray.at h.rates k with Some r -> item r c | None -> -1_000_000_000_000

(* The rate at the hour [hour]: that of the image with this hour, among the first [n], or missing. *)
let[@def] rec at_hour (h : hourly) (c : int) (hour : int) (n : int) =
  if n <= 0 then -1_000_000_000_000 else if item h.hours (n - 1) = hour then stands h (n - 1) c else at_hour h c hour (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* How many of the first [j] hours of day [d] have a rate, and their sum. *)
let[@def] rec hours_with (h : hourly) (c : int) (d : int) (n : int) (j : int) =
  if 0 < j then hours_with h c d n (j - 1) + (if present (at_hour h c (24 * d + h.start + (j - 1)) n) then 1 else 0) else 0
[@@decreases let j : int = j in if 0 < j then j else 0]

let[@def] rec water (h : hourly) (c : int) (d : int) (n : int) (j : int) : Bigint.t =
  if 0 < j then
    let v = at_hour h c (24 * d + h.start + (j - 1)) n in
    Bigint.add (water h c d n (j - 1)) (if present v then Bigint.of_int v else 0Z)
  else 0Z
[@@decreases let j : int = j in if 0 < j then j else 0]

let rec (new_hour @ total) (h : hourly) (c : int) (hour : int) (n : int) : {u : unit | Once.among h.hours hour n || at_hour h c hour n = -1_000_000_000_000} =
  Once.among_def h.hours hour n; at_hour_def h c hour n; if 0 < n then new_hour h c hour (n - 1) else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

type day = {d : int | -1_000_000 <= d && d <= 1_000_000}

(* One more image fills one hour of its day, or none of this day. *)
let rec (one_more @ total) (h : {h : hourly | settings h}) (c : int) (d : day) (n : {n : int | 0 <= n && n < 1_000_000_000_000 && Once.once h.hours (n + 1)}) (j : {j : int | 0 <= j && j <= 24}) :
    {u : unit | let first = 24 * d + h.start in let hour = item h.hours n in let v = rate h n c in
      let new_ = first <= hour && hour < first + j && present v in
      hours_with h c d (n + 1) j = hours_with h c d n j + (if new_ then 1 else 0)
      && water h c d (n + 1) j = Bigint.add (water h c d n j) (if new_ then Bigint.of_int v else 0Z)} =
  hours_with_def h c d (n + 1) j; hours_with_def h c d n j; water_def h c d (n + 1) j; water_def h c d n j;
  stands_def h n c; rate_def h n c;
  if j = 0 then () else begin
    let hour = 24 * d + h.start + (j - 1) in
    one_more h c d n (j - 1); at_hour_def h c hour (n + 1); Once.once_def h.hours (n + 1); new_hour h c hour n
  end
[@@decreases let j : int = j in j]

let rec (none @ total) (h : hourly) (c : int) (d : int) (j : int) : {u : unit | hours_with h c d 0 j = 0 && water h c d 0 j = 0Z} =
  hours_with_def h c d 0 j; water_def h c d 0 j; at_hour_def h c (24 * d + h.start + (j - 1)) 0; if 0 < j then none h c d (j - 1) else ()
[@@decreases let j : int = j in if 0 < j then j else 0]

let rec (by_hour @ total) (h : {h : hourly | settings h}) (c : int) (d : day) (n : {n : int | 0 <= n && n <= 1_000_000_000_000 && Once.once h.hours n}) :
    {u : unit | number h c d n = hours_with h c d n 24 && total h c d n = water h c d n 24} =
  number_def h c d n; total_def h c d n;
  if n = 0 then none h c d 24
  else begin Once.once_def h.hours n; by_hour h c d (n - 1); one_more h c d (n - 1) 24; counts_def h c d (n - 1); in_day_def h.start d (item h.hours (n - 1)) end
[@@decreases let n : int = n in n]

let rec (at_most @ total) (h : hourly) (c : int) (d : int) (n : int) (j : {j : int | 0 <= j}) : {u : unit | 0 <= hours_with h c d n j && hours_with h c d n j <= j} =
  hours_with_def h c d n j; if j = 0 then () else at_most h c d n (j - 1)
[@@decreases let j : int = j in j]

(* The rain of a day from its hours: missing when fewer than [need] of them have a rate, and otherwise
   24 times their sum over their number, rounded with a half up. *)
let (day_says @ total) (h : {h : hourly | settings h && Once.once h.hours (Iarray.length h.hours)}) (c : int) (fits : ((i : int) -> {u : unit | rate_fits (rate h i c)}) @ total) (d : day) :
    {u : unit | let all = Iarray.length h.hours in let hours = hours_with h c d all 24 in let v = rain h c d in
      hours <= 24 && (if hours < h.need then v = -1_000_000_000_000
        else 0 <= v && v <= 9_600_000
          && (let two_v = Bigint.of_int (2 * v) in let k = Bigint.of_int hours in let s = Bigint.mul 48Z (water h c d all 24) in
            Bigint.( <= ) (Bigint.mul two_v k) (Bigint.add s k) && Bigint.( < ) (Bigint.add s k) (Bigint.mul (Bigint.add two_v 2Z) k)))} =
  let all = Iarray.length h.hours in
  by_hour h c d all; at_most h c d all 24; rain_says h c fits d;
  if hours_with h c d all 24 < h.need then () else R.says (Bigint.mul 24Z (total h c d all)) (Bigint.of_int (number h c d all))
