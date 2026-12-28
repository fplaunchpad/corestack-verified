(* The older onset, one date for a whole zone from the mean course of its rain: section 6 of the rule, step 2. Definition. *)
open Numbers
open Sums
open Common_spec

(* The first 8 numbers of the file: 6, and then these. Behind them stand [lists] lists, one for each year from 1981 on: how many numbers it has, and
   then the rain of each day. *)
type job = { percent : int; rank_step : int; seven : int; on_day : int; own : int; years : int; lists : int }
let[@def] job_of (b : bytes) : job = { percent = num b 1; rank_step = num b 2; seven = num b 3; on_day = num b 4; own = num b 5; years = num b 6; lists = num b 7 }

(* The place behind [n] lists of which the first is at place [i], and -1 when the file ends before or a length is below 0. *)
let[@def] rec behind (b : bytes) (i : int) (n : int) : int =
  if 0 < n then (let m = num b i in if i < 0 || count b <= i || m < 0 || count b - i - 1 < m then -1 else behind b (i + 1 + m) (n - 1)) else if n = 0 then i else -1
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] fits (b : bytes) (j : job) =
  8 <= count b && Int.Refined.rem (Iarray.length b) 8 = 0 && behind b 8 j.lists = count b && flag j.rank_step && flag j.seven && flag j.on_day && flag j.own

(* The list of each year from [y] on has as many numbers as the year has days. *)
let[@def] rec lengths_right (b : bytes) (i : int) (y : int) (n : int) =
  if 0 <= y && y < n then num b i = days_in (1_981 + y) && lengths_right b (i + 1 + days_in (1_981 + y)) (y + 1) n else true
[@@decreases let y : int = y in let n : int = n in if 0 <= y && y < n then n - y else 0]
let[@def] rec values_right (b : bytes) (i : int) (y : int) (n : int) =
  if 0 <= y && y < n then all_in b 0 1_000_000_000_000 (i + 1) (i + 1 + days_in (1_981 + y)) && values_right b (i + 1 + days_in (1_981 + y)) (y + 1) n else true
[@@decreases let y : int = y in let n : int = n in if 0 <= y && y < n then n - y else 0]

let[@def] refused (b : bytes) (j : job) : int option =
  if not (fits b j) then Some 0
  else if j.years < 1 || 120 < j.years || (j.years = 1 && j.own = 0) then Some 1
  else if j.percent < 0 || 100 < j.percent then Some 2
  else if not (j.lists = j.years && lengths_right b 8 0 j.years) then Some 3
  else if not (values_right b 8 0 j.years) then Some 4
  else None

(* {1 The bins}  There are 52, from 0 on. *)

let[@def] bin_from (j : job) (i : int) = if j.seven = 1 then 7 * i + 1 else larger 1 (7 * i)
let[@def] bin_to (i : int) = 7 * i + 7

(* The rain on the days of a list. The length is at place [at_], and day 1 behind it. *)
type list_ = { file : bytes; at_ : int }
let[@def] on_day : list_ @ total immutable -> (int -> int) @ total = fun k d -> num k.file (k.at_ + d)
let[@def] bin_of_year (b : bytes) (j : job) (at : int) (i : int) = sum (on_day { file = b; at_ = at }) (bin_from j i) (bin_to i + 1)

(* The sum of bin [i] over the years from [y] on, without the season when [own] is 0. The season is the last year. *)
let[@def] rec bin_sum (b : bytes) (j : job) (i : int) (at : int) (y : int) : int =
  if 0 <= y && y < j.years then
    (if y = j.years - 1 && j.own = 0 then 0 else bin_of_year b j at i) + bin_sum b j i (at + 1 + days_in (1_981 + y)) (y + 1)
  else 0
[@@decreases let y : int = y in let n : int = j.years in if 0 <= y && y < n then n - y else 0]
let[@def] rec bins (b : bytes) (j : job) (i : int) : int list = if 0 <= i && i < 52 then bin_sum b j i 8 0 :: bins b j (i + 1) else []
[@@decreases let i : int = i in if 0 <= i && i < 52 then 52 - i else 0]

(* {1 The limit}  From here on the functions are the code too. *)

let[@def] rec at_most (l : int list) (v : int) = match l with [] -> 0 | x :: later -> (if x <= v then 1 else 0) + at_most later v
(* The number at place [k] when the list [all] is put in order: the smallest number of [l], which is [all], that [k] or more do not exceed. *)
let[@def] rec placed (all : int list) (k : int) (l : int list) : int option =
  match l with
  | [] -> None
  | x :: later -> let best = placed all k later in if at_most all x < k then best else match best with Some v when v <= x -> best | _ -> Some x
let[@def] in_order (l : int list) (k : int) : Bigint.t = match placed l k l with Some v -> Bigint.of_int v | None -> 0Z

(* 100 times the limit. *)
let[@def] limit (j : job) (l : int list) : Bigint.t =
  if j.rank_step = 1 then Bigint.mul 100Z (in_order l (larger 1 (up (52 * j.percent) 100)))
  else
    let h = 51 * j.percent in let k = Int.Refined.div h 100 in
    if 51 <= k then Bigint.mul 100Z (in_order l 52)
    else let low = in_order l (k + 1) in Bigint.add (Bigint.mul 100Z low) (Bigint.mul (Bigint.of_int (h - 100 * k)) (Bigint.sub (in_order l (k + 2)) low))

(* The first bin from 18 on that reaches the limit, and -1 for none. [l] begins with bin [i]. *)
let[@def] rec reaches (limit : Bigint.t) (l : int list) (i : int) =
  match l with [] -> -1 | w :: later -> if 18 <= i && Bigint.( <= ) limit (Bigint.mul 100Z (Bigint.of_int w)) then i else reaches limit later (i + 1)

(* {1 The day} *)

(* The place of the list of the season. *)
let[@def] rec season_at (j : job) (at : int) (y : int) = if 0 <= y && y < j.years && y + 1 < j.years then season_at j (at + 1 + days_in (1_981 + y)) (y + 1) else at
[@@decreases let y : int = y in let n : int = j.years in if 0 <= y && y < n then n - y else 0]

(* The first of the days d + k to d + 5 with more rain on the next day, as its distance to d, and 0 for none. *)
let[@def] rec rise (b : bytes) (at : int) (d : int) (k : int) =
  if 1 <= k && k <= 5 then (if num b (at + (d + k)) < num b (at + (d + k + 1)) then k else rise b at d (k + 1)) else 0
[@@decreases let k : int = k in if 1 <= k && k <= 5 then 6 - k else 0]

(* The bin, the day of the year, whether the bin reaches the limit, and whether the rain rose. *)
let[@def] found (j : job) (first : int) (k : int) : line =
  let i = if first < 0 then 18 else first in
  let day = if k = 0 then 7 * i + 1 else if j.on_day = 1 then 7 * i + k + 1 else 7 * i + k in
  Numbers [Bigint.of_int i; Bigint.of_int day; (if first < 0 then 0Z else 1Z); (if k = 0 then 0Z else 1Z)]
let[@def] answer (b : bytes) : line list =
  let j = job_of b in
  match refused b j with
  | Some why -> [Refused why]
  | None ->
    let l = bins b j 0 in let first = reaches (limit j l) l 0 in
    [found j first (rise b (season_at j 8 0) (7 * (if first < 0 then 18 else first)) 1)]
