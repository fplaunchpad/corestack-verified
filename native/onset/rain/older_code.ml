(* The code for the older onset: what reads the file. *)
open Numbers
open Sums
open Common_spec
open Common
open Older_spec

let (job_from @ total) (s : string) : {j : job | j === job_of (View.contents s)} =
  ghost_ (job_of_def (View.contents s));
  { percent = num_of s 1; rank_step = num_of s 2; seven = num_of s 3; on_day = num_of s 4; own = num_of s 5; years = num_of s 6; lists = num_of s 7 }

let rec (behind_of @ total) (s : string) (i : int) (n : int) : {r : int | r = behind (View.contents s) i n} =
  ghost_ (behind_def (View.contents s) i n);
  if 0 < n then begin let m = num_of s i in let size = count_of s in if i < 0 || size <= i || m < 0 || size - i - 1 < m then -1 else behind_of s (i + 1 + m) (n - 1) end else if n = 0 then i else -1
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (lengths_ok @ total) (s : string) (i : int) (y : int) (n : int) : {t : bool | t = lengths_right (View.contents s) i y n} =
  ghost_ (lengths_right_def (View.contents s) i y n);
  if 0 <= y && y < n then begin let d = days_in (1_981 + y) in if num_of s i = d then lengths_ok s (i + 1 + d) (y + 1) n else false end else true
[@@decreases let y : int = y in let n : int = n in if 0 <= y && y < n then n - y else 0]
let rec (values_ok @ total) (s : string) (i : int) (y : int) (n : int) : {t : bool | t = values_right (View.contents s) i y n} =
  ghost_ (values_right_def (View.contents s) i y n);
  if 0 <= y && y < n then begin let d = days_in (1_981 + y) in if all_in_of s 0 1_000_000_000_000 (i + 1) (i + 1 + d) then values_ok s (i + 1 + d) (y + 1) n else false end else true
[@@decreases let y : int = y in let n : int = n in if 0 <= y && y < n then n - y else 0]

let (refusal @ total) (s : string) (j : job) : {r : int option | r === refused (View.contents s) j} =
  ghost_ (refused_def (View.contents s) j; fits_def (View.contents s) j);
  if not (8 <= count_of s && Int.Refined.rem (View.length s) 8 = 0 && behind_of s 8 j.lists = count_of s && flag j.rank_step && flag j.seven && flag j.on_day && flag j.own) then Some 0
  else if j.years < 1 || 120 < j.years || (j.years = 1 && j.own = 0) then Some 1
  else if j.percent < 0 || 100 < j.percent then Some 2
  else if not (j.lists = j.years && lengths_ok s 8 0 j.years) then Some 3
  else if not (values_ok s 8 0 j.years) then Some 4
  else None

let (bin_of_year_of @ total) (s : string) (j : job) (at : int) (i : {i : int | 0 <= i && i < 52}) : {v : int | v = bin_of_year (View.contents s) j at i} =
  let k = ghost_ { file = View.contents s; at_ = at } in
  let f = ghost_ (on_day k) in
  let from = bin_from j i in let upto = 7 * i + 8 in
  ghost_ (bin_of_year_def (View.contents s) j at i; bin_from_def j i; larger_def 1 (7 * i); bin_to_def i; sum_def f upto upto);
  Sums.total f from upto (fun d -> ghost_ (on_day_def k d); num_of s (at + d)) upto 0
let rec (bin_sum_of @ total) (s : string) (j : job) (i : {i : int | 0 <= i && i < 52}) (at : int) (y : int) : {v : int | v = bin_sum (View.contents s) j i at y} =
  ghost_ (bin_sum_def (View.contents s) j i at y);
  if 0 <= y && y < j.years then (if y = j.years - 1 && j.own = 0 then 0 else bin_of_year_of s j at i) + bin_sum_of s j i (at + 1 + days_in (1_981 + y)) (y + 1) else 0
[@@decreases let y : int = y in let n : int = j.years in if 0 <= y && y < n then n - y else 0]
let rec (bins_of @ total) (s : string) (j : job) (i : int) : {l : int list | l === bins (View.contents s) j i} =
  ghost_ (bins_def (View.contents s) j i); if 0 <= i && i < 52 then bin_sum_of s j i 8 0 :: bins_of s j (i + 1) else []
[@@decreases let i : int = i in if 0 <= i && i < 52 then 52 - i else 0]

let rec (rise_of @ total) (s : string) (at : int) (d : int) (k : int) : {v : int | v = rise (View.contents s) at d k} =
  ghost_ (rise_def (View.contents s) at d k);
  if 1 <= k && k <= 5 then (if num_of s (at + (d + k)) < num_of s (at + (d + k + 1)) then k else rise_of s at d (k + 1)) else 0
[@@decreases let k : int = k in if 1 <= k && k <= 5 then 6 - k else 0]

let (lines @ total) (s : string) : {l : line list | l === answer (View.contents s)} =
  let j = job_from s in
  ghost_ (answer_def (View.contents s));
  match refusal s j with
  | Some why -> [Refused why]
  | None ->
    let l = bins_of s j 0 in let first = reaches (limit j l) l 0 in
    [found j first (rise_of s (season_at j 8 0) (7 * (if first < 0 then 18 else first)) 1)]
