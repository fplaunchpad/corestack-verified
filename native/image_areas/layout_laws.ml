(* Where the lists, weights, classes and images of a question about groups stand, and what is known of its numbers when it is not refused. *)
open Number_spec
open Group_spec
open Asked_spec

let[@def] accepted (b : bytes) : bool = number b 0 = 1 && 9 <= count b && groups_refusal b = 0
let (accepted_told @ total) (b : {b : bytes | accepted b}) :
    {u : unit | counts_right b && 9 + groups b <= count b && lengths_right b (groups b) && Iarray.length b = 8 * image_start b (images b) && all_fit b (weights_start b) (pixels b) 1 1_000_000_000_000 false
      && all_fit b (classes_start b) (pixels b) 0 255 true && all_fit b (9 + groups b) (weights_start b - (9 + groups b)) 0 255 false && limits_right b
      && all_fit b (image_start b 0) (times (images b) (pixels b)) (-10_000_000_000_000) 10_000_000_000_000 true
      && fits (number b 6) 0 1_000_000 false && fits (number b 7) 1 1_000_000_000 false && fits (number b 8) 1 1_000_000_000_000 false} =
  accepted_def b; groups_refusal_def b

(* {1 The lists} *)

let rec (length_told @ total) (b : bytes) (n : {n : int | lengths_right b n}) (j : {j : int | 0 <= j && j < n}) : {u : unit | list_length b j = -1 || (1 <= list_length b j && list_length b j <= 256)} =
  lengths_right_def b n; if j = n - 1 then () else length_told b (n - 1) j
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (start_range @ total) (b : bytes) (n : {n : int | n <= 300 && lengths_right b n && 1 <= groups b && groups b <= 300}) : {u : unit | 9 + groups b <= list_start b n && list_start b n <= 9 + groups b + (if n <= 0 then 0 else 256 * n)} =
  lengths_right_def b n; list_start_def b n; if 0 < n then start_range b (n - 1) else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
(* List [j] ends before the weights begin. *)
let rec (start_grows @ total) (b : bytes) (n : {n : int | n <= 300 && lengths_right b n && 1 <= groups b && groups b <= 300}) (j : {j : int | 0 <= j && j < n}) :
    {u : unit | let a = list_start b j in 9 + groups b <= a && a <= list_start b n && a + (if list_length b j < 0 then 0 else list_length b j) <= list_start b n && list_start b n <= 77_109} =
  lengths_right_def b n; list_start_def b n; start_range b n; start_range b (n - 1); if j = n - 1 then () else start_grows b (n - 1) j
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (fit_at @ total) (b : bytes) (at : int) (n : int) (low : int) (high : int) (gaps : {gaps : bool | all_fit b at n low high gaps}) (i : {i : int | 0 <= i && i < n}) : {u : unit | fits (number b (at + i)) low high gaps} =
  all_fit_def b at n low high gaps; if i = n - 1 then () else fit_at b at (n - 1) low high gaps i
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (run_fits @ total) (b : bytes) (at : int) (all : {n : int | all_fit b at n 0 255 false}) (from : {i : int | 0 <= i}) (n : {n : int | n <= all && from <= all - n}) : {u : unit | Tally_laws.all_in (run b (at + from) n) 255} =
  run_def b (at + from) n; Tally_laws.all_in_def (run b (at + from) n) 255; if 0 < n then begin fit_at b at all 0 255 false from; fits_def (number b (at + from)) 0 255 false; run_fits b at all (from + 1) (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (is_group_told @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) : {u : unit | Tally_laws.is_group (group_of b j)} =
  accepted_told b; counts_right_def b; group_of_def b j; Tally_laws.is_group_def (group_of b j); length_told b (groups b) j; start_grows b (groups b) j; weights_start_def b;
  if list_length b j = -1 then ()
  else begin
    let f = 9 + groups b in let n = list_length b j in let a = list_start b j in let e = weights_start b in
    let _ : {u : unit | 1 <= n && n <= 256 && f <= a && a <= e && a + n <= e && e <= 77_109 && 10 <= f} = () in
    let all = e - f in let from = a - f in let _ : {u : unit | n <= all && from <= all - n} = () in run_fits b f all from n end
