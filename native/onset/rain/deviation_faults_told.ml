(* What is refused of a file for the deviation a second time. A fault names one thing that is wrong. An accepted file has none, a refused one has one of the
   kind that is said, and none of a kind that comes before it. *)
open Numbers
open Common_spec
open Deviation_spec
open Common_told

type fault =
  | Rest                (* fewer than 8 numbers, or bytes behind the last one *)
  | Argument of int     (* number 1, 2 or 3 is not 0 or 1 *)
  | Size                (* a number of things is below 0, or the file does not end with the last cell *)
  | Past_years          (* number 4 is not from 1 to 120 *)
  | No_cells            (* number 5 is not from 1 to 100,000 *)
  | Weight of int       (* the weight of this cell is not from 1 to 1,000,000 *)
  | Lists               (* number 6 is not that of the past years and the season *)
  | Days                (* number 7 is not 28 *)
  | Rain of int         (* this number of the file is a rain below -1 or above 2,000,000 *)

let[@def] wrong (b : bytes) (f : fault) =
  let c = num b 5 in
  match f with
  | Rest -> count b < 8 || Iarray.length b <> 8 * count b
  | Argument k -> 1 <= k && k <= 3 && num b k <> 0 && num b k <> 1
  | Size -> c < 0 || num b 6 < 0 || num b 7 < 0 || Bigint.of_int (count b - 8) <> Bigint.add (Bigint.of_int c) (Bigint.mul (Bigint.mul (Bigint.of_int c) (Bigint.of_int (num b 6))) (Bigint.of_int (num b 7)))
  | Past_years -> num b 4 < 1 || 120 < num b 4
  | No_cells -> c < 1 || 100_000 < c
  | Weight i -> 0 <= i && i < c && c <= 100_000 && (num b (8 + i) < 1 || 1_000_000 < num b (8 + i))
  | Lists -> num b 6 - 1 <> num b 4
  | Days -> num b 7 <> 28
  | Rain k -> 0 <= c && c <= 100_000 && 8 + c <= k && k < count b && (num b k < -1 || 2_000_000 < num b k)
(* The reason that is written for it. *)
let[@def] reason (f : fault) = match f with Rest -> 0 | Argument _ -> 0 | Size -> 0 | Past_years -> 1 | No_cells -> 2 | Weight _ -> 2 | Lists -> 3 | Days -> 3 | Rain _ -> 4

(* No fault of an accepted file, and none before the reason [why] of a refused one. *)
let (none_before @ total) (b : bytes) (f : fault) : {u : unit | match refused b (job_of b) with None -> not (wrong b f) | Some why -> not (wrong b f) || why <= reason f} =
  let j = job_of b in job_of_def b; refused_def b j; fits_def b j; Size.wanted_def j; wrong_def b f; reason_def f; count_def b; flag_def (num b 1); flag_def (num b 2); flag_def (num b 3);
  match f with
  | Weight i -> if 0 <= i && i < j.cells && j.cells <= 100_000 && all_in b 1 1_000_000 8 (8 + j.cells) then Common.in_range b 1 1_000_000 8 (8 + j.cells) (8 + i) else ()
  | Rain k -> if 0 <= j.cells && j.cells <= 100_000 && 8 + j.cells <= k && k < count b && all_in b (-1) 2_000_000 (8 + j.cells) (count b) then Common.in_range b (-1) 2_000_000 (8 + j.cells) (count b) k else ()
  | _ -> ()

let (one_said @ total) (b : bytes) (why : {w : int | refused b (job_of b) === Some w}) : {f : fault | wrong b f && reason f = why} =
  let j = job_of b in job_of_def b; refused_def b j; fits_def b j; Size.wanted_def j; count_def b; flag_def (num b 1); flag_def (num b 2); flag_def (num b 3);
  let say (f : {f : fault | wrong b f && reason f = why}) : {f : fault | wrong b f && reason f = why} = f in
  if why = 0 then begin
    wrong_def b Rest; wrong_def b (Argument 1); wrong_def b (Argument 2); wrong_def b (Argument 3); wrong_def b Size; reason_def Rest; reason_def (Argument 1); reason_def (Argument 2); reason_def (Argument 3); reason_def Size;
    if wrong b Rest then say Rest else if wrong b (Argument 1) then say (Argument 1) else if wrong b (Argument 2) then say (Argument 2) else if wrong b (Argument 3) then say (Argument 3) else say Size end
  else if why = 1 then begin wrong_def b Past_years; reason_def Past_years; say Past_years end
  else if why = 2 then begin
    wrong_def b No_cells; reason_def No_cells;
    if wrong b No_cells then say No_cells else begin let i = outside b 1 1_000_000 8 (8 + j.cells) - 8 in wrong_def b (Weight i); reason_def (Weight i); say (Weight i) end end
  else if why = 3 then begin wrong_def b Lists; reason_def Lists; wrong_def b Days; reason_def Days; if wrong b Lists then say Lists else say Days end
  else begin let k = outside b (-1) 2_000_000 (8 + j.cells) (count b) in wrong_def b (Rain k); reason_def (Rain k); say (Rain k) end
