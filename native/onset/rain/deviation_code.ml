(* The code for the deviation: what reads the file. *)
open Numbers
open Common_spec
open Common
open Deviation_spec

let (job_from @ total) (s : string) : {j : job | j === job_of (View.contents s)} =
  ghost_ (job_of_def (View.contents s)); { ratios = num_of s 1; strict = num_of s 2; older = num_of s 3; past = num_of s 4; cells = num_of s 5; years = num_of s 6; days = num_of s 7 }

let (refusal @ total) (s : string) (j : job) : {r : int option | r === refused (View.contents s) j} =
  ghost_ (refused_def (View.contents s) j; fits_def (View.contents s) j);
  let n = count_of s in
  if not (8 <= n && Int.Refined.rem (View.length s) 8 = 0 && 0 <= j.cells && 0 <= j.years && 0 <= j.days && Bigint.equal (Bigint.of_int n) (Size.wanted j) && flag j.ratios && flag j.strict && flag j.older) then Some 0
  else if not (1 <= j.past && j.past <= 120) then Some 1
  else if not (1 <= j.cells && j.cells <= 100_000 && all_in_of s 1 1_000_000 8 (8 + j.cells)) then Some 2
  else if not (j.years = j.past + 1 && j.days = 28) then Some 3
  else if not (all_in_of s (-1) 2_000_000 (8 + j.cells) n) then Some 4
  else None

let rec (week_of @ total) (s : string) (i : int) (n : int) : {v : int | v = week (View.contents s) i n} =
  ghost_ (week_def (View.contents s) i n);
  if 0 < n then begin let later = week_of s (i + 1) (n - 1) in let v = num_of s i in if v < 0 || later < 0 then -1 else v + later end else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (weeks_of @ total) (s : string) (i : int) (n : int) : {v : int | v = weeks (View.contents s) i n} =
  ghost_ (weeks_def (View.contents s) i n);
  if 0 < n then begin let later = weeks_of s (i + 28) (n - 1) in let v = week_of s i 7 in if v < 0 || later < 0 then -1 else v + later end else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let (cell_of @ total) (s : string) (j : job) (w : int) (i : int) : {c : cell | c === cell (View.contents s) j w i} =
  ghost_ (cell_def (View.contents s) j w i);
  { weight = num_of s w; rain = { w1 = week_of s i 7; w2 = week_of s (i + 7) 7; w3 = week_of s (i + 14) 7; w4 = week_of s (i + 21) 7 };
    normal = { w1 = weeks_of s (i + 28) j.past; w2 = weeks_of s (i + 35) j.past; w3 = weeks_of s (i + 42) j.past; w4 = weeks_of s (i + 49) j.past } }
let rec (cells_of @ total) (s : string) (j : job) (w : int) (i : int) (n : int) : {l : cell list | l === cells (View.contents s) j w i n} =
  ghost_ (cells_def (View.contents s) j w i n);
  if 0 < n then begin let c = cell_of s j w i in c :: cells_of s j (w + 1) (i + 28 * (j.past + 1)) (n - 1) end else []
[@@decreases let n : int = n in if 0 < n then n else 0]

let (lines @ total) (s : string) : {l : line list | l === answer (View.contents s)} =
  let j = job_from s in
  ghost_ (answer_def (View.contents s));
  match refusal s j with
  | Some why -> [Refused why]
  | None -> [Numbers (Exact.numbers (j.older = 1) (exact j (cells_of s j 8 (8 + j.cells) j.cells)))]
