(* The code that reads the outlines of the regions and says what is refused of them. *)
open Numbers
open Common_spec
open Common
open Outline_spec
open Region_spec

let (job_from @ total) (s : string) : {j : job | j === job_of (View.contents s)} =
  ghost_ (job_of_def (View.contents s));
  { row = num_of s 1; col = num_of s 2; down = num_of s 3; across = num_of s 4; lands = num_of s 5; unit_ = num_of s 6; areas = num_of s 7; mainland = num_of s 8 }

let rec (corners_of @ total) (s : string) (i : int) (n : int) : {l : ring | l === corners (View.contents s) i n} =
  ghost_ (corners_def (View.contents s) i n; corner_def (View.contents s) i);
  if 0 < n then begin
    let p = { x = Bigint.mul 40Z (Bigint.of_int (num_of s i)); y = Bigint.mul 40Z (Bigint.of_int (num_of s (i + 1))) } in p :: corners_of s (i + 2) (n - 1) end
  else []
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (rings_of @ total) (s : string) (i : int) (n : int) : {l : rings | l === rings (View.contents s) i n} =
  ghost_ (rings_def (View.contents s) i n);
  if 0 < n then begin
    let m = num_of s i in let size = count_of s in
    if m < 0 || size < m || i < 0 || size < i + 1 + 2 * m then Broken_part
    else match rings_of s (i + 1 + 2 * m) (n - 1) with Broken_part -> Broken_part | Rings (l, next) -> Rings (corners_of s (i + 1) m :: l, next)
  end else if n = 0 then Rings ([], i) else Broken_part
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (parts_of @ total) (s : string) (i : int) (n : int) : {l : parts | l === parts (View.contents s) i n} =
  ghost_ (parts_def (View.contents s) i n);
  if 0 < n then
    (match rings_of s (i + 1) (num_of s i) with
     | Broken_part -> Broken_outline
     | Rings (p, next) -> match parts_of s next (n - 1) with Broken_outline -> Broken_outline | Parts (l, last) -> Parts (p :: l, last))
  else if n = 0 then Parts ([], i) else Broken_outline
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (areas_of @ total) (s : string) (i : int) (n : int) : {l : areas | l === areas (View.contents s) i n} =
  ghost_ (areas_def (View.contents s) i n);
  if 0 < n then
    (match parts_of s (i + 2) (num_of s (i + 1)) with
     | Broken_outline -> Broken
     | Parts (o, next) -> match areas_of s next (n - 1) with Broken -> Broken | Areas (l, last) -> Areas ({ code = num_of s i; outline = o } :: l, last))
  else if n = 0 then Areas ([], i) else Broken
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (outlines_of @ total) (s : string) (i : int) (n : int) : {l : areas | l === outlines (View.contents s) i n} =
  ghost_ (outlines_def (View.contents s) i n);
  if 0 < n then
    (match parts_of s (i + 1) (num_of s i) with
     | Broken_outline -> Broken
     | Parts (o, next) -> match outlines_of s next (n - 1) with Broken -> Broken | Areas (l, last) -> Areas ({ code = 1; outline = o } :: l, last))
  else if n = 0 then Areas ([], i) else Broken
[@@decreases let n : int = n in if 0 < n then n else 0]

let (input_of @ total) (s : string) : {i : input | i === input (View.contents s)} =
  ghost_ (input_def (View.contents s));
  let j = job_from s in
  if 9 <= count_of s && Int.Refined.rem (View.length s) 8 = 0 && 0 <= j.lands && j.lands <= count_of s && 1 <= j.unit_ && j.unit_ <= 10_000_000_000_000_000 then
    (match areas_of s (9 + j.lands) j.areas with
     | Broken -> Unread
     | Areas (tehsils, next) -> match outlines_of s next j.mainland with Broken -> Unread | Areas (country, last) -> if last = count_of s then Map { j; tehsils; country } else Unread)
  else Unread

(* All reasons but the last, for which the codes of the cells are needed. *)
let (early @ total) (s : string) (m : map) : {r : int option | match r with Some why -> refused (View.contents s) m === Some why | None -> refused (View.contents s) m === (if some_code m 0 then None else Some 5)
      && on_grid m.j.row m.j.col m.j.down m.j.across} =
  ghost_ (refused_def (View.contents s) m);
  let j = m.j in let u = Bigint.of_int j.unit_ in
  if not (on_grid j.row j.col j.down j.across) then Some 1
  else if not (j.lands = j.down * j.across && all_in_of s 0 1 9 (9 + j.lands)) then Some 2
  else if not (codes_right m.tehsils) then Some 3
  else if not (Range.areas_in u m.tehsils && Range.areas_in u m.country) then Some 4
  else None
