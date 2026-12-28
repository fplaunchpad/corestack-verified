(* The code for the zone. *)
open Numbers
open Common_spec
open Zone_spec

let (job_from @ total) (s : string) : {j : job | j === job_of (View.contents s)} =
  ghost_ (job_of_def (View.contents s)); { largest = num_of s 1; unit_ = num_of s 2; table_unit = num_of s 3; lines = num_of s 4; parts = num_of s 5 }
let (input_of @ total) (s : string) : {i : input | i === input (View.contents s)} =
  ghost_ (input_def (View.contents s));
  let j = job_from s in
  if 6 <= count_of s && Int.Refined.rem (View.length s) 8 = 0 && flag j.largest && is_unit j.unit_ && is_unit j.table_unit && 0 <= j.lines && j.lines <= count_of s then
    (match Region_read.parts_of s (6 + 5 * j.lines) j.parts with Region_spec.Broken_outline -> Unread | Region_spec.Parts (o, last) -> if last = count_of s then Zone (j, o) else Unread)
  else Unread
let (side_of @ total) (s : string) (i : int) : {l : side | l === side (View.contents s) i} =
  ghost_ (side_def (View.contents s) i);
  { west = num_of s (6 + 5 * i); south = num_of s (7 + 5 * i); east = num_of s (8 + 5 * i); north = num_of s (9 + 5 * i); percent = num_of s (10 + 5 * i) }

let rec (first_of @ total) (s : string) (j : job) (shape : Area_spec.corner list list list) (i : int) : {z : int | z = first_box (View.contents s) j shape i} =
  ghost_ (first_box_def (View.contents s) j shape i);
  if 0 <= i && i < j.lines then (if Zone_area.more (area j shape (side_of s i)) (Area_spec.zero ()) then i + 1 else first_of s j shape (i + 1)) else 0
[@@decreases let i : int = i in let n : int = j.lines in if 0 <= i && i < n then n - i else 0]
let rec (largest_of @ total) (s : string) (j : job) (shape : Area_spec.corner list list list) (i : int) (best : int) (most : Area_spec.fraction) :
    {z : int | z = largest_box (View.contents s) j shape i best most} =
  ghost_ (largest_box_def (View.contents s) j shape i best most);
  if 0 <= i && i < j.lines then begin
    let a = area j shape (side_of s i) in if Zone_area.more a most then largest_of s j shape (i + 1) (i + 1) a else largest_of s j shape (i + 1) best most
  end else best
[@@decreases let i : int = i in let n : int = j.lines in if 0 <= i && i < n then n - i else 0]
let (zone_of @ total) (s : string) (j : job) (o : Outline_spec.region) : {z : int | z = zone (View.contents s) j o} =
  ghost_ (zone_def (View.contents s) j o);
  if j.largest = 1 then largest_of s j (shape_of o) 0 0 (Area_spec.zero ()) else first_of s j (shape_of o) 0

let rec (table_ok @ total) (s : string) (n : int) (i : int) : {t : bool | t = table_right (View.contents s) n i} =
  ghost_ (table_right_def (View.contents s) n i); if 0 <= i && i < n then (if side_right (side_of s i) then table_ok s n (i + 1) else false) else true
[@@decreases let i : int = i in let n : int = n in if 0 <= i && i < n then n - i else 0]

let (lines @ total) (s : string) : {l : line list | l === answer (View.contents s)} =
  ghost_ (answer_def (View.contents s));
  match input_of s with
  | Unread -> [Refused 0]
  | Zone (j, o) ->
    if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]
    else if not (1 <= j.lines && j.lines <= 20 && table_ok s j.lines 0) then [Refused 2]
    else begin let z = zone_of s j o in if z = 0 then [Refused 3] else [Numbers [Bigint.of_int z; Bigint.of_int (side_of s (z - 1)).percent]] end
