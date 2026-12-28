(* The zone of an area, the first of a table of boxes that shares an area with it or the one that shares the largest: section 6 of the rule, step 1. Definition. *)
open Numbers
open Common_spec

(* The first 6 numbers of the file: 61, and then these. Behind them stands the table, five numbers for each box, and behind it the parts of the outline, as in
   the file of the regions. [parts] is how many there are. Corners are whole numbers of 1 / [unit_] of a degree, and the sides of the boxes of 1 / [table_unit]. *)
type job = { largest : int; unit_ : int; table_unit : int; lines : int; parts : int }
let[@def] job_of (b : bytes) : job = { largest = num b 1; unit_ = num b 2; table_unit = num b 3; lines = num b 4; parts = num b 5 }
let[@def] is_unit (u : int) = 1 <= u && u <= 10_000_000_000_000_000

type input = Unread | Zone of job * Outline_spec.region
let[@def] input (b : bytes) : input =
  let j = job_of b in
  if 6 <= count b && Int.Refined.rem (Iarray.length b) 8 = 0 && flag j.largest && is_unit j.unit_ && is_unit j.table_unit && 0 <= j.lines && j.lines <= count b then
    (match Region_spec.parts b (6 + 5 * j.lines) j.parts with Region_spec.Broken_outline -> Unread | Region_spec.Parts (o, last) -> if last = count b then Zone (j, o) else Unread)
  else Unread

type side = { west : int; south : int; east : int; north : int; percent : int }
(* Line [i] of the table, from 0 on. *)
let[@def] side (b : bytes) (i : int) : side = { west = num b (6 + 5 * i); south = num b (7 + 5 * i); east = num b (8 + 5 * i); north = num b (9 + 5 * i); percent = num b (10 + 5 * i) }

(* {1 Areas} *)

(* The outline in the words of [Area_spec]. *)
let[@def] rec ring_of (l : Outline_spec.ring) : Area_spec.corner list = match l with [] -> [] | p :: later -> { Area_spec.x = p.x; y = p.y } :: ring_of later
let[@def] rec part_of (l : Outline_spec.part) : Area_spec.corner list list = match l with [] -> [] | r :: later -> ring_of r :: part_of later
let[@def] rec shape_of (l : Outline_spec.region) : Area_spec.corner list list list = match l with [] -> [] | p :: later -> part_of p :: shape_of later

let[@def] area (j : job) (shape : Area_spec.corner list list list) (l : side) : Area_spec.fraction =
  Zone_area.amount (Bigint.of_int j.unit_) (Bigint.of_int j.table_unit) shape (Bigint.of_int l.west) (Bigint.of_int l.south) (Bigint.of_int l.east) (Bigint.of_int l.north)

(* The number, from 1 on, of the first box from line [i] on that shares an area above 0, and 0 when there is none. *)
let[@def] rec first_box (b : bytes) (j : job) (shape : Area_spec.corner list list list) (i : int) : int =
  if 0 <= i && i < j.lines then (if Zone_area.more (area j shape (side b i)) (Area_spec.zero ()) then i + 1 else first_box b j shape (i + 1)) else 0
[@@decreases let i : int = i in let n : int = j.lines in if 0 <= i && i < n then n - i else 0]
(* [best] is the box that shares the most among those before line [i], and [most] what it shares. A later one has to share more. *)
let[@def] rec largest_box (b : bytes) (j : job) (shape : Area_spec.corner list list list) (i : int) (best : int) (most : Area_spec.fraction) : int =
  if 0 <= i && i < j.lines then begin
    let a = area j shape (side b i) in if Zone_area.more a most then largest_box b j shape (i + 1) (i + 1) a else largest_box b j shape (i + 1) best most
  end else best
[@@decreases let i : int = i in let n : int = j.lines in if 0 <= i && i < n then n - i else 0]
let[@def] zone (b : bytes) (j : job) (o : Outline_spec.region) : int =
  if j.largest = 1 then largest_box b j (shape_of o) 0 0 (Area_spec.zero ()) else first_box b j (shape_of o) 0

(* {1 What is refused}  A number beyond 63 bits is read as [far ()], and no side of a box may be that. *)

let[@def] side_right (l : side) = far () < l.west && l.west < l.east && far () < l.south && l.south < l.north && 0 <= l.percent && l.percent <= 100
let[@def] rec table_right (b : bytes) (n : int) (i : int) = if 0 <= i && i < n then side_right (side b i) && table_right b n (i + 1) else true
[@@decreases let i : int = i in let n : int = n in if 0 <= i && i < n then n - i else 0]

(* {1 The answer}  One line: the number of the box from 1 on, and its percent for step 2. *)

let[@def] answer (b : bytes) : line list =
  match input b with
  | Unread -> [Refused 0]
  | Zone (j, o) ->
    if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]
    else if not (1 <= j.lines && j.lines <= 20 && table_right b j.lines 0) then [Refused 2]
    else begin let z = zone b j o in if z = 0 then [Refused 3] else [Numbers [Bigint.of_int z; Bigint.of_int (side b (z - 1)).percent]] end
