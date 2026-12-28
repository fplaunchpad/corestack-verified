(* The monsoon region of each cell of a part of the rain grid, and whether it is in India: section 2 of the rule. Definition. *)
open Numbers
open Common_spec
open Outline_spec

(* {1 The file}  The first 9 numbers are 2 and then these. Behind them stand the marks for land, the areas and the outlines of the mainland. An area
   is its code and its outline. An outline is the number of its parts and then the parts, a part the number of its rings and then the rings, and a ring the
   number of its corners and then x and y of each. They are whole numbers of 1 / [unit_] of a degree. *)
type job = { row : int; col : int; down : int; across : int; lands : int; unit_ : int; areas : int; mainland : int }
let[@def] job_of (b : bytes) : job = { row = num b 1; col = num b 2; down = num b 3; across = num b 4; lands = num b 5; unit_ = num b 6; areas = num b 7; mainland = num b 8 }

(* Positions are counted in 1 / (40 [unit_]) of a degree, so that the centre of a cell is a whole number too. *)
let[@def] corner (b : bytes) (i : int) : point = { x = Bigint.mul 40Z (Bigint.of_int (num b i)); y = Bigint.mul 40Z (Bigint.of_int (num b (i + 1))) }
let[@def] rec corners (b : bytes) (i : int) (n : int) : ring = if 0 < n then corner b i :: corners b (i + 2) (n - 1) else []
[@@decreases let n : int = n in if 0 < n then n else 0]

(* What was read, and the place behind it. [Broken]: a number of things is below 0, or the file ends before. *)
type rings = Broken_part | Rings of part * int
type parts = Broken_outline | Parts of region * int
let[@def] rec rings (b : bytes) (i : int) (n : int) : rings =
  if 0 < n then begin
    let m = num b i in
    if m < 0 || count b < m || i < 0 || count b < i + 1 + 2 * m then Broken_part
    else match rings b (i + 1 + 2 * m) (n - 1) with Broken_part -> Broken_part | Rings (l, next) -> Rings (corners b (i + 1) m :: l, next)
  end else if n = 0 then Rings ([], i) else Broken_part
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec parts (b : bytes) (i : int) (n : int) : parts =
  if 0 < n then
    (match rings b (i + 1) (num b i) with
     | Broken_part -> Broken_outline
     | Rings (p, next) -> match parts b next (n - 1) with Broken_outline -> Broken_outline | Parts (l, last) -> Parts (p :: l, last))
  else if n = 0 then Parts ([], i) else Broken_outline
[@@decreases let n : int = n in if 0 < n then n else 0]

type area = { code : int; outline : region }
type areas = Broken | Areas of area list * int
(* [n] areas from place [i] on. *)
let[@def] rec areas (b : bytes) (i : int) (n : int) : areas =
  if 0 < n then
    (match parts b (i + 2) (num b (i + 1)) with
     | Broken_outline -> Broken
     | Parts (o, next) -> match areas b next (n - 1) with Broken -> Broken | Areas (l, last) -> Areas ({ code = num b i; outline = o } :: l, last))
  else if n = 0 then Areas ([], i) else Broken
[@@decreases let n : int = n in if 0 < n then n else 0]
(* The outlines of the mainland have no code in the file. Here each has the code 1. *)
let[@def] rec outlines (b : bytes) (i : int) (n : int) : areas =
  if 0 < n then
    (match parts b (i + 1) (num b i) with
     | Broken_outline -> Broken
     | Parts (o, next) -> match outlines b next (n - 1) with Broken -> Broken | Areas (l, last) -> Areas ({ code = 1; outline = o } :: l, last))
  else if n = 0 then Areas ([], i) else Broken
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The areas and the mainland. *)
type map = { j : job; tehsils : area list; country : area list }
type input = Unread | Map of map
let[@def] input (b : bytes) : input =
  let j = job_of b in
  if 9 <= count b && Int.Refined.rem (Iarray.length b) 8 = 0 && 0 <= j.lands && j.lands <= count b && 1 <= j.unit_ && j.unit_ <= 10_000_000_000_000_000 then
    (match areas b (9 + j.lands) j.areas with
     | Broken -> Unread
     | Areas (tehsils, next) -> match outlines b next j.mainland with Broken -> Unread | Areas (country, last) -> if last = count b then Map { j; tehsils; country } else Unread)
  else Unread

(* {1 Step 1} *)

(* The centre of row r is at 50 - (2 r + 1) / 40 degrees, that of column c at (2 c + 1) / 40 - 180. *)
let[@def] grid (j : job) : grid =
  let u = Bigint.of_int j.unit_ in let half : positive = if Bigint.( < ) 0Z u then u else 1Z in
  { west = Bigint.mul (-7_200Z) half; north = Bigint.mul 2_000Z half; half_width = half; half_height = half }

(* The code of the last area with the cell, and [so_far] when there is none. [r] and [c] are a row and a column of the whole grid. *)
let[@def] rec last_code (g : grid) (l : area list) (r : int) (c : int) (so_far : int) =
  match l with [] -> so_far | a :: later -> last_code g later r c (if a.code <> 0 && belongs g a.outline r c then a.code else so_far)
(* The code by step 1 of cell (r, c) of the part, and 0 for none. *)
let[@def] own (m : map) (r : int) (c : int) = last_code (grid m.j) m.tehsils (m.j.row + r) (m.j.col + c) 0

(* {1 Step 2} *)

type cell = { d : Bigint.t; nr : int; nc : int }
type near = Nowhere | At of cell
let[@def] square (v : int) = Bigint.mul (Bigint.of_int v) (Bigint.of_int v)
let[@def] distance (r : int) (c : int) (a : int) (b : int) = Bigint.add (square (r - a)) (square (c - b))

(* The cells with a code are looked at row by row from the north, each row from the west. A later one counts only when it is nearer. *)
let[@def] take (m : map) (r : int) (c : int) (a : int) (b : int) (best : near) : near =
  if own m a b = 0 then best
  else let d = distance r c a b in match best with At n when Bigint.( <= ) n.d d -> best | _ -> At { d; nr = a; nc = b }
let[@def] rec along (m : map) (r : int) (c : int) (a : int) (b : int) (best : near) : near =
  if 0 <= b && b < m.j.across then along m r c a (b + 1) (take m r c a b best) else best
[@@decreases let b : int = b in let n : int = m.j.across in if 0 <= b && b < n then n - b else 0]
let[@def] rec nearest (m : map) (r : int) (c : int) (a : int) (best : near) : near =
  if 0 <= a && a < m.j.down then nearest m r c (a + 1) (along m r c a 0 best) else best
[@@decreases let a : int = a in let n : int = m.j.down in if 0 <= a && a < n then n - a else 0]

let[@def] region (m : map) (r : int) (c : int) =
  let k = own m r c in if k <> 0 then k else match nearest m r c 0 Nowhere with Nowhere -> 0 | At n -> own m n.nr n.nc

(* {1 Step 3, and India} *)

let[@def] land_at (b : bytes) (m : map) (r : int) (c : int) = num b (9 + (r * m.j.across + c))
let[@def] rec in_some (g : grid) (l : area list) (r : int) (c : int) = match l with [] -> false | a :: later -> belongs g a.outline r c || in_some g later r c
let[@def] in_india (b : bytes) (m : map) (r : int) (c : int) = land_at b m r c = 1 && in_some (grid m.j) m.country (m.j.row + r) (m.j.col + c)

(* {1 What is refused} *)

let[@def] rec codes_right (l : area list) = match l with [] -> true | a :: later -> 0 <= a.code && a.code <= 7 && codes_right later
module Range = struct
  open Bigint
  (* x from -180 to 180 degrees and y from -90 to 90. [u] is the unit. *)
  let[@def] on_earth (u : t) (p : point) = -7_200Z * u <= p.x && p.x <= 7_200Z * u && -3_600Z * u <= p.y && p.y <= 3_600Z * u
  let[@def] rec ring_in (u : t) (l : ring) = match l with [] -> true | p :: later -> on_earth u p && ring_in u later
  let[@def] rec part_in (u : t) (l : part) = match l with [] -> true | r :: later -> ring_in u r && part_in u later
  let[@def] rec outline_in (u : t) (l : region) = match l with [] -> true | p :: later -> part_in u p && outline_in u later
  let[@def] rec areas_in (u : t) (l : area list) = match l with [] -> true | a :: later -> outline_in u a.outline && areas_in u later
end
(* Some cell of the part has a code by step 1. *)
let[@def] rec some_along (m : map) (a : int) (b : int) = if 0 <= b && b < m.j.across then own m a b <> 0 || some_along m a (b + 1) else false
[@@decreases let b : int = b in let n : int = m.j.across in if 0 <= b && b < n then n - b else 0]
let[@def] rec some_code (m : map) (a : int) = if 0 <= a && a < m.j.down then some_along m a 0 || some_code m (a + 1) else false
[@@decreases let a : int = a in let n : int = m.j.down in if 0 <= a && a < n then n - a else 0]

let[@def] refused (b : bytes) (m : map) : int option =
  let j = m.j in let u = Bigint.of_int j.unit_ in
  if not (on_grid j.row j.col j.down j.across) then Some 1
  else if not (j.lands = j.down * j.across && all_in b 0 1 9 (9 + j.lands)) then Some 2
  else if not (codes_right m.tehsils) then Some 3
  else if not (Range.areas_in u m.tehsils && Range.areas_in u m.country) then Some 4
  else if not (some_code m 0) then Some 5
  else None

(* {1 The answer}  A line for each cell: its region, and 1 or 0 for India. *)

let[@def] cell_line (b : bytes) (m : map) (r : int) (c : int) : line =
  Numbers [Bigint.of_int (if land_at b m r c = 1 then region m r c else 0); (if in_india b m r c then 1Z else 0Z)]
let[@def] rec row_lines (b : bytes) (m : map) (r : int) (c : int) (rest : line list) : line list =
  if 0 <= c && c < m.j.across then cell_line b m r c :: row_lines b m r (c + 1) rest else rest
[@@decreases let c : int = c in let w : int = m.j.across in if 0 <= c && c < w then w - c else 0]
let[@def] rec all_lines (b : bytes) (m : map) (r : int) : line list = if 0 <= r && r < m.j.down then row_lines b m r 0 (all_lines b m (r + 1)) else []
[@@decreases let r : int = r in let h : int = m.j.down in if 0 <= r && r < h then h - r else 0]

let[@def] answer (b : bytes) : line list =
  match input b with
  | Unread -> [Refused 0]
  | Map m -> match refused b m with Some why -> [Refused why] | None -> all_lines b m 0
