(* Program A: the forest maps on the new grid. Definition. Sections 2 to 6 of the rule.

   A file begins with 21 numbers of 8 bytes. In this order: [kind], which is 1 for degrees and 2 for metres; H; W; x0; y0; dx; dy; regrown;
   border; blank; share; and for each of the maps inside, division, s1, s2 and s3 its rows and its columns. Then come these five maps, row
   after row from the north, with 4 bytes for each pixel. *)
open Bytes_spec
open Walk_spec

(* {1 The numbers of a file} *)

let[@def] number (b : bytes) (k : int) = large b (8 * k)
let[@def] kind (b : bytes) = number b 0
let[@def] rows (b : bytes) = number b 1
let[@def] cols (b : bytes) = number b 2
let[@def] west (b : bytes) = number b 3
let[@def] north (b : bytes) = number b 4
let[@def] wide (b : bytes) = number b 5
let[@def] tall (b : bytes) = number b 6
let[@def] regrown (b : bytes) = number b 7
let[@def] border (b : bytes) = number b 8
let[@def] blank (b : bytes) = number b 9
let[@def] share (b : bytes) = number b 10
(* The rows and the columns of map [m]: 0 is inside, 1 division, 2 to 4 are s1 to s3. *)
let[@def] map_rows (b : bytes) (m : int) = number b (11 + 2 * m)
let[@def] map_cols (b : bytes) (m : int) = number b (12 + 2 * m)

let[@def] whole (v : Bigint.t) : int = match Bigint.to_int_opt v with Some v -> v | None -> -1
(* The place of row [r] and column [c] in a map with [w] columns, and the number of pixels of the source. *)
let[@def] spot (w : int) (r : int) (c : int) = whole (Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) (Bigint.of_int w)) (Bigint.of_int c))
let[@def] pixels (b : bytes) = spot (cols b) (rows b) 0
(* The pixels of the first [m] maps. *)
let[@def] before (m : int) (n : int) = if m = 0 then 0 else if m = 1 then n else if m = 2 then 2 * n else if m = 3 then 3 * n else if m = 4 then 4 * n else 5 * n
(* The number at place [p] of map [m]. *)
let[@def] cell (b : bytes) (m : int) (p : int) = small b (168 + 4 * (before m (pixels b) + p))

(* {1 What is refused, section 9} *)

module Side = struct
  open Bigint
  (* 180 and 60 degrees in units of 1 / 10^15 of a degree. *)
  let[@def] right (b : bytes) =
    -180_000_000_000_000_000Z <= of_int (west b) && of_int (north b) <= 60_000_000_000_000_000Z
    && of_int (west b) + of_int (cols b) * of_int (wide b) <= 180_000_000_000_000_000Z
    && -60_000_000_000_000_000Z <= of_int (north b) - of_int (rows b) * of_int (tall b)
end

let[@def] size_right (b : bytes) (m : int) = map_rows b m = rows b && map_cols b m = cols b
let[@def] length_right (b : bytes) = Iarray.length b = 168 + 4 * before 5 (pixels b)

let[@def] allowed (m : int) (v : int) = if m = 0 then v = 0 || v = 1 else if m = 1 then 0 <= v && v <= 999 else -1 <= v && v <= 1
(* The first [n] pixels of map [m]. *)
let[@def] rec map_right (b : bytes) (m : int) (n : int) = if 0 < n then allowed m (cell b m (n - 1)) && map_right b m (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The two directions of the source grid. *)
let[@def] down_axis (b : bytes) : Axis_spec.axis = if kind b = 1 then Axis_spec.Rows (north b, tall b) else Axis_spec.Metres (tall b)
let[@def] across_axis (b : bytes) : Axis_spec.axis = if kind b = 1 then Axis_spec.Columns (wide b) else Axis_spec.Metres (wide b)
let[@def] new_rows (b : bytes) : Bigint.t = Axis_spec.side (down_axis b) (rows b)
let[@def] new_cols (b : bytes) : Bigint.t = Axis_spec.side (across_axis b) (cols b)
let[@def] grid_right (b : bytes) = Bigint.( <= ) (Bigint.( * ) (new_rows b) (new_cols b)) 16_777_216Z

(* The reasons, from the first that is looked at to the last. [Short] and [Length] speak of the file and not of the rule. *)
type reason =
  | Short          (* fewer than 21 numbers *)
  | Kind | Rows | Columns | Width | Height
  | Sides
  | Regrown | Border | Blank | Share
  | Size of int    (* the rows or the columns of this map *)
  | Length         (* the file does not have as many bytes as five maps *)
  | Value of int   (* a number of this map *)
  | Too_many

let[@def] yes_no (v : int) = v = 0 || v = 1
let[@def] refused_maps (b : bytes) : reason option =
  if not (map_right b 0 (pixels b)) then Some (Value 0)
  else if not (map_right b 1 (pixels b)) then Some (Value 1)
  else if not (map_right b 2 (pixels b)) then Some (Value 2)
  else if not (map_right b 3 (pixels b)) then Some (Value 3)
  else if not (map_right b 4 (pixels b)) then Some (Value 4)
  else if not (grid_right b) then Some Too_many
  else None
let[@def] refused (b : bytes) : reason option =
  if Iarray.length b < 168 then Some Short
  else if not (kind b = 1 || kind b = 2) then Some Kind
  else if not (1 <= rows b && rows b <= 1_000_000) then Some Rows
  else if not (1 <= cols b && cols b <= 1_000_000) then Some Columns
  else if not (1 <= wide b && (kind b = 1 || wide b <= 1_000_000)) then Some Width
  else if not (1 <= tall b && (kind b = 1 || tall b <= 1_000_000)) then Some Height
  else if kind b = 1 && not (Side.right b) then Some Sides
  else if not (yes_no (regrown b)) then Some Regrown
  else if not (yes_no (border b)) then Some Border
  else if not (yes_no (blank b)) then Some Blank
  else if not (1 <= share b && share b <= 1_000) then Some Share
  else if not (size_right b 0) then Some (Size 0)
  else if not (size_right b 1) then Some (Size 1)
  else if not (size_right b 2) then Some (Size 2)
  else if not (size_right b 3) then Some (Size 3)
  else if not (size_right b 4) then Some (Size 4)
  else if not (length_right b) then Some Length
  else refused_maps b

(* {1 The maps on the new grid, sections 3 and 4} *)

(* The new grid has [h] rows and [d] columns. [from_rows] and [from_cols] have the source row and column of each of them. *)
type grid = { h : int; d : int; from_rows : int iarray; from_cols : int iarray }
(* A file and a grid. It is there for the proof alone. *)
type frame = { b : bytes; g : grid }

let[@def] grid_from (f : frame) =
  let b = f.b in let g = f.g in
  Bigint.of_int g.h = new_rows b && Bigint.of_int g.d = new_cols b && Iarray.length g.from_rows = g.h && Iarray.length g.from_cols = g.d
  && Fill.every (Axis_spec.is_from { a = down_axis b; n = rows b }) g.from_rows 0 g.h && Fill.every (Axis_spec.is_from { a = across_axis b; n = cols b }) g.from_cols 0 g.d
let[@def] grid_sure (f : frame) : bool =
  let b = f.b in let g = f.g in
  Axis_spec.side_sure (down_axis b) (rows b) && Axis_spec.side_sure (across_axis b) (cols b)
  && Axis_spec.sources_sure (down_axis b) (rows b) g.from_rows g.h && Axis_spec.sources_sure (across_axis b) (cols b) g.from_cols g.d

(* The number of map [m] in new row [r] and column [c]. Without a source, inside and division are 0 and the states are not known. *)
let[@def] taken (f : frame) (m : int) (r : int) (c : int) =
  let y = at f.g.from_rows r in let x = at f.g.from_cols c in
  if y = -1 || x = -1 then (if m = 0 || m = 1 then 0 else -1) else cell f.b m (spot (cols f.b) y x)

let[@def] both (a : int) (b : int) = if a = 0 || b = 0 then 0 else if a = -1 || b = -1 then -1 else 1
(* The state of year [y], 1 to 3, by step 1: forest counts only if it was forest in all years before, unless [regrown] is 1. *)
let[@def] counted (regrown : int) (s1 : int) (s2 : int) (s3 : int) (y : int) =
  if y = 1 then s1 else if y = 2 then (if regrown = 1 then s2 else both s1 s2) else if regrown = 1 then s3 else both (both s1 s2) s3
let[@def] state (f : frame) (y : int) (r : int) (c : int) = counted (regrown f.b) (taken f 2 r c) (taken f 3 r c) (taken f 4 r c) y

(* From the state [a] to the state [b]: 1 loss, -1 gain, 0 the same, 2 not known. *)
let[@def] change (a : int) (b : int) = if a = -1 || b = -1 then 2 else if a = 1 && b = 0 then 1 else if a = 0 && b = 1 then -1 else 0
let[@def] loss (change : int) = if change = 1 then 1 else if change = 2 then -1 else 0
let[@def] gain (change : int) = if change = -1 then 1 else if change = 2 then -1 else 0

(* {1 Distances, section 5} *)

let[@def] is_edge (border : int) (blank : int) (inside : int) (state : int) = (border = 1 && inside = 0) || state = 0 || (blank = 1 && state = -1)
let[@def] edge (f : frame) (y : int) (r : int) (c : int) = is_edge (border f.b) (blank f.b) (taken f 0 r c) (state f y r c)

(* A map with 1 for the edge pixels of year [y] and 0 for the others. *)
type year = { f : frame; y : int }
type line = { of_year : year; r : int }
let[@def] is_mark (x : line) (c : int) (v : int) = v = (if edge x.of_year.f x.of_year.y x.r c then 1 else 0)
let[@def] is_mark_row (x : year) (r : int) (l : int iarray) = Iarray.length l = x.f.g.d && Fill.every (is_mark { of_year = x; r }) l 0 x.f.g.d
let[@def] marks_right (x : year) (l : Near_spec.layer) = Iarray.length l = x.f.g.h && Fill.every (is_mark_row x) l 0 x.f.g.h

(* The largest whole [v] with v^2 <= 625 m. *)
module Root = struct
  open Bigint
  let[@def] right (m : int) (v : int) = Stdlib.( <= ) 0 v && of_int v * of_int v <= 625Z * of_int m && 625Z * of_int m < (of_int v + 1Z) * (of_int v + 1Z)
end

(* [v] is the distance of the pixel in row [r] and column [c]. [l] marks the edge pixels of the year. *)
let[@def] distance_right (f : frame) (l : Near_spec.layer) (y : int) (r : int) (c : int) (v : int) =
  if edge f y r c then v = 0
  else if state f y r c = -1 then v = -1
  else begin
    let m = Near_spec.smallest l c r f.g.h f.g.d in
    if m = Near_spec.nowhere then v = -1 else Root.right m v end
type marked = { x : year; l : Near_spec.layer }
(* The pixels are numbered row after row. *)
let[@def] is_distance (z : marked) (p : int) (v : int) = distance_right z.x.f z.l z.x.y (row z.x.f.g.d p) (col z.x.f.g.d p) v
let[@def] places (g : grid) = spot g.d g.h 0
let[@def] distances_right (z : marked) (t : int iarray) = marks_right z.x z.l && Iarray.length t = places z.x.f.g && Fill.every (is_distance z) t 0 (places z.x.f.g)

(* {1 The threshold, section 6} *)

(* Pixel [p] is inside, forest in the first year and no forest in the third. *)
let[@def] lost (f : frame) (p : int) = let r = row f.g.d p in let c = col f.g.d p in taken f 0 r c = 1 && state f 1 r c = 1 && state f 3 r c = 0
(* Of the first [n] pixels: how many are lost, how many of these have a distance below [x], and the smallest of their distances. [t] has the
   distances of the first year. *)
let[@def] rec losses (f : frame) (n : int) : int = if 0 < n then losses f (n - 1) + (if lost f (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec nearer (f : frame) (t : int iarray) (x : int) (n : int) : int =
  if 0 < n then nearer f t x (n - 1) + (if lost f (n - 1) && at t (n - 1) < x then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec least (f : frame) (t : int iarray) (n : int) : int =
  if 0 < n then (if lost f (n - 1) && (losses f (n - 1) = 0 || at t (n - 1) < least f t (n - 1)) then at t (n - 1) else least f t (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [Within] has the smallest distance, the number of the bin and the threshold. No distance on such a grid is above 600,000,000 m, so no bin
   after number 24,000,000 holds a loss. *)
type limit = No_loss | No_edge | Within of int * int * int
(* The bins 0 to [k] hold the share. *)
let[@def] enough (f : frame) (t : int iarray) (low : int) (k : int) =
  let n = places f.g in 1000 * nearer f t (low + 25 * (k + 1)) n >= share f.b * losses f n
let[@def] limit_right (f : frame) (t : int iarray) (l : limit) =
  let n = places f.g in
  match l with
  | No_loss -> losses f n = 0
  | No_edge -> 0 < losses f n && least f t n = -1
  | Within (low, k, v) -> 0 < losses f n && low = least f t n && 0 <= low && 0 <= k && k <= 24_000_000 && enough f t low k && (k = 0 || not (enough f t low (k - 1))) && v = low + 25 * k + 12

(* {1 Answers} *)

(* [mark1] to [mark3] are the edge pixels, [far1] to [far3] the distances. *)
type made = { grid : grid; sure : bool; far1 : int iarray; far2 : int iarray; far3 : int iarray; limit : limit;
              mark1 : Near_spec.layer @@ ghost; mark2 : Near_spec.layer @@ ghost; mark3 : Near_spec.layer @@ ghost }
type answer = Refused of reason | Made of made

let[@def] made_right (b : bytes) (m : made) : bool @ ghost = ghost_ (
  let f = { b; g = m.grid } in
  grid_from f && m.sure = grid_sure f
  && distances_right { x = { f; y = 1 }; l = m.mark1 } m.far1 && distances_right { x = { f; y = 2 }; l = m.mark2 } m.far2 && distances_right { x = { f; y = 3 }; l = m.mark3 } m.far3
  && limit_right f m.far1 m.limit)
let[@def] right (b : bytes) (a : answer) : bool @ ghost = ghost_ (
  match refused b, a with
  | Some why, Refused said -> why === said
  | None, Made m -> made_right b m
  | _ -> false)

(* {1 What is written} *)

(* The change, the loss and the gain of a period, one byte each, before [after]. *)
let[@def] period (a : int) (b : int) (after : int list) = let v = change a b in one v (one (loss v) (one (gain v) after))
(* The periods first to second, second to third and first to third year. *)
let[@def] periods (s1 : int) (s2 : int) (s3 : int) (after : int list) = period s1 s2 (period s2 s3 (period s1 s3 after))
(* The 41 bytes of the pixel in row [r] and column [c]: inside, division with 4 bytes, the states as given, the states by step 1, the periods of
   both, and the three distances with 4 bytes each. *)
let[@def] pixel_bytes (f : frame) (r : int) (c : int) (d1 : int) (d2 : int) (d3 : int) : int list =
  let s1 = taken f 2 r c in let s2 = taken f 3 r c in let s3 = taken f 4 r c in
  let t1 = state f 1 r c in let t2 = state f 2 r c in let t3 = state f 3 r c in
  one (taken f 0 r c) (four (taken f 1 r c) (one s1 (one s2 (one s3 (one t1 (one t2 (one t3 (periods s1 s2 s3 (periods t1 t2 t3 (four d1 (four d2 (four d3 []))))))))))))
(* OUT has the source row of each new row, the source column of each new column, and then the pixels. This is part [k] of it. *)
let[@def] part (b : bytes) (m : made) (k : int) : int list =
  let g = m.grid in
  if k < g.h then four (at g.from_rows k) []
  else if k < g.h + g.d then four (at g.from_cols (k - g.h)) []
  else let p = k - g.h - g.d in pixel_bytes { b; g } (row g.d p) (col g.d p) (at m.far1 p) (at m.far2 p) (at m.far3 p)
let[@def] parts (m : made) = m.grid.h + m.grid.d + places m.grid

(* The page, as the codes of its characters. *)
let[@def] map_name (m : int) : int list =
  if m = 0 then [105; 110; 115; 105; 100; 101]  (* inside *)
  else if m = 1 then [100; 105; 118; 105; 115; 105; 111; 110]  (* division *)
  else if m = 2 then [115; 49]  (* s1 *)
  else if m = 3 then [115; 50]  (* s2 *)
  else [115; 51]  (* s3 *)
let[@def] name (why : reason) : int list =
  match why with
  | Short -> [108; 101; 110; 103; 116; 104]  (* length *)
  | Kind -> [107; 105; 110; 100]  (* kind *)
  | Rows -> [114; 111; 119; 115]  (* rows *)
  | Columns -> [99; 111; 108; 117; 109; 110; 115]  (* columns *)
  | Width -> [119; 105; 100; 116; 104]  (* width *)
  | Height -> [104; 101; 105; 103; 104; 116]  (* height *)
  | Sides -> [115; 105; 100; 101; 115]  (* sides *)
  | Regrown -> [114; 101; 103; 114; 111; 119; 110]  (* regrown *)
  | Border -> [98; 111; 114; 100; 101; 114]  (* border *)
  | Blank -> [98; 108; 97; 110; 107]  (* blank *)
  | Share -> [115; 104; 97; 114; 101]  (* share *)
  | Length -> [108; 101; 110; 103; 116; 104]  (* length *)
  | Too_many -> [112; 105; 120; 101; 108; 115]  (* pixels *)
  | Size m -> Words.append [115; 105; 122; 101; 32] (map_name m)
  | Value m -> Words.append [118; 97; 108; 117; 101; 32] (map_name m)
let[@def] limit_line (l : limit) : int list =
  match l with
  | No_loss -> [110; 111; 32; 108; 111; 115; 115; 10]  (* no loss *)
  | No_edge -> [110; 111; 32; 101; 100; 103; 101; 10]  (* no edge *)
  | Within (_, _, v) -> Words.append [116; 104; 114; 101; 115; 104; 111; 108; 100; 32] (Digits.written (Bigint.of_int v) [10])  (* threshold *)
let[@def] sure_line (sure : bool) (after : int list) : int list =
  Words.append (if sure then [115; 117; 114; 101; 32; 116; 114; 117; 101; 10] else [115; 117; 114; 101; 32; 102; 97; 108; 115; 101; 10]) after  (* sure true, sure false *)
let[@def] page (a : answer) : int list =
  match a with
  | Refused why -> Words.append [114; 101; 102; 117; 115; 101; 100; 32] (Words.append (name why) [10])
  | Made m -> Words.append [109; 97; 100; 101; 32] (Digits.written (Bigint.of_int m.grid.h) (32 :: Digits.written (Bigint.of_int m.grid.d) (10 :: sure_line m.sure (limit_line m.limit))))
