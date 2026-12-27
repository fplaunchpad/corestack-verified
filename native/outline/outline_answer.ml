(* What the program answers for an outline, and when the answer is right. *)
open Outline_spec

(* The columns from [from] up to and without [upto]. *)
type span = { from : int; upto : int }

type spans = span list

let[@def] rec member (s : spans) (c : int) =
  match s with [] -> false | p :: rest -> (p.from <= c && c < p.upto) || member rest c

(* The pixels of an outline: a part of the grid that starts in row [row] and column [col],
   and the spans of each of its rows, in columns of the grid. *)
type window = { row : int; col : int; width : int; rows : spans iarray }

(* {1 The corners} *)

let[@def] rec both (a : point list) (b : point list) : point list =
  match a with [] -> b | p :: rest -> p :: both rest b

let[@def] rec part_corners (part : part) : point list =
  match part with [] -> [] | ring :: rest -> both ring (part_corners rest)

let[@def] rec corners (region : region) : point list =
  match region with [] -> [] | part :: rest -> both (part_corners part) (corners rest)

let[@def] rec is_among (p : point) (ps : point list) =
  match ps with [] -> false | q :: rest -> (p.x = q.x && p.y = q.y) || is_among p rest

(* {1 A right window} *)

(* No centre west of the window is east of the corner, or level with it; and so on for the
   other three sides. *)
let[@def] framed (g : grid) (row : int) (col : int) (height : int) (width : int) (p : point) =
  p.y <= centre_y g (row - 1) && centre_y g (row + height) < p.y
  && centre_x g (col - 1) < p.x && p.x <= centre_x g (col + width)

let[@def] rec all_framed (g : grid) (row : int) (col : int) (height : int) (width : int) (ps : point list) =
  match ps with [] -> true | p :: rest -> framed g row col height width p && all_framed g row col height width rest

(* The spans have the pixels of row [r] in the [n] columns from [col] on. *)
let[@def] rec row_right (g : grid) (region : region) (s : spans) (r : int) (col : int) (n : int) =
  if 0 < n then
    member s (col + (n - 1)) = belongs g region r (col + (n - 1)) && row_right g region s r col (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] row_at (rows : spans iarray) (i : int) : spans =
  if 0 <= i && i < Iarray.length rows then
    let j : {i : int | 0 <= i && i < Iarray.length rows} = i in
    Iarray.Refined.get rows j
  else []

(* The first [n] rows are right. The first of them is row [row] of the grid. *)
let[@def] rec rows_right (g : grid) (region : region) (rows : spans iarray) (row : int) (col : int) (width : int) (n : int) =
  if 0 < n && n <= Iarray.length rows then
    row_right g region (row_at rows (n - 1)) (row + (n - 1)) col width && rows_right g region rows row col width (n - 1)
  else n = 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] window_right (g : grid) (region : region) (w : window) =
  0 <= w.width && w.width <= 40_000 && Iarray.length w.rows <= 40_000
  && -1_000_000_000_000 <= w.row && w.row <= 1_000_000_000_000 && w.row + Iarray.length w.rows <= 1_000_000_000_000
  && -1_000_000_000_000 <= w.col && w.col <= 1_000_000_000_000 && w.col + w.width <= 1_000_000_000_000
  && all_framed g w.row w.col (Iarray.length w.rows) w.width (corners region)
  && rows_right g region w.rows w.row w.col w.width (Iarray.length w.rows)

(* The window has the pixel in row [r] and column [c]. *)
let[@def] has (w : window) (r : int) (c : int) =
  w.row <= r && r < w.row + Iarray.length w.rows && w.col <= c && c < w.col + w.width
  && member (row_at w.rows (r - w.row)) c

(* {1 Answers} *)

type answer =
  | Outline of window
  | Too_wide of point * point  (* more than 40,000 columns lie between these corners *)
  | Too_high of point * point  (* more than 40,000 rows do *)
  | Too_far of point           (* 999,999,999,999 pixels or more from pixel (0, 0) *)

(* The corner is far from the start of the grid. *)
let[@def] far (g : grid) (p : point) =
  p.x <= centre_x g (-999_999_999_999) || centre_x g 999_999_999_999 < p.x
  || p.y <= centre_y g 999_999_999_999 || centre_y g (-999_999_999_999) < p.y

let[@def] right (g : grid) (region : region) (a : answer) =
  match a with
  | Outline w -> window_right g region w
  | Too_wide (p, q) -> is_among p (corners region) && is_among q (corners region)
    && Bigint.( > ) (Bigint.sub q.x p.x) (Bigint.mul 80_000Z g.half_width)
  | Too_high (p, q) -> is_among p (corners region) && is_among q (corners region)
    && Bigint.( > ) (Bigint.sub q.y p.y) (Bigint.mul 80_000Z g.half_height)
  | Too_far p -> is_among p (corners region) && far g p
