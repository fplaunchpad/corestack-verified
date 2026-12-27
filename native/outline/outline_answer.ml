(* What the program answers for an outline, and when the answer is right. *)
open Outline_spec

(* The columns from [from] up to and without [upto]. *)
type span = { from : int; upto : int }

type spans = span list

let[@def] rec member (s : spans) (c : int) =
  match s with [] -> false | p :: rest -> (p.from <= c && c < p.upto) || member rest c

(* The pixels of an outline: [height] rows of [width] columns of the grid, the first of them
   row [row] and column [col], and the spans of each row, in columns of the grid. *)
type window = { row : int; col : int; height : int; width : int; rows : spans list }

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

(* Each span has a column, the first one ends at [upto] or before, each other one ends
   before the one that precedes it in the list begins, and none begins before [from]. *)
let[@def] rec in_order (s : spans) (from : int) (upto : int) =
  match s with
  | [] -> true
  | p :: rest -> from <= p.from && p.from < p.upto && p.upto <= upto && in_order rest from (p.from - 1)

(* The spans of the [height] rows from row [row] on. *)
let[@def] rec rows_right (g : grid) (region : region) (rows : spans list) (row : int) (col : int) (height : int) (width : int) =
  match rows with
  | [] -> height = 0
  | s :: rest -> 0 < height && row_right g region s row col width && in_order s col (col + width)
    && rows_right g region rest (row + 1) col (height - 1) width

let[@def] window_right (g : grid) (region : region) (w : window) =
  0 <= w.width && w.width <= 40_000 && 0 <= w.height && w.height <= 40_000
  && -999_999_999_999 < w.row && w.row <= 999_999_999_999 && w.row + w.height <= 999_999_999_999
  && -999_999_999_999 < w.col && w.col <= 999_999_999_999 && w.col + w.width <= 999_999_999_999
  && all_framed g w.row w.col w.height w.width (corners region)
  && rows_right g region w.rows w.row w.col w.height w.width

(* Without its first or last row or column the window loses a corner. *)
let[@def] smallest (g : grid) (region : region) (w : window) =
  match corners region with
  | [] -> w.height = 0 && w.width = 0
  | ps -> all_framed g (w.row + 1) w.col (w.height - 1) w.width ps = false && all_framed g w.row w.col (w.height - 1) w.width ps = false
    && all_framed g w.row (w.col + 1) w.height (w.width - 1) ps = false && all_framed g w.row w.col w.height (w.width - 1) ps = false

let[@def] rec row_at (rows : spans list) (i : int) : spans =
  match rows with [] -> [] | s :: rest -> if i = 0 then s else row_at rest (i - 1)

(* The window has the pixel in row [r] and column [c]. *)
let[@def] has (w : window) (r : int) (c : int) =
  w.row <= r && r < w.row + w.height && w.col <= c && c < w.col + w.width && member (row_at w.rows (r - w.row)) c

(* {1 Answers} *)

(* A refusal names one or two corners. With two there is the first column that the one needs,
   whose centre is not west of it, and the other corner is east of the centre 40,000 columns
   further on. So a window with both has at least 40,001 columns. The same for rows. *)
type answer =
  | Outline of window
  | Too_wide of point * int * point
  | Too_high of point * int * point
  | Too_far of point

(* The corner is a million million pixels from the start of the grid, or nearly. *)
let[@def] far (g : grid) (p : point) =
  p.x <= centre_x g (-999_999_999_999) || centre_x g 999_999_999_999 < p.x
  || p.y <= centre_y g 999_999_999_999 || centre_y g (-999_999_999_999) < p.y

let[@def] right (g : grid) (region : region) (a : answer) =
  match a with
  | Outline w -> window_right g region w && smallest g region w
  | Too_wide (p, c, q) -> is_among p (corners region) && is_among q (corners region)
    && -999_999_999_999 < c && c <= 999_999_999_999 && p.x <= centre_x g c && centre_x g (c + 40_000) < q.x
  | Too_high (p, r, q) -> is_among p (corners region) && is_among q (corners region)
    && -999_999_999_999 < r && r <= 999_999_999_999 && centre_y g r < p.y && q.y <= centre_y g (r + 40_000)
  | Too_far p -> is_among p (corners region) && far g p

(* Being named: a corner of a list is one of its first corners or of the others, and the one
   of a list of one is that corner. *)
let rec (named @ total) (p : point) (a : point list) (b : point list) (q : point) :
    {u : unit | is_among p (both a b) = (is_among p a || is_among p b) && is_among p [q] = (p.x = q.x && p.y = q.y)} =
  let none : point list = [] in
  is_among_def p [q]; is_among_def p none; both_def a b; is_among_def p a; is_among_def p (both a b);
  match a with [] -> () | _ :: rest -> named p rest b q
