(* The smallest squared distance, taken apart into columns and rows.

   [vertical] is the smallest squared distance within a column. With it the distance to a
   column is one sum, [across]. Between two columns the one that is nearer at some place is
   nearer at every place further to its own side. *)
open Spec
open Products

(* The number behind the name. *)
let far : {u : unit | nowhere = 4_000_000_000_000} = let _n = nowhere in ()

type natural = {n : int | 0 <= n && n <= 1_000_000}

(* {1 What the smallest is} *)

let rec (column_range @ total) (l : layer) (x : place) (y : place) (i : place) (j : natural) :
    {u : unit | 0 <= in_column l x y i j && in_column l x y i j <= nowhere} =
  in_column_def l x y i j;
  if j = 0 then () else begin
    column_range l x y i (j - 1); squared_def l x y i (j - 1); exact (x - i); exact (y - (j - 1));
    least_def (in_column l x y i (j - 1)) (squared l x y i (j - 1))
  end
[@@decreases let j : int = j in j]

let rec (smallest_range @ total) (l : layer) (x : place) (y : place) (h : natural) (i : natural) :
    {u : unit | 0 <= smallest l x y h i && smallest l x y h i <= nowhere} =
  smallest_def l x y h i;
  if i = 0 then () else begin
    smallest_range l x y h (i - 1); column_range l x y (i - 1) h;
    least_def (smallest l x y h (i - 1)) (in_column l x y (i - 1) h)
  end
[@@decreases let i : int = i in i]

let rec (column_least @ total) (l : layer) (x : int) (y : int) (i : int) (j : {j : int | 0 <= j})
    (n : {n : int | j < n}) : {u : unit | in_column l x y i n <= squared l x y i j} =
  in_column_def l x y i n; least_def (in_column l x y i (n - 1)) (squared l x y i (n - 1));
  if j = n - 1 then () else column_least l x y i j (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (smallest_least @ total) (l : layer) (x : int) (y : int) (h : int) (i : {i : int | 0 <= i})
    (n : {n : int | i < n}) : {u : unit | smallest l x y h n <= in_column l x y i h} =
  smallest_def l x y h n; least_def (smallest l x y h (n - 1)) (in_column l x y (n - 1) h);
  if i = n - 1 then () else smallest_least l x y h i (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* No "yes" pixel of the map is nearer than the smallest distance. *)
let (none_nearer @ total) (l : layer) (x : int) (y : int) (h : int) (w : int)
    (i : {i : int | 0 <= i && i < w}) (j : {j : int | 0 <= j && j < h && yes l i j}) :
    {u : unit | smallest l x y h w <= (x - i) * (x - i) + (y - j) * (y - j)} =
  smallest_least l x y h i w; column_least l x y i j h; squared_def l x y i j

type pixel = #{ column : int; line : int }

let rec (row_of @ total) (l : layer) (x : int) (y : int) (i : int)
    (n : {n : int | 0 <= n && in_column l x y i n <> nowhere}) :
    {j : int | 0 <= j && j < n && squared l x y i j = in_column l x y i n} =
  in_column_def l x y i n; least_def (in_column l x y i (n - 1)) (squared l x y i (n - 1));
  if n = 0 then 0 else if squared l x y i (n - 1) = in_column l x y i n then n - 1 else row_of l x y i (n - 1)
[@@decreases let n : int = n in n]

let rec (column_of @ total) (l : layer) (x : int) (y : int) (h : int)
    (n : {n : int | 0 <= n && smallest l x y h n <> nowhere}) :
    {i : int | 0 <= i && i < n && in_column l x y i h = smallest l x y h n} =
  smallest_def l x y h n; least_def (smallest l x y h (n - 1)) (in_column l x y (n - 1) h);
  if n = 0 then 0 else if in_column l x y (n - 1) h = smallest l x y h n then n - 1 else column_of l x y h (n - 1)
[@@decreases let n : int = n in n]

(* The smallest distance is that of a "yes" pixel, unless it is [nowhere]. *)
let (nearest @ total) (l : layer) (x : int) (y : int) (h : {h : int | 0 <= h})
    (w : {w : int | 0 <= w && smallest l x y h w <> nowhere}) :
    {p : pixel | 0 <= p.#column && p.#column < w && 0 <= p.#line && p.#line < h && yes l p.#column p.#line
      && smallest l x y h w = (x - p.#column) * (x - p.#column) + (y - p.#line) * (y - p.#line)} =
  let i = column_of l x y h w in
  let j = row_of l x y i h in
  squared_def l x y i j;
  #{ column = i; line = j }

(* {1 A column by itself} *)

let[@def] rec vertical (l : layer) (i : int) (y : int) (j : int) =
  if 0 < j then least (vertical l i y (j - 1)) (if yes l i (j - 1) then (y - (j - 1)) * (y - (j - 1)) else nowhere)
  else nowhere
[@@decreases let j : int = j in if 0 < j then j else 0]

(* The distance over [d] columns when [v] is the one within the column. *)
let[@def] across (d : int) (v : int) = if v = nowhere then nowhere else d * d + v

let rec (vertical_range @ total) (l : layer) (i : int) (y : place) (j : natural) :
    {u : unit | vertical l i y j = nowhere || (0 <= vertical l i y j && vertical l i y j <= 1_000_000_000_000)} =
  vertical_def l i y j;
  if j = 0 then () else begin
    vertical_range l i y (j - 1); exact (y - (j - 1));
    least_def (vertical l i y (j - 1)) (if yes l i (j - 1) then (y - (j - 1)) * (y - (j - 1)) else nowhere)
  end
[@@decreases let j : int = j in j]

let rec (apart @ total) (l : layer) (x : place) (y : place) (i : place) (j : natural) :
    {u : unit | in_column l x y i j = across (x - i) (vertical l i y j)} =
  in_column_def l x y i j; vertical_def l i y j; across_def (x - i) (vertical l i y j);
  if j = 0 then () else begin
    apart l x y i (j - 1); squared_def l x y i (j - 1);
    exact (x - i); exact (y - (j - 1)); vertical_range l i y (j - 1);
    across_def (x - i) (vertical l i y (j - 1));
    least_def (in_column l x y i (j - 1)) (squared l x y i (j - 1));
    least_def (vertical l i y (j - 1)) (if yes l i (j - 1) then (y - (j - 1)) * (y - (j - 1)) else nowhere)
  end
[@@decreases let j : int = j in j]

(* {1 The nearest "yes" above and below}  In rows, or [nowhere]. *)

let[@def] more (n : int) = if n = nowhere then nowhere else n + 1

let[@def] rec up (l : layer) (i : int) (y : int) =
  if 0 <= y then (if yes l i y then 0 else more (up l i (y - 1))) else nowhere
[@@decreases let y : int = y in if 0 <= y then y else -1]

let[@def] rec down (l : layer) (h : int) (i : int) (y : int) =
  if 0 <= y && y < h then (if yes l i y then 0 else more (down l h i (y + 1))) else nowhere
[@@decreases let y : int = y in let h : int = h in if 0 <= y && y < h then h - y else 0]

let rec (up_range @ total) (l : layer) (i : int) (y : {y : int | -1 <= y && y < 1_000_000}) :
    {u : unit | up l i y = nowhere || (0 <= up l i y && up l i y <= y)} =
  up_def l i y; if y < 0 then () else begin more_def (up l i (y - 1)); up_range l i (y - 1) end
[@@decreases let y : int = y in y + 1]

let rec (down_range @ total) (l : layer) (h : natural) (i : int) (y : {y : int | 0 <= y && y <= h}) :
    {u : unit | down l h i y = nowhere || (0 <= down l h i y && down l h i y < h - y)} =
  down_def l h i y; if y = h then () else begin more_def (down l h i (y + 1)); down_range l h i (y + 1) end
[@@decreases let y : int = y in let h : int = h in h - y]

(* The square of [d] rows and [n] more. *)
let[@def] off (d : int) (n : int) = if n = nowhere then nowhere else (d + n) * (d + n)

(* Within the rows before [k], the nearest to row [y] is the last. *)
let rec (above @ total) (l : layer) (i : int) (y : place) (k : {k : int | 0 <= k && k <= y + 1}) :
    {u : unit | vertical l i y k = off (y - (k - 1)) (up l i (k - 1))} =
  vertical_def l i y k; up_def l i (k - 1); off_def (y - (k - 1)) (up l i (k - 1));
  if k = 0 then () else begin
    above l i y (k - 1); more_def (up l i (k - 2)); off_def (y - (k - 2)) (up l i (k - 2));
    up_range l i (k - 2);
    least_def (vertical l i y (k - 1)) (if yes l i (k - 1) then (y - (k - 1)) * (y - (k - 1)) else nowhere);
    if up l i (k - 2) = nowhere then exact (y - (k - 1))
    else begin exact (y - (k - 1)); exact (y - (k - 2) + up l i (k - 2)); grows (y - (k - 1)) (y - (k - 2) + up l i (k - 2)) end
  end
[@@decreases let k : int = k in k]

(* From row [k] on, it is the first. *)
let rec (under @ total) (l : layer) (h : natural) (i : int) (y : place) (k : {k : int | y <= k && k <= h}) :
    {u : unit | vertical l i y h = least (vertical l i y k) (off (k - y) (down l h i k))} =
  down_def l h i k; off_def (k - y) (down l h i k);
  least_def (vertical l i y k) (off (k - y) (down l h i k));
  vertical_range l i y k;
  if k = h then () else begin
    under l h i y (k + 1); vertical_def l i y (k + 1);
    let one = (if yes l i k then (y - k) * (y - k) else nowhere) in
    least_def (vertical l i y k) one;
    least_def (vertical l i y (k + 1)) (off (k + 1 - y) (down l h i (k + 1)));
    off_def (k + 1 - y) (down l h i (k + 1)); more_def (down l h i (k + 1));
    down_range l h i (k + 1);
    next (k - y); exact (k - y); exact (y - k);
    if down l h i (k + 1) = nowhere then ()
    else begin exact (k + 1 - y + down l h i (k + 1)); grows (k - y) (k + 1 - y + down l h i (k + 1)) end
  end
[@@decreases let k : int = k in let h : int = h in h - k]

let (both_ways @ total) (l : layer) (h : natural) (i : int) (y : {y : int | 0 <= y && y < h}) :
    {u : unit | vertical l i y h = least (off 0 (up l i y)) (off 0 (down l h i y))} =
  above l i y (y + 1); under l h i y y; above l i y y;
  up_def l i y; down_def l h i y; more_def (up l i (y - 1)); up_range l i (y - 1); down_range l h i y;
  off_def 0 (up l i y); off_def 0 (down l h i y); off_def 1 (up l i (y - 1));
  least_def (vertical l i y y) (off 0 (down l h i y));
  least_def (off 0 (up l i y)) (off 0 (down l h i y));
  next 0;
  if down l h i y = nowhere then () else exact (down l h i y);
  if up l i (y - 1) = nowhere then () else exact (1 + up l i (y - 1))

(* {1 One column against another} *)

let (right_of @ total) (l : layer) (y : place) (h : natural) (x : place) (z : {z : place | x <= z}) (i : place)
    (c : {c : place | i <= c && in_column l x y c h <= in_column l x y i h}) :
    {u : unit | in_column l z y c h <= in_column l z y i h} =
  apart l x y c h; apart l x y i h; apart l z y c h; apart l z y i h;
  let v = vertical l c y h in let v' = vertical l i y h in
  across_def (x - c) v; across_def (x - i) v'; across_def (z - c) v; across_def (z - i) v';
  vertical_range l c y h; vertical_range l i y h;
  exact (x - c); exact (x - i); exact (z - c); exact (z - i);
  right x z i c

let (left_of @ total) (l : layer) (y : place) (h : natural) (x : place) (z : {z : place | z <= x}) (i : place)
    (c : {c : place | c <= i && in_column l x y c h <= in_column l x y i h}) :
    {u : unit | in_column l z y c h <= in_column l z y i h} =
  apart l x y c h; apart l x y i h; apart l z y c h; apart l z y i h;
  let v = vertical l c y h in let v' = vertical l i y h in
  across_def (x - c) v; across_def (x - i) v'; across_def (z - c) v; across_def (z - i) v';
  vertical_range l c y h; vertical_range l i y h;
  exact (x - c); exact (x - i); exact (z - c); exact (z - i);
  left x z i c

(* The winner [c] at [x] beats the first [k] columns, all to its left, at every [z] to the
   right of [x]. *)
let rec (none_left @ total) (l : layer) (y : place) (h : natural) (w : natural) (x : place)
    (z : {z : place | x <= z}) (c : {c : int | 0 <= c && c < w && in_column l x y c h = smallest l x y h w})
    (k : {k : int | 0 <= k && k <= c}) : {u : unit | in_column l z y c h <= smallest l z y h k} =
  smallest_def l z y h k; column_range l z y c h;
  if k = 0 then () else begin
    none_left l y h w x z c (k - 1); smallest_least l x y h (k - 1) w; right_of l y h x z (k - 1) c;
    least_def (smallest l z y h (k - 1)) (in_column l z y (k - 1) h)
  end
[@@decreases let k : int = k in k]

(* The winner at [x] also makes all columns to its right needless at every [z] to the left. *)
let rec (none_right @ total) (l : layer) (y : place) (h : natural) (w : natural) (x : place)
    (z : {z : place | z <= x}) (c : {c : int | 0 <= c && c < w && in_column l x y c h = smallest l x y h w})
    (k : {k : int | c < k && k <= w}) : {u : unit | smallest l z y h k = smallest l z y h (c + 1)} =
  if k = c + 1 then () else begin
    none_right l y h w x z c (k - 1); smallest_least l x y h (k - 1) w; left_of l y h x z (k - 1) c;
    smallest_def l z y h k; smallest_least l z y h c (k - 1);
    least_def (smallest l z y h (k - 1)) (in_column l z y (k - 1) h)
  end
[@@decreases let k : int = k in k]
