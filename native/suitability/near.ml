(* The nearest "yes" pixel of every pixel, fast.

   Down the rows and back up, each column carries the number of rows to its nearest "yes"
   above and below. Then each row is solved by itself. The column of the nearest pixel moves
   to the right with the place, so the middle place is tried against all columns, and its
   winner halves the work on both sides. A row of [w] places takes about [w log w] steps,
   however far the nearest pixel is. *)
open Spec
open Products
open Near_laws
open Borrow_iarray

let far : {u : unit | nowhere = 4_000_000_000_000} = let _n = nowhere in ()

(* {1 Which places are wanted}  Each one of the map, or the centre of every three by three. *)

type zoom = Each | Third

let[@def transparent] centre (z : zoom) (k : int) = match z with Each -> k | Third -> 3 * k + 1

(* Rows or columns of the map for [n] wanted ones. *)
let[@def transparent] size (z : zoom) (n : int) = match z with Each -> n | Third -> 3 * n

(* {1 Up and down} *)

let[@def] up_at (l : layer) (y : int) (i : int) (v : int) = v = up l i y
let[@def] down_at (l : layer) (h : int) (y : int) (i : int) (v : int) = v = down l h i y

type line = int iarray

let (above_row @ total) (l : layer) (w : natural) (y : {y : int | -1 <= y && y < 1_000_000})
    (r : {r : line | Iarray.length r = w && Fill.every (up_at l y) r 0 w}) :
    {r : line | Iarray.length r = w && Fill.every (up_at l (y + 1)) r 0 w} =
  Fill.tabulate (up_at l (y + 1)) w (fun i ->
    let u = Iarray.Refined.get r i in
    ghost_ (Fill.every_at (up_at l y) r i 0 w; up_at_def l y i u; up_def l i (y + 1));
    let v = if yes l i (y + 1) then 0 else more u in
    ghost_ (up_at_def l (y + 1) i v);
    v) r

let (below_row @ total) (l : layer) (h : natural) (w : natural) (y : {y : int | 0 <= y && y < h})
    (r : {r : line | Iarray.length r = w && Fill.every (down_at l h (y + 1)) r 0 w}) :
    {r : line | Iarray.length r = w && Fill.every (down_at l h y) r 0 w} =
  Fill.tabulate (down_at l h y) w (fun i ->
    let u = Iarray.Refined.get r i in
    ghost_ (Fill.every_at (down_at l h (y + 1)) r i 0 w; down_at_def l h (y + 1) i u; down_def l h i y);
    let v = if yes l i y then 0 else more u in
    ghost_ (down_at_def l h y i v);
    v) r

(* {1 One row} *)

let[@def] vertical_at (l : layer) (y : int) (h : int) (i : int) (v : int) = v = vertical l i y h

let (columns @ total) (l : layer) (h : natural) (w : natural) (y : {y : int | 0 <= y && y < h})
    (a : {r : line | Iarray.length r = w && Fill.every (up_at l y) r 0 w})
    (b : {r : line | Iarray.length r = w && Fill.every (down_at l h y) r 0 w}) :
    {r : line | Iarray.length r = w && Fill.every (vertical_at l y h) r 0 w} =
  Fill.tabulate (vertical_at l y h) w (fun i ->
    let u = Iarray.Refined.get a i in
    let d = Iarray.Refined.get b i in
    ghost_ (Fill.every_at (up_at l y) a i 0 w; up_at_def l y i u;
            Fill.every_at (down_at l h y) b i 0 w; down_at_def l h y i d; both_ways l h i y);
    let v = least (off 0 u) (off 0 d) in
    ghost_ (vertical_at_def l y h i v);
    v) a

type found = #{ at : int; value : int }

(* The smallest over the columns from [cl] to [ch]. [b] is the smallest so far, in column [c]. *)
let rec (scan @ total) (l : layer) (h : natural) (w : natural) (y : {y : int | 0 <= y && y < h})
    (v : {r : line | Iarray.length r = w && Fill.every (vertical_at l y h) r 0 w}) (x : {x : int | 0 <= x && x < w})
    (cl : {c : int | 0 <= c}) (ch : {c : int | cl <= c && c < w}) (i : {i : int | cl < i && i <= ch + 1})
    (c : {c : int | cl <= c && c < i}) (b : {b : int | b = in_column l x y c h && b = smallest l x y h i}) :
    {f : found | cl <= f.#at && f.#at <= ch && f.#value = in_column l x y f.#at h
      && f.#value = smallest l x y h (ch + 1)} =
  if i = ch + 1 then #{ at = c; value = b }
  else begin
    let t = across (x - i) (Iarray.Refined.get v i) in
    ghost_ (Fill.every_at (vertical_at l y h) v i 0 w; vertical_at_def l y h i (Iarray.Refined.get v i);
            apart l x y i h; smallest_def l x y h (i + 1);
            least_def (smallest l x y h i) (in_column l x y i h));
    if t < b then scan l h w y v x cl ch (i + 1) i t else scan l h w y v x cl ch (i + 1) c b
  end
[@@decreases let i : int = i in let ch : int = ch in ch + 1 - i]

(* Place [k] of the answers holds the smallest squared distance from its centre. *)
let[@def] nearest_at (z : zoom) (l : layer) (h : int) (w : int) (y : int) (k : int) (v : int) =
  v = smallest l (centre z k) y h w

(* Fills the places from [lo] to [hi - 1], when those from [hi] on are done. Only the columns
   from [cl] to [ch] can win here: [cl] is the winner of the place before [lo] and [ch] that
   of place [hi], or they are the first and the last column. *)
let rec (solve @ total) (z : zoom) (l : layer) (h : natural) (n : natural) (w : {w : natural | w = size z n})
    (y : {y : int | 0 <= y && y < h})
    (v : {r : line | Iarray.length r = w && Fill.every (vertical_at l y h) r 0 w})
    (lo : {k : int | 0 <= k && k <= n}) (hi : {k : int | lo <= k && k <= n})
    (cl : {c : int | 0 <= c && c <= w
      && (c = 0 || (0 < lo && c < w && in_column l (centre z (lo - 1)) y c h = smallest l (centre z (lo - 1)) y h w))})
    (ch : {c : int | cl <= c + 1 && c < w && (lo = hi || cl <= c)
      && (c = w - 1 || (hi < n && 0 <= c && in_column l (centre z hi) y c h = smallest l (centre z hi) y h w))})
    (a : {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n
      && Fill.every (nearest_at z l h w y) (Owned_array.contents a) hi n} @ unique) :
    {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n
      && Fill.every (nearest_at z l h w y) (Owned_array.contents a) lo n} @ unique =
  if lo = hi then a
  else begin
    let m = lo + Int.Refined.div (hi - lo) 2 in
    let x = centre z m in
    let first = across (x - cl) (Iarray.Refined.get v cl) in
    ghost_ (Fill.every_at (vertical_at l y h) v cl 0 w; vertical_at_def l y h cl (Iarray.Refined.get v cl);
            apart l x y cl h; smallest_def l x y h (cl + 1); least_def (smallest l x y h cl) (in_column l x y cl h);
            column_range l x y cl h; smallest_def l x y h 0;
            if cl = 0 then () else none_left l y h w (centre z (lo - 1)) x cl cl);
    let f = scan l h w y v x cl ch (cl + 1) cl first in
    ghost_ (if ch = w - 1 then () else none_right l y h w (centre z hi) x ch w;
            nearest_at_def z l h w y m f.#value);
    let a = solve z l h n w y v (m + 1) hi f.#at ch a in
    let a = Fill.put (nearest_at z l h w y) n m a f.#value in
    solve z l h n w y v lo m cl f.#at a
  end
[@@decreases let hi : int = hi in let lo : int = lo in hi - lo]

let (one_row @ total) (z : zoom) (l : layer) (h : natural) (n : natural) (w : {w : natural | w = size z n})
    (y : {y : int | 0 <= y && y < h})
    (a : {r : line | Iarray.length r = w && Fill.every (up_at l y) r 0 w})
    (b : {r : line | Iarray.length r = w && Fill.every (down_at l h y) r 0 w})
    (r : {r : line | Iarray.length r = n}) :
    {r : line | Iarray.length r = n && Fill.every (nearest_at z l h w y) r 0 n} =
  let v = columns l h w y a b in
  ghost_ (Fill.every_def (nearest_at z l h w y) r n n);
  if n = 0 then r
  else Owned_array.into_iarray (solve z l h n w y v 0 n 0 (w - 1) (Owned_array.of_iarray r))

(* {1 All rows} *)

(* The answers of row [k]. *)
let[@def] row_near (z : zoom) (l : layer) (h : int) (n : int) (w : int) (k : int) (r : line) =
  Iarray.length r = n && Fill.every (nearest_at z l h w (centre z k)) r 0 n

type walked = { rows : line Owned_array.t; below : line @@ aliased }

(* Arrays of the right length to start from. *)
type start = { answers : line; wide : line; all : line iarray }

(* The wanted rows from [k] on. [above] belongs to the row of the map before them, and the
   walk hands back [below] for their first row. Going there the rows above are made, and
   coming back the rows below. *)
let rec (walk @ total) (z : zoom) (l : layer) (m : natural) (h : {h : natural | h = size z m}) (n : natural)
    (w : {w : natural | w = size z n})
    (s : {s : start | Iarray.length s.answers = n && Iarray.length s.wide = w && Iarray.length s.all = m})
    (k : {k : int | 0 <= k && k <= m})
    (above : {r : line | Iarray.length r = w && Fill.every (up_at l (size z k - 1)) r 0 w}) :
    {r : walked | Iarray.length (Owned_array.contents r.rows) = m
      && Fill.every (row_near z l h n w) (Owned_array.contents r.rows) k m
      && Iarray.length r.below = w && Fill.every (down_at l h (size z k)) r.below 0 w} @ unique =
  if k = m then begin
    let below = Fill.tabulate (down_at l h h) w (fun i ->
      ghost_ (down_def l h i h; down_at_def l h h i nowhere); nowhere) s.wide in
    ghost_ (Fill.every_def (row_near z l h n w) s.all m m);
    { rows = Owned_array.of_iarray s.all; below }
  end else
    match z with
    | Each ->
      let a = above_row l w (k - 1) above in
      let { rows; below } = walk z l m h n w s (k + 1) a in
      let b = below_row l h w k below in
      let r = one_row z l h n w k a b s.answers in
      ghost_ (row_near_def z l h n w k r);
      { rows = Fill.put (row_near z l h n w) m k rows r; below = b }
    | Third ->
      let y = 3 * k in
      let a = above_row l w y (above_row l w (y - 1) above) in
      let { rows; below } = walk z l m h n w s (k + 1) (above_row l w (y + 1) a) in
      let b = below_row l h w (y + 1) (below_row l h w (y + 2) below) in
      let r = one_row z l h n w (y + 1) a b s.answers in
      ghost_ (row_near_def z l h n w k r);
      { rows = Fill.put (row_near z l h n w) m k rows r; below = below_row l h w y b }
[@@decreases let k : int = k in let m : int = m in m - k]

(* The smallest squared distance from each of [n] by [m] places, on a map with [size z m] rows
   of [size z n]. *)
let (nearest_rows @ total) (z : zoom) (l : layer) (m : natural) (h : {h : natural | h = size z m}) (n : natural)
    (w : {w : natural | w = size z n})
    (s : {s : start | Iarray.length s.answers = n && Iarray.length s.wide = w && Iarray.length s.all = m}) :
    {r : line iarray | Iarray.length r = m && Fill.every (row_near z l h n w) r 0 m} =
  let above = Fill.tabulate (up_at l (-1)) w (fun i ->
    ghost_ (up_def l i (-1); up_at_def l (-1) i nowhere); nowhere) s.wide in
  let { rows; below = _ } = walk z l m h n w s 0 above in
  Owned_array.into_iarray rows

let (at_place @ total) (z : zoom) (l : layer) (m : natural) (h : int) (n : natural) (w : int)
    (r : {r : line iarray | Iarray.length r = m && Fill.every (row_near z l h n w) r 0 m})
    (x : {x : int | 0 <= x && x < n}) (y : {y : int | 0 <= y && y < m}) :
    {v : int | v = smallest l (centre z x) (centre z y) h w} =
  let row = Iarray.Refined.get r y in
  ghost_ (Fill.every_at (row_near z l h n w) r y 0 m; row_near_def z l h n w y row);
  let v = Iarray.Refined.get row x in
  ghost_ (Fill.every_at (nearest_at z l h w (centre z y)) row x 0 n; nearest_at_def z l h w (centre z y) x v);
  v
