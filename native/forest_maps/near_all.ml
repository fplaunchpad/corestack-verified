(* The smallest squared distance of every pixel of a map, row after row.

   [Near] of ../suitability does one row at a time and walks down the rows and back up again, which takes room on the stack for each row. Here
   the walk up comes first and keeps what it finds, so that the stack does not grow with the number of rows. *)
open Near_spec
open Near_laws
open Near
open Borrow_iarray

(* {1 An array that is filled from the first place on} *)

let rec (keeps_before @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (a : 'a iarray) @ immutable total ->
    (from : {f : int | 0 <= f}) -> (n : {n : int | Fill.every ok a from n}) -> (i : {i : int | n <= i}) -> (v : 'a) @ immutable total ->
    {u : unit | Fill.every ok (Vox_iarray.updated a i v) from n} =
  fun ok a from n i v ->
  Fill.every_def ok a from n; Fill.every_def ok (Vox_iarray.updated a i v) from n;
  if from < n then begin Vox_iarray.updated_read a i v from; keeps_before ok a (from + 1) n i v end else ()
[@@decreases let n : int = n in let from : int = from in if from < n then n - from else 0]

let rec (one_longer @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (a : 'a iarray) @ immutable total ->
    (from : {f : int | 0 <= f}) -> (n : {n : int | from <= n && Fill.every ok a from n && (match Vox_iarray.at a n with Some v -> ok n v | None -> false)}) ->
    {u : unit | Fill.every ok a from (n + 1)} =
  fun ok a from n ->
  Fill.every_def ok a from n; Fill.every_def ok a from (n + 1); Fill.every_def ok a (n + 1) (n + 1);
  if from < n then one_longer ok a (from + 1) n else ()
[@@decreases let n : int = n in let from : int = from in if from < n then n - from else 0]

(* Writes place [i] when the places before it are done. *)
let (put_next @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (n : {n : int | 0 <= n && n < 1_000_000_000}) ->
   (i : {i : int | 0 <= i && i < n}) ->
   (a : {a : 'a Owned_array.t | Iarray.length (Owned_array.contents a) = n && Fill.every ok (Owned_array.contents a) 0 i}) @ unique ->
   (v : {v : 'a | ok i v}) @ immutable total ->
   {r : 'a Owned_array.t | Iarray.length (Owned_array.contents r) = n && Fill.every ok (Owned_array.contents r) 0 (i + 1)} @ unique =
  fun ok n i a v ->
  let before = ghost_ (Owned_array.contents (borrow_ a)) in
  ghost_ (keeps_before ok before 0 i i v; Vox_iarray.updated_read before i v i; Vox_iarray.updated_length before i v;
          one_longer ok (Vox_iarray.updated before i v) 0 i);
  Owned_array.set a i v

(* {1 Up, and then down} *)

(* For row [y]: how many rows below it the next marked pixel of each column is. *)
let[@def] is_below (l : layer) (h : int) (w : int) (y : int) (r : line) = Iarray.length r = w && Fill.every (down_at l h y) r 0 w

let rec (climb @ total) (l : layer) (h : natural) (w : natural) (y : {y : int | 0 <= y && y <= h})
    (below : {r : line | Iarray.length r = w && Fill.every (down_at l h y) r 0 w})
    (a : {a : line Owned_array.t | Iarray.length (Owned_array.contents a) = h && Fill.every (is_below l h w) (Owned_array.contents a) y h} @ unique) :
    {a : line Owned_array.t | Iarray.length (Owned_array.contents a) = h && Fill.every (is_below l h w) (Owned_array.contents a) 0 h} @ unique =
  if y = 0 then a
  else begin
    let r = below_row l h w (y - 1) below in
    ghost_ (is_below_def l h w (y - 1) r);
    climb l h w (y - 1) r (Fill.put (is_below l h w) h (y - 1) a r)
  end
[@@decreases let y : int = y in y]

let rec (descend @ total) (l : layer) (h : natural) (w : natural)
    (low : {b : line iarray | Iarray.length b = h && Fill.every (is_below l h w) b 0 h}) (room : {r : line | Iarray.length r = w})
    (y : {y : int | 0 <= y && y <= h}) (above : {r : line | Iarray.length r = w && Fill.every (up_at l (y - 1)) r 0 w})
    (a : {a : line Owned_array.t | Iarray.length (Owned_array.contents a) = h && Fill.every (row_near Each l h w w) (Owned_array.contents a) 0 y} @ unique) :
    {a : line Owned_array.t | Iarray.length (Owned_array.contents a) = h && Fill.every (row_near Each l h w w) (Owned_array.contents a) 0 h} @ unique =
  if y = h then a
  else begin
    let above = above_row l w (y - 1) above in
    let below = Iarray.Refined.get low y in
    ghost_ (Fill.every_at (is_below l h w) low y 0 h; is_below_def l h w y below);
    let r = one_row Each l h w w y above below room in
    ghost_ (row_near_def Each l h w w y r);
    descend l h w low room (y + 1) above (put_next (row_near Each l h w w) h y a r)
  end
[@@decreases let y : int = y in let h : int = h in h - y]

(* The smallest squared distance of each pixel of a map with [h] rows and [w] columns. [room] and [rows] give arrays of the right length. *)
let (nearest_rows @ total) (l : layer) (h : natural) (w : natural) (room : {r : line | Iarray.length r = w}) (rows : {r : line iarray | Iarray.length r = h}) :
    {r : line iarray | Iarray.length r = h && Fill.every (row_near Each l h w w) r 0 h} =
  let last = Fill.tabulate (down_at l h h) w (fun i -> ghost_ (down_def l h i h; down_at_def l h h i nowhere); nowhere) room in
  ghost_ (Fill.every_def (is_below l h w) rows h h);
  let low = Owned_array.into_iarray (climb l h w h last (Owned_array.of_iarray rows)) in
  let above = Fill.tabulate (up_at l (-1)) w (fun i -> ghost_ (up_def l i (-1); up_at_def l (-1) i nowhere); nowhere) room in
  ghost_ (Fill.every_def (row_near Each l h w w) rows 0 0);
  Owned_array.into_iarray (descend l h w low room 0 above (Owned_array.of_iarray rows))
