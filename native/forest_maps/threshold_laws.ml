(* Program A: the threshold a second time. The losses are counted column by column, and not in the order of the file. *)
open Bytes_spec
open Bytes_laws
open Maps_spec
open Maps
open Maps_laws
open Distance_laws
open Threshold

(* A lost pixel lies in the district, was forest in the first year and is none in the third. *)
let[@def] gone (b : bytes) (m : made) (r : int) (c : int) = on_new b m 0 r c = 1 && counts b m 1 r c = 1 && counts b m 3 r c = 0
(* One for a lost pixel that is nearer to the edge than [x], or for any lost one. *)
type nearer = Than of int | Any
let[@def] tally (b : bytes) (m : made) (x : nearer) (r : int) (c : int) =
  if gone b m r c && (match x with Any -> true | Than x -> distance m 1 r c < x) then 1 else 0
(* The first [h] rows of column [c], and the first [d] columns. *)
let[@def] rec in_column (b : bytes) (m : made) (x : nearer) (c : int) (h : int) : int = if h <= 0 then 0 else tally b m x (h - 1) c + in_column b m x c (h - 1)
[@@decreases let h : int = h in if 0 < h then h else 0]
let[@def] rec in_columns (b : bytes) (m : made) (x : nearer) (h : int) (d : int) : int = if d <= 0 then 0 else in_column b m x (d - 1) h + in_columns b m x h (d - 1)
[@@decreases let d : int = d in if 0 < d then d else 0]
(* How many pixels are lost with a distance below a number, or in all. *)
let[@def] lost_pixels (b : bytes) (m : made) (x : nearer) = in_columns b m x m.grid.h m.grid.d

(* {1 The two counts are the same} *)

let[@def] so_far (b : bytes) (m : made) (x : nearer) (n : int) = let f = { b; g = m.grid } in match x with Any -> losses f n | Than x -> Maps_spec.nearer f m.far1 x n
(* The first [k] pixels of row [r]. *)
let[@def] rec along (b : bytes) (m : made) (x : nearer) (r : int) (k : int) : int = if k <= 0 then 0 else tally b m x r (k - 1) + along b m x r (k - 1)
[@@decreases let k : int = k in if 0 < k then k else 0]

let (gone_is @ total) (b : bytes) (m : {m : made | made_from b m}) (r : int) (c : {c : int | on_grid m r c}) : {u : unit | gone b m r c = lost { b; g = m.grid } (spot m.grid.d r c)} = ghost_ (
  new_place b m r c; gone_def b m r c; lost_def { b; g = m.grid } (spot m.grid.d r c); taken_told b m 0 r c; state_told b m 1 r c; state_told b m 3 r c)
let (one_more @ total) (b : bytes) (m : {m : made | made_from b m}) (x : nearer) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | so_far b m x (spot m.grid.d r c + 1) = so_far b m x (spot m.grid.d r c) + tally b m x r c} = ghost_ (
  let f = { b; g = m.grid } in let p = spot m.grid.d r c in new_place b m r c; gone_is b m r c; so_far_def b m x p; so_far_def b m x (p + 1); tally_def b m x r c; distance_def m 1 r c; far_of_def m 1;
  match x with Any -> losses_def f (p + 1) | Than x -> nearer_def f m.far1 x (p + 1))
let rec (row_done @ total) (b : bytes) (m : {m : made | made_from b m}) (x : nearer) (r : {r : int | 0 <= r && r < m.grid.h}) (k : {k : int | 0 <= k && k <= m.grid.d}) :
    {u : unit | so_far b m x (spot m.grid.d r 0 + k) = so_far b m x (spot m.grid.d r 0) + along b m x r k} = ghost_ (
  opened b m; along_def b m x r k; if k = 0 then () else begin
    row_done b m x r (k - 1); on_grid_def m r (k - 1); on_grid_def m r 0; one_more b m x r (k - 1); spot_is m.grid.d m.grid.h r (k - 1); spot_is m.grid.d m.grid.h r 0 end)
[@@decreases let k : int = k in k]
let (next_row @ total) (d : {d : int | 1 <= d && d <= 16_777_216}) (r : {r : int | 0 <= r && r < 16_777_216}) : {u : unit | spot d (r + 1) 0 = spot d r 0 + d && spot d 0 0 = 0} =
  spot_is d (r + 1) r 0; spot_is d (r + 1) 0 0; spot_def d (r + 1) 0; spot_def d r 0; spot_def d 0 0; whole_def 0Z;
  let q = ghost_ (Bigint.of_int r) in let w = ghost_ (Bigint.of_int d) in let _ : {u : unit | Bigint.( * ) (Bigint.( + ) q 1Z) w = Bigint.( + ) (Bigint.( * ) q w) w} = () in ()
(* One more row adds its pixels to the columns. *)
let rec (row_added @ total) (b : bytes) (m : made) (x : nearer) (h : {h : int | 0 <= h && h < 16_777_216}) (d : {d : int | 0 <= d && d <= 16_777_216}) :
    {u : unit | in_columns b m x (h + 1) d = in_columns b m x h d + along b m x h d} =
  in_columns_def b m x (h + 1) d; in_columns_def b m x h d; along_def b m x h d;
  if d = 0 then () else begin in_column_def b m x (d - 1) (h + 1); row_added b m x h (d - 1) end
[@@decreases let d : int = d in d]
let rec (empty @ total) (b : bytes) (m : made) (x : nearer) (d : {d : int | 0 <= d && d <= 16_777_216}) : {u : unit | in_columns b m x 0 d = 0} =
  in_columns_def b m x 0 d; if d = 0 then () else begin in_column_def b m x (d - 1) 0; empty b m x (d - 1) end
[@@decreases let d : int = d in d]
let rec (rows_done @ total) (b : bytes) (m : {m : made | made_from b m}) (x : nearer) (h : {h : int | 0 <= h && h <= m.grid.h}) : {u : unit | so_far b m x (spot m.grid.d h 0) = in_columns b m x h m.grid.d} = ghost_ (
  opened b m; if h = 0 then begin
    next_row m.grid.d 0; empty b m x m.grid.d; so_far_def b m x 0; losses_def { b; g = m.grid } 0; (match x with Any -> () | Than x -> nearer_def { b; g = m.grid } m.far1 x 0) end
  else begin rows_done b m x (h - 1); row_done b m x (h - 1) m.grid.d; row_added b m x (h - 1) m.grid.d; next_row m.grid.d (h - 1) end)
[@@decreases let h : int = h in h]
let (counted_told @ total) (b : bytes) (m : {m : made | made_from b m}) (x : nearer) :
    {u : unit | lost_pixels b m x = so_far b m x (places m.grid) && 0 <= lost_pixels b m x && lost_pixels b m x <= 16_777_216} = ghost_ (
  opened b m; rows_done b m x m.grid.h; lost_pixels_def b m x; places_def m.grid; so_far_def b m x (places m.grid);
  let f = { b; g = m.grid } in losses_range f (places m.grid); match x with Any -> () | Than x -> nearer_range f m.far1 x (places m.grid))

(* {1 The smallest distance} *)

let rec (least_known @ total) (f : frame) (t : int iarray) (n : {n : int | 0 <= n && n <= 16_777_216}) (p : {p : int | 0 <= p && p < n && lost f p}) : {u : unit | least f t n <= Walk_spec.at t p && 0 < losses f n} =
  losses_def f n; least_def f t n; losses_range f (n - 1); if p = n - 1 then () else least_known f t (n - 1) p
[@@decreases let n : int = n in n]
let rec (least_place @ total) (f : frame) (t : int iarray) (n : {n : int | 0 <= n && n <= 16_777_216 && 0 < losses f n}) : {p : int | 0 <= p && p < n && lost f p && Walk_spec.at t p = least f t n} =
  losses_def f n; least_def f t n; losses_range f n; losses_range f (n - 1);
  if n = 0 then 0 else if lost f (n - 1) && (losses f (n - 1) = 0 || Walk_spec.at t (n - 1) < least f t (n - 1)) then n - 1 else least_place f t (n - 1)
[@@decreases let n : int = n in n]

let rec (none_below @ total) (f : frame) (t : int iarray) (low : int) (n : {n : int | 0 <= n && n <= 16_777_216 && low <= least f t n}) : {u : unit | nearer f t low n = 0} =
  nearer_def f t low n; least_def f t n; losses_def f n; losses_range f n; if n = 0 then () else begin losses_range f (n - 1); nearer_range f t low (n - 1); if losses f (n - 1) = 0 then () else none_below f t low (n - 1) end
[@@decreases let n : int = n in n]
let (positive @ total) (share : {a : int | 1 <= a && a <= 1_000}) (all : {n : int | 1 <= n && n <= 16_777_216}) : {u : unit | Bigint.( < ) 0Z (Bigint.( * ) (Bigint.of_int share) (Bigint.of_int all))} = ()

(* {1 The laws of section 6} *)

let[@def] found (m : made) = match m.limit with Within (_, _, _) -> true | _ -> false
(* Without a loss there is no threshold, and "no loss" is said only then. *)
let (no_loss_told @ total) (b : bytes) (m : {m : made | made_from b m}) : {u : unit | (match m.limit with No_loss -> true | _ -> false) = (lost_pixels b m Any = 0)} = ghost_ (
  opened b m; counted_told b m Any; limit_right_def { b; g = m.grid } m.far1 m.limit; so_far_def b m Any (places m.grid))
(* "No edge" is said when there is a loss and no edge pixel in the first year. *)
let (no_edge_told @ total) (b : bytes) (m : {m : made | made_from b m && (match m.limit with No_edge -> true | _ -> false)}) (i : int) (j : {j : int | on_grid m i j}) :
    {u : unit | 0 < lost_pixels b m Any && not (stops b m 1 i j)} = ghost_ (
  opened b m; counted_told b m Any; let f = { b; g = m.grid } in limit_right_def f m.far1 m.limit; so_far_def b m Any (places m.grid);
  let p = least_place f m.far1 (places m.grid) in place_is f p; let r = Walk_spec.row m.grid.d p in let c = Walk_spec.col m.grid.d p in
  on_grid_def m r c; spot_def m.grid.d r c; whole_def (Bigint.of_int p); lost_def f p; state_told b m 1 r c; distance_def m 1 r c; far_of_def m 1; Distance_laws.no_edge b m 1 r c i j)

(* A lost pixel as its row and column. *)
let (gone_place @ total) (b : bytes) (m : {m : made | made_from b m}) (p : {p : int | 0 <= p && p < places m.grid && lost { b; g = m.grid } p}) :
    {e : Distance_laws.spot | on_grid m e.line e.column && gone b m e.line e.column && distance m 1 e.line e.column = Walk_spec.at m.far1 p} @ ghost = ghost_ (
  opened b m; let f = { b; g = m.grid } in place_is f p; let line = Walk_spec.row m.grid.d p in let column = Walk_spec.col m.grid.d p in on_grid_def m line column;
  spot_def m.grid.d line column; whole_def (Bigint.of_int p); gone_is b m line column; distance_def m 1 line column; far_of_def m 1; { line; column })

let (share_is @ total) (share : {a : int | 1 <= a && a <= 1_000}) (all : {n : int | 0 <= n && n <= 16_777_216}) (some : {n : int | 0 <= n && n <= 16_777_216}) :
    {u : unit | (1000 * some >= share * all) = Bigint.( <= ) (Bigint.( * ) (Bigint.of_int share) (Bigint.of_int all)) (Bigint.( * ) 1000Z (Bigint.of_int some))} =
  let s = ghost_ (Bigint.of_int share) in let n = ghost_ (Bigint.of_int all) in
  let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.( * ) (Bigint.sub 1000Z s) n)} = () in
  let _ : {u : unit | Bigint.( * ) (Bigint.sub 1000Z s) n = Bigint.sub (Bigint.( * ) 1000Z n) (Bigint.( * ) s n)} = () in
  Product.fits_def share all; Product.exact share all

(* The first [bins] bins hold the share of the losses: [low + 25 bins] is where they end. *)
let[@def] hold (b : bytes) (m : made) (low : int) (bins : int) =
  Bigint.( <= ) (Bigint.( * ) (Says.first b 10) (Bigint.of_int (lost_pixels b m Any))) (Bigint.( * ) 1000Z (Bigint.of_int (lost_pixels b m (Than (low + 25 * bins)))))
let (hold_is @ total) (b : bytes) (m : {m : made | made_from b m}) (low : int) (bins : int) : {u : unit | hold b m low bins = enough { b; g = m.grid } m.far1 low (bins - 1)} = ghost_ (
  opened b m; let f = { b; g = m.grid } in let n = places m.grid in let x = Than (low + 25 * bins) in counted_told b m Any; counted_told b m x; so_far_def b m Any n; so_far_def b m x n;
  hold_def b m low bins; enough_def f m.far1 low (bins - 1); accepted b; Maps_numbers.sides_told b; share_is (share b) (lost_pixels b m Any) (lost_pixels b m x))

(* The threshold is the middle, rounded down, of a bin of 25 m, the one after [k] others. The first bin begins at [low]. With this bin the
   share is held. *)
let (threshold_told @ total) (b : bytes) (m : {m : made | made_from b m}) :
    {u : unit | match m.limit with
      | Within (low, k, v) -> 0 <= k && k <= 24_000_000 && 25 <= low && low <= 600_000_000 && v = low + 25 * k + 12 && hold b m low (k + 1)
      | _ -> true} = ghost_ (
  opened b m; let f = { b; g = m.grid } in let n = places m.grid in limit_right_def f m.far1 m.limit;
  match m.limit with
  | Within (low, k, _) ->
    let p = least_place f m.far1 n in let s = gone_place b m p in at_edge b m 1 s.line s.column; gone_def b m s.line s.column; stops_def b m 1 s.line s.column; lost_far f m.mark1 m.far1 p;
    hold_is b m low (k + 1)
  | _ -> ())
(* With any smaller number of bins it is not held. *)
let (first_bin_told @ total) (b : bytes) (m : {m : made | made_from b m}) (fewer : {n : int | 0 <= n}) :
    {u : unit | match m.limit with Within (low, k, _) -> k < fewer || not (hold b m low fewer) | _ -> true} = ghost_ (
  opened b m; let f = { b; g = m.grid } in let n = places m.grid in limit_right_def f m.far1 m.limit;
  match m.limit with
  | Within (low, k, _) ->
    if fewer <= k then begin
      threshold_told b m; hold_is b m low fewer; enough_def f m.far1 low (fewer - 1); accepted b; losses_range f n;
      if 0 < k then begin enough_def f m.far1 low (k - 1); nearer_range f m.far1 (low + 25 * fewer) n; nearer_range f m.far1 (low + 25 * k) n; nearer_grows f m.far1 (low + 25 * fewer) (low + 25 * k) n end
      else begin none_below f m.far1 low n; share_is (share b) (losses f n) 0; positive (share b) (losses f n) end end else ()
  | _ -> ())
(* No lost pixel is nearer to the edge than [low]. *)
let (smallest_told @ total) (b : bytes) (m : {m : made | made_from b m}) (r : int) (c : {c : int | on_grid m r c && gone b m r c}) :
    {u : unit | match m.limit with Within (low, _, _) -> low <= distance m 1 r c | _ -> true} = ghost_ (
  opened b m; let f = { b; g = m.grid } in limit_right_def f m.far1 m.limit;
  new_place b m r c; gone_is b m r c; distance_def m 1 r c; far_of_def m 1; least_known f m.far1 (places m.grid) (Maps_spec.spot m.grid.d r c))
(* And a lost pixel has the smallest distance. *)
let (least_told @ total) (b : bytes) (m : {m : made | made_from b m && found m}) :
    {e : Distance_laws.spot | on_grid m e.line e.column && gone b m e.line e.column && (match m.limit with Within (low, _, _) -> distance m 1 e.line e.column = low | _ -> false)} @ ghost = ghost_ (
  opened b m; found_def m; let f = { b; g = m.grid } in limit_right_def f m.far1 m.limit; gone_place b m (least_place f m.far1 (places m.grid)))
