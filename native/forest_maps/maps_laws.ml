(* Program A: the new grid, the states, the distances and the threshold a second time, on the numbers of the file. *)
open Bytes_spec
open Bytes_laws
open Maps_spec
open Maps
open Maps_numbers
open Maps_refusals

(* An answer of the program for an accepted file. *)
let[@def] made_from (b : bytes) (m : made) : bool @ ghost = ghost_ (refused b === None && made_right b m)
let (opened @ total) (b : bytes) (m : {m : made | made_from b m}) :
    {u : unit | let f = { b; g = m.grid } in refused b === None && grid_from f && m.sure = grid_sure f
      && distances_right { x = { f; y = 1 }; l = m.mark1 } m.far1 && distances_right { x = { f; y = 2 }; l = m.mark2 } m.far2 && distances_right { x = { f; y = 3 }; l = m.mark3 } m.far3
      && limit_right f m.far1 m.limit
      && 1 <= m.grid.h && m.grid.h <= 16_777_216 && 1 <= m.grid.d && m.grid.d <= 16_777_216 && 1 <= places m.grid && places m.grid <= 16_777_216
      && Bigint.of_int (places m.grid) = Bigint.( * ) (Bigint.of_int m.grid.h) (Bigint.of_int m.grid.d)} = ghost_ (
  made_from_def b m; made_right_def b m; grid_is { b; g = m.grid })

(* {1 The new grid, section 3} *)

(* The place where source row ([down]) or column [n] begins, in the parts of [Fault.mm]: exact for metres, and else the lower or the [upper]
   bound of Bounds_spec, of which lean/Bounds.lean speaks. *)
let[@def] begins (b : bytes) (down : bool) (upper : bool) (n : int) : Bigint.t =
  let v k = Says.first b k in let n = Bigint.of_int n in
  if not (Fault.in_degrees b) then Bigint.( * ) n (v (if down then 6 else 5))
  else if down then (if upper then Bounds_spec.down_high (v 4) (v 6) n else Bounds_spec.down_low (v 4) (v 6) n)
  else if upper then Bounds_spec.across_high (v 5) n else Bounds_spec.across_low (v 5) n
(* The middle between the two sides of new pixel [k]. *)
let[@def] middle (b : bytes) (down : bool) (k : int) : Bigint.t =
  let k = Bigint.of_int k in Bigint.( * ) (Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z))) (Fault.mm b down)
let[@def] source_of (m : made) (down : bool) (k : int) = Walk_spec.at (if down then m.grid.from_rows else m.grid.from_cols) k

let (measured_is @ total) (b : accepted) : {u : unit | measured b} =
  accepted b; measured_def b; number_fits b 0; number_fits b 1; number_fits b 2; number_fits b 5; number_fits b 6
let (begins_is @ total) (b : accepted) (down : bool) (n : int) :
    {u : unit | let a = if down then down_axis b else across_axis b in begins b down false n = Axis_spec.low a n && begins b down true n = Axis_spec.high a n && Fault.mm b down = Axis_spec.parts a} =
  measured_is b; grid_told b; let a = if down then down_axis b else across_axis b in
  down_axis_def b; across_axis_def b; begins_def b down false n; begins_def b down true n; Axis_spec.low_def a n; Axis_spec.high_def a n; Axis_spec.parts_def a; Fault.mm_def b down
let (middle_is @ total) (b : accepted) (down : bool) (k : int) : {u : unit | middle b down k = Axis_spec.centre (if down then down_axis b else across_axis b) k} =
  begins_is b down 0; middle_def b down k; Axis_spec.centre_def (if down then down_axis b else across_axis b) k

(* The number of new rows and columns covers the source and is not too large. *)
let (sides_told @ total) (b : bytes) (m : {m : made | made_from b m}) : {u : unit | Fault.covers b true (Bigint.of_int m.grid.h) && Fault.covers b false (Bigint.of_int m.grid.d)
    && Bigint.( <= ) (Bigint.( * ) (Bigint.of_int m.grid.h) (Bigint.of_int m.grid.d)) 16_777_216Z} = ghost_ (
  opened b m; measured_is b; grid_from_def { b; g = m.grid }; side_covers b true; side_covers b false)

let rec (each_sure @ total) (a : Axis_spec.axis) (n : int) (t : int iarray) (m : {m : int | Axis_spec.sources_sure a n t m}) (k : {k : int | 0 <= k && k < m}) : {u : unit | Axis_spec.source_sure a n k (Walk_spec.at t k)} =
  Axis_spec.sources_sure_def a n t m; if k = m - 1 then () else each_sure a n t (m - 1) k
[@@decreases let m : int = m in if 0 < m then m else 0]
let rec (all_sure @ total) (a : Axis_spec.axis) (n : int) (t : int iarray) (m : int) (each : ((k : {k : int | 0 <= k && k < m}) -> {u : unit | Axis_spec.source_sure a n k (Walk_spec.at t k)}) @ total) : {u : unit | Axis_spec.sources_sure a n t m} =
  Axis_spec.sources_sure_def a n t m; if m <= 0 then () else begin each (m - 1); all_sure a n t (m - 1) (fun k -> each k) end
[@@decreases let m : int = m in if 0 < m then m else 0]

(* The source of a new row or column holds its middle. Without one the middle is not before the last side. *)
let (source_told @ total) (b : bytes) (m : {m : made | made_from b m}) (down : bool) (k : {k : int | 0 <= k && k < (if down then m.grid.h else m.grid.d)}) :
    {u : unit | let v = source_of m down k in let p = middle b down k in let last = if down then rows b else cols b in
      Bigint.of_int last = Says.first b (if down then 1 else 2)
      && (if v = -1 then Bigint.( <= ) (begins b down false last) p
          else 0 <= v && v < last && Bigint.( <= ) (begins b down true v) p && Bigint.( < ) p (begins b down true (v + 1)) && Bigint.( < ) p (begins b down false last))
      && (not m.sure || (if v = -1 then Bigint.( <= ) (begins b down true last) p else Bigint.( < ) p (begins b down false (v + 1))))} = ghost_ (
  opened b m; let f = { b; g = m.grid } in from_is f (if down then k else 0) (if down then 0 else k); measured_is b; grid_told b; grid_sure_def f;
  let a = if down then down_axis b else across_axis b in let last = if down then rows b else cols b in let v = source_of m down k in
  source_of_def m down k; Axis_spec.is_source_def a last k v; middle_is b down k; begins_is b down last; begins_is b down v; begins_is b down (v + 1);
  if m.sure then begin each_sure a last (if down then m.grid.from_rows else m.grid.from_cols) (if down then m.grid.h else m.grid.d) k; Axis_spec.source_sure_def a last k v end else ())

(* With degrees all this in the words of Bounds_spec, of which lean/Bounds.lean says what they are in exact lengths: the source is on the map, and
   the grid has the rows and columns that it needs. *)
let[@def] degrees (b : bytes) = Says.first b 0 = 1Z
module Lie = struct
  open Bigint
  let (right @ total) (y0 : {y : t | y <= 60_000_000_000_000_000Z}) (dy : {d : t | 1Z <= d}) (h : {h : t | 1Z <= h && -60_000_000_000_000_000Z <= y0 - h * dy}) : {u : unit | Bounds_spec.rows_lie y0 dy h} = Bounds_spec.rows_lie_def y0 dy h
  let (wide @ total) (x0 : {x : t | -180_000_000_000_000_000Z <= x}) (dx : {d : t | 1Z <= d}) (d : {d : t | 1Z <= d && x0 + d * dx <= 180_000_000_000_000_000Z}) : {u : unit | Bounds_spec.columns_lie dx d} = Bounds_spec.columns_lie_def dx d
end
let (grid_in_degrees @ total) (b : bytes) (m : {m : made | made_from b m && degrees b}) :
    {u : unit | let n k = Says.first b k in Bounds_spec.rows_lie (n 4) (n 6) (n 1) && Bounds_spec.columns_lie (n 5) (n 2)
      && Bounds_spec.rows_are (n 4) (n 6) (n 1) (Bigint.of_int m.grid.h) && Bounds_spec.columns_are (n 5) (n 2) (Bigint.of_int m.grid.d)} = ghost_ (
  opened b m; degrees_def b; sides_told b m; measured_is b; grid_told b; accepted b; Side.right_def b; Fault.in_degrees_def b;
  Fault.covers_def b true (Bigint.of_int m.grid.h); Fault.covers_def b false (Bigint.of_int m.grid.d); Fault.length_def b true; Fault.length_def b false; Fault.mm_def b true; Fault.mm_def b false;
  Lie.right (Says.first b 4) (Says.first b 6) (Says.first b 1); Lie.wide (Says.first b 3) (Says.first b 5) (Says.first b 2);
  Bounds_spec.rows_are_def (Says.first b 4) (Says.first b 6) (Says.first b 1) (Bigint.of_int m.grid.h); Bounds_spec.columns_are_def (Says.first b 5) (Says.first b 2) (Bigint.of_int m.grid.d))
(* Each new row and column takes the source one that these words ask for. *)
let (row_in_degrees @ total) (b : bytes) (m : {m : made | made_from b m && degrees b}) (r : {r : int | 0 <= r && r < m.grid.h}) :
    {u : unit | let n k = Says.first b k in Bounds_spec.row_is (n 4) (n 6) (n 1) (Bigint.of_int r) (Bigint.of_int (source_of m true r))} = ghost_ (
  opened b m; degrees_def b; source_told b m true r; Fault.in_degrees_def b; let v = source_of m true r in
  begins_def b true false (rows b); begins_def b true true v; begins_def b true true (v + 1); middle_def b true r; Fault.mm_def b true;
  Bounds_spec.middle_def (Bigint.of_int r); Bounds_spec.row_is_def (Says.first b 4) (Says.first b 6) (Says.first b 1) (Bigint.of_int r) (Bigint.of_int v))
let (column_in_degrees @ total) (b : bytes) (m : {m : made | made_from b m && degrees b}) (c : {c : int | 0 <= c && c < m.grid.d}) :
    {u : unit | Bounds_spec.column_is (Says.first b 5) (Says.first b 2) (Bigint.of_int c) (Bigint.of_int (source_of m false c))} = ghost_ (
  opened b m; degrees_def b; source_told b m false c; Fault.in_degrees_def b; let v = source_of m false c in
  begins_def b false false (cols b); begins_def b false true v; begins_def b false true (v + 1); middle_def b false c; Fault.mm_def b false;
  Bounds_spec.middle_def (Bigint.of_int c); Bounds_spec.column_is_def (Says.first b 5) (Says.first b 2) (Bigint.of_int c) (Bigint.of_int v))

(* With metres everything is decided, and the source row is the one with v dy <= p < (v + 1) dy. *)
let (metres_told @ total) (b : bytes) (m : {m : made | made_from b m && Says.first b 0 = 2Z}) (down : bool) (k : {k : int | 0 <= k && k < (if down then m.grid.h else m.grid.d)}) :
    {u : unit | let v = Bigint.of_int (source_of m down k) in let size = Says.first b (if down then 6 else 5) in let last = Says.first b (if down then 1 else 2) in
      let p = Bigint.( * ) 12_500Z (Bigint.( + ) (Bigint.of_int k) (Bigint.( + ) (Bigint.of_int k) 1Z)) in
      if v = -1Z then Bigint.( <= ) (Bigint.( * ) last size) p
      else Bigint.( <= ) 0Z v && Bigint.( < ) v last && Bigint.( <= ) (Bigint.( * ) v size) p && Bigint.( < ) p (Bigint.( * ) (Bigint.( + ) v 1Z) size)} = ghost_ (
  opened b m; source_told b m down k; Fault.in_degrees_def b; let v = source_of m down k in let last = if down then rows b else cols b in
  begins_def b down false last; begins_def b down true v; begins_def b down true (v + 1); middle_def b down k; Fault.mm_def b down)
(* The new rows ([down]) or columns are as many pixels of 25 m as the length needs, and one less is not enough. *)
let (grid_in_metres @ total) (b : bytes) (m : {m : made | made_from b m && Says.first b 0 = 2Z}) (down : bool) :
    {u : unit | let n = Bigint.of_int (if down then m.grid.h else m.grid.d) in let long = Bigint.( * ) (Says.first b (if down then 1 else 2)) (Says.first b (if down then 6 else 5)) in
      Bigint.( <= ) 1Z n && Bigint.( <= ) long (Bigint.( * ) 25_000Z n) && Bigint.( < ) (Bigint.( * ) 25_000Z (Bigint.sub n 1Z)) long} = ghost_ (
  opened b m; sides_told b m; Fault.in_degrees_def b; Fault.covers_def b down (Bigint.of_int (if down then m.grid.h else m.grid.d)); Fault.length_def b down; Fault.mm_def b down;
  accepted b; measured_is b; grid_told b; Far.large (Says.first b (if down then 1 else 2)) (Says.first b (if down then 6 else 5)))
let (metres_sure @ total) (b : bytes) (m : {m : made | made_from b m && Says.first b 0 = 2Z}) : {u : unit | m.sure} = ghost_ (
  opened b m; let f = { b; g = m.grid } in grid_sure_def f; measured_is b; grid_told b; Fault.in_degrees_def b; down_axis_def b; across_axis_def b;
  side_covers b true; side_covers b false; Fault.covers_def b true (new_rows b); Fault.covers_def b false (new_cols b); new_rows_def b; new_cols_def b;
  begins_is b true (rows b); begins_is b false (cols b);
  let sure (down : bool) : {u : unit | let a = if down then down_axis b else across_axis b in let n = if down then rows b else cols b in Axis_spec.side_sure a n && Axis_spec.low a n = Axis_spec.high a n} =
    let a = if down then down_axis b else across_axis b in let n = if down then rows b else cols b in
    Axis_spec.side_sure_def a n; Axis_spec.low_def a n; Axis_spec.high_def a n; Axis_spec.parts_def a; Fault.length_def b down; Fault.mm_def b down in
  sure true; sure false;
  let one (down : bool) (k : {k : int | 0 <= k && k < (if down then m.grid.h else m.grid.d)}) :
      {u : unit | Axis_spec.source_sure (if down then down_axis b else across_axis b) (if down then rows b else cols b) k (Walk_spec.at (if down then m.grid.from_rows else m.grid.from_cols) k)} =
    let a = if down then down_axis b else across_axis b in let n = if down then rows b else cols b in let v = source_of m down k in
    source_of_def m down k; from_is f (if down then k else 0) (if down then 0 else k); Axis_spec.is_source_def a n k v; Axis_spec.source_sure_def a n k v; sure down; Axis_spec.low_def a (v + 1); Axis_spec.high_def a (v + 1) in
  all_sure (down_axis b) (rows b) m.grid.from_rows m.grid.h (fun k -> one true k); all_sure (across_axis b) (cols b) m.grid.from_cols m.grid.d (fun k -> one false k))

(* The new rows ([down]) or columns are as many with the upper bound of the length as with the lower one. *)
let[@def] side_decided (b : bytes) (m : made) (down : bool) =
  Bigint.( <= ) (begins b down true (if down then rows b else cols b)) (Bigint.( * ) (Bigint.of_int (if down then m.grid.h else m.grid.d)) (Bigint.( * ) 25_000Z (Fault.mm b down)))
(* The source of new row or column [k] is the same with either bound. *)
let[@def] place_decided (b : bytes) (m : made) (down : bool) (k : int) =
  let v = source_of m down k in let p = middle b down k in if v = -1 then Bigint.( <= ) (begins b down true (if down then rows b else cols b)) p else Bigint.( < ) p (begins b down false (v + 1))
type doubt = Side of bool | Place of bool * int
let[@def] in_doubt (b : bytes) (m : made) (d : doubt) =
  match d with Side down -> not (side_decided b m down) | Place (down, k) -> 0 <= k && k < (if down then m.grid.h else m.grid.d) && not (place_decided b m down k)

let (side_is @ total) (b : bytes) (m : {m : made | made_from b m}) (down : bool) :
    {u : unit | side_decided b m down = Axis_spec.side_sure (if down then down_axis b else across_axis b) (if down then rows b else cols b)} = ghost_ (
  opened b m; let a = if down then down_axis b else across_axis b in let n = if down then rows b else cols b in
  grid_from_def { b; g = m.grid }; new_rows_def b; new_cols_def b; begins_is b down n; side_decided_def b m down; Axis_spec.side_sure_def a n)
let (place_sure @ total) (b : bytes) (m : {m : made | made_from b m}) (down : bool) (k : int) :
    {u : unit | place_decided b m down k = Axis_spec.source_sure (if down then down_axis b else across_axis b) (if down then rows b else cols b) k (source_of m down k)} = ghost_ (
  opened b m; let a = if down then down_axis b else across_axis b in let n = if down then rows b else cols b in let v = source_of m down k in
  middle_is b down k; begins_is b down n; begins_is b down (v + 1); place_decided_def b m down k; Axis_spec.source_sure_def a n k v)
let rec (unsure @ total) (a : Axis_spec.axis) (n : int) (t : int iarray) (m : {m : int | not (Axis_spec.sources_sure a n t m)}) : {k : int | 0 <= k && k < m && not (Axis_spec.source_sure a n k (Walk_spec.at t k))} =
  Axis_spec.sources_sure_def a n t m; if m <= 0 then 0 else if Axis_spec.source_sure a n (m - 1) (Walk_spec.at t (m - 1)) then unsure a n t (m - 1) else m - 1
[@@decreases let m : int = m in if 0 < m then m else 0]

(* [sure] is true exactly when nothing is in doubt. *)
let (sure_told @ total) (b : bytes) (m : {m : made | made_from b m && m.sure}) (d : doubt) : {u : unit | not (in_doubt b m d)} = ghost_ (
  opened b m; let f = { b; g = m.grid } in grid_sure_def f; in_doubt_def b m d;
  match d with
  | Side down -> side_is b m down
  | Place (down, k) -> if 0 <= k && k < (if down then m.grid.h else m.grid.d) then begin
      place_sure b m down k; source_of_def m down k; each_sure (if down then down_axis b else across_axis b) (if down then rows b else cols b) (if down then m.grid.from_rows else m.grid.from_cols) (if down then m.grid.h else m.grid.d) k end else ())
let (unsure_told @ total) (b : bytes) (m : {m : made | made_from b m && not m.sure}) : {d : doubt | in_doubt b m d} @ ghost = ghost_ (
  opened b m; let f = { b; g = m.grid } in grid_sure_def f; side_is b m true; side_is b m false;
  let place (down : bool) (k : {k : int | 0 <= k && k < (if down then m.grid.h else m.grid.d) && not (Axis_spec.source_sure (if down then down_axis b else across_axis b) (if down then rows b else cols b) k (Walk_spec.at (if down then m.grid.from_rows else m.grid.from_cols) k))}) : {d : doubt | in_doubt b m d} =
    place_sure b m down k; source_of_def m down k; in_doubt_def b m (Place (down, k)); Place (down, k) in
  if not (side_decided b m true) then begin in_doubt_def b m (Side true); Side true end
  else if not (side_decided b m false) then begin in_doubt_def b m (Side false); Side false end
  else if not (Axis_spec.sources_sure (down_axis b) (rows b) m.grid.from_rows m.grid.h) then place true (unsure (down_axis b) (rows b) m.grid.from_rows m.grid.h)
  else place false (unsure (across_axis b) (cols b) m.grid.from_cols m.grid.d))

(* With degrees a doubt is one in the words of Bounds_spec. *)
let[@def] doubt_in_degrees (b : bytes) (m : made) (d : doubt) =
  let n k = Says.first b k in
  match d with
  | Side down -> not (if down then Bounds_spec.rows_sure (n 4) (n 6) (n 1) (Bigint.of_int m.grid.h) else Bounds_spec.columns_sure (n 5) (n 2) (Bigint.of_int m.grid.d))
  | Place (down, k) -> 0 <= k && k < (if down then m.grid.h else m.grid.d)
      && not (let v = Bigint.of_int (source_of m down k) in let k = Bigint.of_int k in
              if down then Bounds_spec.row_sure (n 4) (n 6) (n 1) k v else Bounds_spec.column_sure (n 5) (n 2) k v)
let (doubt_told @ total) (b : bytes) (m : {m : made | made_from b m && degrees b}) (d : doubt) : {u : unit | in_doubt b m d = doubt_in_degrees b m d} = ghost_ (
  opened b m; degrees_def b; Fault.in_degrees_def b; measured_is b; grid_told b; in_doubt_def b m d; doubt_in_degrees_def b m d;
  match d with
  | Side down -> side_decided_def b m down; begins_def b down true (if down then rows b else cols b); Fault.mm_def b down;
    if down then Bounds_spec.rows_sure_def (Says.first b 4) (Says.first b 6) (Says.first b 1) (Bigint.of_int m.grid.h) else Bounds_spec.columns_sure_def (Says.first b 5) (Says.first b 2) (Bigint.of_int m.grid.d)
  | Place (down, k) -> if 0 <= k && k < (if down then m.grid.h else m.grid.d) then begin
      let v = source_of m down k in source_told b m down k; place_decided_def b m down k; begins_def b down true (if down then rows b else cols b); begins_def b down false (v + 1);
      middle_def b down k; Fault.mm_def b down; Bounds_spec.middle_def (Bigint.of_int k);
      if down then Bounds_spec.row_sure_def (Says.first b 4) (Says.first b 6) (Says.first b 1) (Bigint.of_int k) (Bigint.of_int v) else Bounds_spec.column_sure_def (Says.first b 5) (Says.first b 2) (Bigint.of_int k) (Bigint.of_int v) end else ())

(* {1 The states, section 4} *)

(* The number of map [k] in new row [r] and column [c]: that of the source pixel, and without one 0 for inside and division and -1 for a state. *)
let[@def] on_new (b : bytes) (m : made) (k : int) (r : int) (c : int) =
  let y = source_of m true r in let x = source_of m false c in if 0 <= y && 0 <= x then pixel b k y x else if k <= 1 then 0 else -1
let[@def] on_grid (m : made) (r : int) (c : int) = 0 <= r && r < m.grid.h && 0 <= c && c < m.grid.d
let (taken_told @ total) (b : bytes) (m : {m : made | made_from b m}) (k : {k : int | 0 <= k && k <= 4}) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | taken { b; g = m.grid } k r c = on_new b m k r c && Fault.value k (on_new b m k r c)} = ghost_ (
  opened b m; on_grid_def m r c; let f = { b; g = m.grid } in from_is f r c; taken_def f k r c; on_new_def b m k r c; source_of_def m true r; source_of_def m false c; is_laid b;
  Fault.value_def k (taken f k r c);
  let y = source_of m true r in let x = source_of m false c in
  if 0 <= y && 0 <= x then begin
    pixel_laid b k y x; nothing_wrong b (Fault.Bad_value (k, y, x)); Fault.wrong_def b (Fault.Bad_value (k, y, x)); Fault.on_def b y x; accepted b; Maps_numbers.sides_told b end else ())

(* The state that counts in year [y]. With regrown it is the one of the map. Else a pixel is no forest from the first year on in which it was
   none, and forest while it was forest in every year. *)
let[@def] counts (b : bytes) (m : made) (y : int) (r : int) (c : int) =
  let s k = on_new b m (1 + k) r c in
  if Says.first b 7 = 1Z || y = 1 then s y
  else if s 1 = 0 || s 2 = 0 || (y = 3 && s 3 = 0) then 0
  else if s 1 = 1 && s 2 = 1 && (y = 2 || s 3 = 1) then 1
  else -1
let (state_told @ total) (b : bytes) (m : {m : made | made_from b m}) (y : {y : int | 1 <= y && y <= 3}) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | state { b; g = m.grid } y r c = counts b m y r c && -1 <= counts b m y r c && counts b m y r c <= 1} = ghost_ (
  opened b m; let f = { b; g = m.grid } in taken_told b m 2 r c; taken_told b m 3 r c; taken_told b m 4 r c; Maps_numbers.sides_told b; accepted b; yes_no_def (regrown b);
  let s1 = taken f 2 r c in let s2 = taken f 3 r c in let s3 = taken f 4 r c in
  Fault.value_def 2 s1; Fault.value_def 3 s2; Fault.value_def 4 s3; state_def f y r c; counted_def (regrown b) s1 s2 s3 y; both_def s1 s2; both_def (both s1 s2) s3; counts_def b m y r c)

(* A change is the difference of two known states. Loss is 1 for a change of 1 and gain for one of -1. *)
let[@def] known (s : int) = s = 0 || s = 1
let (change_told @ total) (a : {a : int | -1 <= a && a <= 1}) (b : {b : int | -1 <= b && b <= 1}) :
    {u : unit | change a b = (if known a && known b then a - b else 2)
      && loss (change a b) = (if not (known a && known b) then -1 else if a > b then 1 else 0) && gain (change a b) = (if not (known a && known b) then -1 else if b > a then 1 else 0)} =
  known_def a; known_def b; change_def a b; loss_def (change a b); gain_def (change a b)
(* Without regrown no counted state gains. *)
let (no_gain @ total) (b : bytes) (m : {m : made | made_from b m && Says.first b 7 = 0Z}) (y : {y : int | 1 <= y && y <= 3}) (z : {z : int | y <= z && z <= 3}) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | gain (change (counts b m y r c) (counts b m z r c)) <> 1} = ghost_ (
  known_def (counts b m y r c); known_def (counts b m z r c);
  counts_def b m y r c; counts_def b m z r c; state_told b m y r c; state_told b m z r c; change_told (counts b m y r c) (counts b m z r c))
