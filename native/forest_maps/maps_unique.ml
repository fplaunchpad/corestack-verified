(* Program A: the definition has one answer for a file, so what is proved of an answer is what the program gives. *)
open Bytes_spec
open Bytes_laws
open Maps_spec
open Maps
open Maps_laws
open Distance_laws
open Threshold_laws
open Maps_output

(* {1 The grid} *)

(* With degrees one number only is right for a new row or column, also when it is not sure. These two are [row_one] and [column_one] of
   lean/Bounds.lean. The proofs below take them as arguments. *)
type t = Bigint.t
type row_one = (y0 : t) -> (dy : t) -> (last : t) -> (k : t) -> (v : {v : t | Bounds_spec.rows_lie y0 dy last && Bounds_spec.row_is y0 dy last k v})
  -> (w : {w : t | Bounds_spec.row_is y0 dy last k w}) -> {u : unit | v = w}
type column_one = (dx : t) -> (last : t) -> (k : t) -> (v : {v : t | Bounds_spec.columns_lie dx last && Bounds_spec.column_is dx last k v})
  -> (w : {w : t | Bounds_spec.column_is dx last k w}) -> {u : unit | v = w}

(* With metres one number only has the middle between its sides. *)
module Between = struct
  open Bigint
  let (below @ total) (v : t) (w : t) (d : {d : t | 0Z < d}) (p : {p : t | v * d <= p && p < (w + 1Z) * d}) : {u : unit | v <= w} =
    if w < v then begin let _ : {u : unit | 0Z <= (v - w - 1Z) * d} = () in let _ : {u : unit | (v - w - 1Z) * d = v * d - (w + 1Z) * d} = () in () end else ()
end
let (same_metres @ total) (b : bytes) (m : {m : made | made_from b m && Says.first b 0 = 2Z}) (n : {n : made | made_from b n && n.grid.h = m.grid.h && n.grid.d = m.grid.d})
    (down : bool) (k : {k : int | 0 <= k && k < (if down then m.grid.h else m.grid.d)}) : {u : unit | source_of m down k = source_of n down k} = ghost_ (
  opened b m; metres_told b m down k; metres_told b n down k; accepted b; Maps_numbers.sides_told b; measured_is b; Maps_refusals.grid_told b;
  let p = Bigint.( * ) 12_500Z (Bigint.( + ) (Bigint.of_int k) (Bigint.( + ) (Bigint.of_int k) 1Z)) in let size = Says.first b (if down then 6 else 5) in let last = Says.first b (if down then 1 else 2) in
  let v = Bigint.of_int (source_of m down k) in let w = Bigint.of_int (source_of n down k) in
  if v = -1Z then begin if w = -1Z then () else Between.below last w size p end
  else if w = -1Z then Between.below last v size p
  else begin Between.below v w size p; Between.below w v size p end)

let (same_sides @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n}) : {u : unit | n.grid.h = m.grid.h && n.grid.d = m.grid.d} = ghost_ (
  opened b m; opened b n; grid_from_def { b; g = m.grid }; grid_from_def { b; g = n.grid })
let (same_source @ total) (rows : row_one @ total) (columns : column_one @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n})
    (down : bool) (k : {k : int | 0 <= k && k < (if down then m.grid.h else m.grid.d)}) : {u : unit | source_of m down k = source_of n down k} = ghost_ (
  opened b m; same_sides b m n; accepted b; Maps_numbers.sides_told b; degrees_def b;
  if degrees b then begin
    grid_in_degrees b m;
    if down then begin row_in_degrees b m k; row_in_degrees b n k;
      rows (Says.first b 4) (Says.first b 6) (Says.first b 1) (Bigint.of_int k) (Bigint.of_int (source_of m true k)) (Bigint.of_int (source_of n true k)) end
    else begin column_in_degrees b m k; column_in_degrees b n k;
      columns (Says.first b 5) (Says.first b 2) (Bigint.of_int k) (Bigint.of_int (source_of m false k)) (Bigint.of_int (source_of n false k)) end end
  else same_metres b m n down k)
(* Two lists of the same length with the same numbers are the same. *)
let (same_list @ total) (x : int iarray) (y : {y : int iarray | Iarray.length y = Iarray.length x}) (each : ((k : {k : int | 0 <= k && k < Iarray.length x}) -> {u : unit | Walk_spec.at x k = Walk_spec.at y k}) @ total) : {u : unit | x === y} = ghost_ (
  Vox_iarray.extensional x y (fun k ->
    if 0 <= k && k < Iarray.length x then begin each k; Walk_spec.at_def x k; Walk_spec.at_def y k; Vox_iarray.at_get x k; Vox_iarray.at_get y k end
    else begin Vox_iarray.at_outside x k; Vox_iarray.at_outside y k end))
let (same_grid @ total) (rows : row_one @ total) (columns : column_one @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n}) : {u : unit | n.grid === m.grid} = ghost_ (
  opened b m; opened b n; same_sides b m n; grid_is { b; g = m.grid }; grid_is { b; g = n.grid };
  same_list m.grid.from_rows n.grid.from_rows (fun k -> same_source rows columns b m n true k; source_of_def m true k; source_of_def n true k);
  same_list m.grid.from_cols n.grid.from_cols (fun k -> same_source rows columns b m n false k; source_of_def m false k; source_of_def n false k))

(* {1 The distances and the threshold}  From what the laws say of them. *)

let (same_numbers @ total) (b : bytes) (m : made) (n : {n : made | n.grid === m.grid}) (k : int) (r : int) (c : int) : {u : unit | on_new b m k r c = on_new b n k r c && on_grid m r c = on_grid n r c} =
  on_new_def b m k r c; on_new_def b n k r c; source_of_def m true r; source_of_def m false c; source_of_def n true r; source_of_def n false c; on_grid_def m r c; on_grid_def n r c
let (same_stops @ total) (b : bytes) (m : made) (n : {n : made | n.grid === m.grid}) (y : int) (r : int) (c : int) :
    {u : unit | stops b m y r c = stops b n y r c && counts b m y r c = counts b n y r c && on_grid m r c = on_grid n r c} =
  stops_def b m y r c; stops_def b n y r c; counts_def b m y r c; counts_def b n y r c; same_numbers b m n 0 r c; same_numbers b m n 2 r c; same_numbers b m n 3 r c; same_numbers b m n 4 r c; same_numbers b m n (1 + y) r c
module Roots = struct
  open Bigint
  let (below @ total) (v : {v : t | 0Z <= v}) (w : {w : t | 0Z <= w && v * v < (w + 1Z) * (w + 1Z)}) : {u : unit | v <= w} =
    if w < v then begin let _ : {u : unit | 0Z <= (v - w - 1Z) * (v + w + 1Z)} = () in let _ : {u : unit | (v - w - 1Z) * (v + w + 1Z) = v * v - (w + 1Z) * (w + 1Z)} = () in () end else ()
end
let (not_more @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) (y : Distance_laws.year) (r : int) (c : {c : int | on_grid m r c && 0 < distance m y r c && 0 < distance n y r c}) :
    {u : unit | distance m y r c <= distance n y r c} = ghost_ (
  same_stops b m n y r c; let e = one_near b n y r c in same_stops b m n y e.line e.column; none_nearer b m y r c e.line e.column;
  Squares.square_def (Bigint.of_int (distance m y r c)); Squares.square_def (Bigint.of_int (distance n y r c + 1)); Roots.below (Bigint.of_int (distance m y r c)) (Bigint.of_int (distance n y r c)))
let (some_edge @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) (y : Distance_laws.year) (r : int) (c : {c : int | on_grid m r c && 0 < distance m y r c}) :
    {u : unit | distance n y r c <> -1} = ghost_ (
  same_stops b m n y r c; at_edge b m y r c; at_edge b n y r c; if stops b m y r c then () else if counts b m y r c <> 1 then not_known b m y r c
  else begin let e = one_near b m y r c in same_stops b m n y e.line e.column; if distance n y r c = -1 then no_edge b n y r c e.line e.column else () end)
let (same_distance @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) (y : Distance_laws.year) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | distance m y r c = distance n y r c} = ghost_ (
  same_stops b m n y r c; at_edge b m y r c; at_edge b n y r c;
  if 0 < distance m y r c then begin some_edge b m n y r c; if 0 < distance n y r c then begin not_more b m n y r c; not_more b n m y r c end else () end
  else if 0 < distance n y r c then some_edge b n m y r c else ())
let (same_far @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) (y : Distance_laws.year) : {u : unit | far_of m y === far_of n y} = ghost_ (
  opened b m; opened b n; far_of_def m y; far_of_def n y;
  distances_right_def { x = { f = { b; g = m.grid }; y = 1 }; l = m.mark1 } m.far1; distances_right_def { x = { f = { b; g = m.grid }; y = 2 }; l = m.mark2 } m.far2; distances_right_def { x = { f = { b; g = m.grid }; y = 3 }; l = m.mark3 } m.far3;
  distances_right_def { x = { f = { b; g = n.grid }; y = 1 }; l = n.mark1 } n.far1; distances_right_def { x = { f = { b; g = n.grid }; y = 2 }; l = n.mark2 } n.far2; distances_right_def { x = { f = { b; g = n.grid }; y = 3 }; l = n.mark3 } n.far3;
  same_list (far_of m y) (far_of n y) (fun p ->
    let f = { b; g = m.grid } in place_is f p; let r = Walk_spec.row m.grid.d p in let c = Walk_spec.col m.grid.d p in on_grid_def m r c;
    Maps_spec.spot_def m.grid.d r c; whole_def (Bigint.of_int p); distance_def m y r c; distance_def n y r c; same_distance b m n y r c))

let rec (same_column @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) (x : nearer) (c : {c : int | 0 <= c && c < m.grid.d}) (h : {h : int | 0 <= h && h <= m.grid.h}) :
    {u : unit | in_column b m x c h = in_column b n x c h} = ghost_ (
  in_column_def b m x c h; in_column_def b n x c h;
  if h = 0 then () else begin
    let r = h - 1 in on_grid_def m r c; same_column b m n x c r; tally_def b m x r c; tally_def b n x r c; gone_def b m r c; gone_def b n r c;
    same_numbers b m n 0 r c; same_stops b m n 1 r c; same_stops b m n 3 r c; same_distance b m n 1 r c end)
[@@decreases let h : int = h in h]
let rec (same_columns @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) (x : nearer) (d : {d : int | 0 <= d && d <= m.grid.d}) :
    {u : unit | in_columns b m x m.grid.h d = in_columns b n x m.grid.h d} = ghost_ (
  opened b m; in_columns_def b m x m.grid.h d; in_columns_def b n x m.grid.h d; if d = 0 then () else begin same_column b m n x (d - 1) m.grid.h; same_columns b m n x (d - 1) end)
[@@decreases let d : int = d in d]
let (same_lost @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) (x : nearer) : {u : unit | lost_pixels b m x = lost_pixels b n x} = ghost_ (
  opened b m; lost_pixels_def b m x; lost_pixels_def b n x; same_columns b m n x m.grid.d)

(* "No edge" is not said when a threshold is right, a threshold begins at no larger distance than another one, and is no later bin. *)
let (not_both @ total) (b : bytes) (m : {m : made | made_from b m && found m}) (n : {n : made | made_from b n && n.grid === m.grid}) : {u : unit | match n.limit with No_edge -> false | _ -> true} = ghost_ (
  found_def m; match n.limit with
  | No_edge -> threshold_told b m; let e = least_told b m in let s = one_near b m 1 e.line e.column in same_stops b m n 1 s.line s.column; no_edge_told b n s.line s.column
  | _ -> ())
let (least_first @ total) (b : bytes) (m : {m : made | made_from b m && found m}) (n : {n : made | made_from b n && n.grid === m.grid}) :
    {u : unit | match m.limit, n.limit with Within (low, _, _), Within (other, _, _) -> other <= low | _ -> true} = ghost_ (
  let e = least_told b m in let r = e.line in let c = e.column in same_numbers b m n 0 r c; same_stops b m n 1 r c; same_stops b m n 3 r c; gone_def b m r c; gone_def b n r c; same_distance b m n 1 r c; smallest_told b n r c)
let (first_bin @ total) (b : bytes) (m : {m : made | made_from b m && found m}) (n : {n : made | made_from b n && n.grid === m.grid}) :
    {u : unit | match m.limit, n.limit with Within (low, k, _), Within (other, j, _) -> low <> other || j <= k | _ -> true} = ghost_ (
  match m.limit, n.limit with
  | Within (low, k, _), Within (other, _, _) ->
    if low = other then begin threshold_told b m; first_bin_told b n (k + 1); hold_def b m low (k + 1); hold_def b n low (k + 1); same_lost b m n Any; same_lost b m n (Than (low + 25 * (k + 1))) end else ()
  | _ -> ())
let (same_limit @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) : {u : unit | m.limit === n.limit} = ghost_ (
  no_loss_told b m; no_loss_told b n; same_lost b m n Any; found_def m; found_def n;
  match m.limit, n.limit with
  | Within (_, _, _), Within (_, _, _) -> least_first b m n; least_first b n m; first_bin b m n; first_bin b n m; threshold_told b m; threshold_told b n
  | Within (_, _, _), _ -> not_both b m n
  | _, Within (_, _, _) -> not_both b n m
  | _ -> ())

let (same_doubt @ total) (b : bytes) (m : made) (n : {n : made | n.grid === m.grid}) (d : doubt) : {u : unit | in_doubt b m d = in_doubt b n d} =
  in_doubt_def b m d; in_doubt_def b n d;
  match d with Side down -> side_decided_def b m down; side_decided_def b n down | Place (down, k) -> place_decided_def b m down k; place_decided_def b n down k; source_of_def m down k; source_of_def n down k
let (same_sure @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) : {u : unit | m.sure = n.sure} = ghost_ (
  if m.sure then begin if n.sure then () else begin let d = unsure_told b n in same_doubt b m n d; sure_told b m d end end
  else if n.sure then begin let d = unsure_told b m in same_doubt b m n d; sure_told b n d end else ())

(* {1 What is written} *)

let rec (same_parts @ total) (b : bytes) (m : made) (n : {n : made | n.grid === m.grid && n.far1 === m.far1 && n.far2 === m.far2 && n.far3 === m.far3}) (k : int) : {u : unit | from_part b m k === from_part b n k} =
  from_part_def b m k; from_part_def b n k; parts_def m; parts_def n; part_def b m k; part_def b n k; if 0 <= k && k < parts m then same_parts b m n (k + 1) else ()
[@@decreases let k : int = k in let n : int = parts m in if 0 <= k && k < n then n - k else 0]
(* Two answers for one file have the same bytes and the same page. *)
let (only_one @ total) (rows : row_one @ total) (columns : column_one @ total) (b : bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n}) : {u : unit | out b m === out b n && page (Made m) === page (Made n)} = ghost_ (
  same_grid rows columns b m n; same_far b m n 1; same_far b m n 2; same_far b m n 3; far_of_def m 1; far_of_def m 2; far_of_def m 3; far_of_def n 1; far_of_def n 2; far_of_def n 3;
  same_limit b m n; same_sure b m n; out_def b m; out_def b n; same_parts b m n 0; page_def (Made m); page_def (Made n))
(* A reason of which there is a fault, and none that comes before it, is the one that is said. *)
let (only_reason @ total) (b : bytes) (why : {w : reason | refused b === Some w}) (other : {w : reason | match w with Size m | Value m -> 0 <= m && m <= 4 | _ -> true})
    (f : {f : Maps_refusals.Fault.fault | Maps_refusals.Fault.wrong b f && Maps_refusals.Fault.rank f = Maps_refusals.Fault.rank_said other})
    (first : ((g : {g : Maps_refusals.Fault.fault | Maps_refusals.Fault.wrong b g}) -> {u : unit | Maps_refusals.Fault.rank_said other <= Maps_refusals.Fault.rank g}) @ total) : {u : unit | other === why} =
  Maps_page.names_a_map b why; Maps_refusals.first_told b why f; first (Maps_refusals.something_wrong b why); Maps_refusals.Fault.rank_said_def why; Maps_refusals.Fault.rank_said_def other
