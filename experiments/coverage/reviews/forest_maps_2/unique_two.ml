(* Two answers for the same file that satisfy the last statements. *)
open Maps_spec
open Maps_laws
open Distance_laws
let (slope_next @ total) (b : Bytes_spec.bytes) (r : int) (c : int) (s : int) (e : bool) (t : {t : int | -1 <= t - s && t - s <= 1}) (f : bool)
    (_p : {u : unit | Slope_laws.slope_told b r c s e && Slope_laws.slope_told b r c t f}) : {u : unit | s = t && e = f} =
  Slope_laws.slope_told_def b r c s e; Slope_laws.slope_told_def b r c t f

let (same_on @ total) (b : Bytes_spec.bytes) (m : made) (n : {n : made | n.grid === m.grid}) (k : int) (r : int) (c : int) : {u : unit | on_new b m k r c = on_new b n k r c && on_grid m r c = on_grid n r c} =
  on_new_def b m k r c; on_new_def b n k r c; source_of_def m true r; source_of_def m false c; source_of_def n true r; source_of_def n false c; on_grid_def m r c; on_grid_def n r c
let (same_stops @ total) (b : Bytes_spec.bytes) (m : made) (n : {n : made | n.grid === m.grid}) (y : int) (r : int) (c : int) : {u : unit | stops b m y r c = stops b n y r c && counts b m y r c = counts b n y r c && on_grid m r c = on_grid n r c} =
  same_on b m n 0 r c; same_on b m n 2 r c; same_on b m n 3 r c; same_on b m n 4 r c; same_on b m n (1 + y) r c; counts_def b m y r c; counts_def b n y r c; stops_def b m y r c; stops_def b n y r c
module Q = struct open Bigint
  let (below @ total) (v : {v : t | 0Z <= v}) (w : {w : t | 0Z <= w && v * v < (w + 1Z) * (w + 1Z)}) : {u : unit | v <= w} =
    if w < v then begin let _ : {u : unit | 0Z <= (v - w - 1Z) * (v + w + 1Z)} = () in let _ : {u : unit | (v - w - 1Z) * (v + w + 1Z) = v * v - (w + 1Z) * (w + 1Z)} = () in () end else () end
let (half @ total) (b : Bytes_spec.bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) (y : year) (r : int) (c : {c : int | on_grid m r c && 0 < distance m y r c && 0 < distance n y r c}) :
    {u : unit | distance m y r c <= distance n y r c} = ghost_ (
  same_stops b m n y r c; let e = one_near b n y r c in same_stops b m n y e.line e.column; none_nearer b m y r c e.line e.column;
  Squares.square_def (Bigint.of_int (distance m y r c)); Squares.square_def (Bigint.of_int (distance n y r c + 1)); Q.below (Bigint.of_int (distance m y r c)) (Bigint.of_int (distance n y r c)))
let (none @ total) (b : Bytes_spec.bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) (y : year) (r : int) (c : {c : int | on_grid m r c && 0 < distance m y r c}) : {u : unit | distance n y r c <> -1} = ghost_ (
  same_stops b m n y r c; at_edge b m y r c; at_edge b n y r c; if stops b m y r c then () else if counts b m y r c <> 1 then not_known b m y r c
  else begin let e = one_near b m y r c in same_stops b m n y e.line e.column; if distance n y r c = -1 then no_edge b n y r c e.line e.column else () end)
let (distance_one @ total) (b : Bytes_spec.bytes) (m : {m : made | made_from b m}) (n : {n : made | made_from b n && n.grid === m.grid}) (y : year) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | distance m y r c = distance n y r c} = ghost_ (
  same_stops b m n y r c; at_edge b m y r c; at_edge b n y r c;
  if 0 < distance m y r c then begin none b m n y r c; if 0 < distance n y r c then begin half b m n y r c; half b n m y r c end else () end
  else if 0 < distance n y r c then none b n m y r c else ())
(* Two sources of the same new row, one of them next to the other or none: the same. *)
