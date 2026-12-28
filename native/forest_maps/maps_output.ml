(* Program A: all bytes of OUT, read back as numbers. *)
open Bytes_spec
open Bytes_laws
open Maps_spec
open Maps
open Maps_laws
open Distance_laws
open Lists

(* {1 The bytes one behind the other} *)

(* What [Maps_program.next] gives from part [k] on. *)
let[@def] rec from_part (b : bytes) (m : made) (k : int) : int list = if 0 <= k && k < parts m then Words.append (part b m k) (from_part b m (k + 1)) else []
[@@decreases let k : int = k in let n : int = parts m in if 0 <= k && k < n then n - k else 0]
let (written @ total) (b : bytes) (m : {m : made | made_from b m}) : {u : unit | Maps_program.can_write b m} = ghost_ (made_from_def b m; Maps_program.can_write_def b m)

(* Asking until there is no more gives exactly these bytes. The runner asks in the same way. *)
let rec (all_asked @ total) (s : string) (j : {j : Maps_read.job | Maps_read.is_job (Vox_string_view.contents s) j}) (m : {m : made | Maps_program.can_write (Vox_string_view.contents s) m})
    (q : {q : Maps_program.place | Maps_program.is_place m q} @ unique) (k : {k : int | k = q.k && 0 <= k} @ ghost) : {l : int list | l === from_part (Vox_string_view.contents s) m k} =
  ghost_ (from_part_def (Vox_string_view.contents s) m k);
  match Maps_program.next s j m q with
  | Maps_program.Done -> []
  | Maps_program.Bytes (l, later) -> Words.append l (all_asked s j m later (ghost_ (k + 1)))
[@@decreases let k : int = k in let n : int = parts m in if 0 <= k && k < n then n - k else 0]

(* {1 The numbers} *)

(* The change of a period, its loss and its gain, from the two states: their difference when both are known. *)
let[@def] three (a : int) (b : int) (after : int list) : int list =
  if known a && known b then (a - b) :: (if a > b then 1 else 0) :: (if b > a then 1 else 0) :: after else 2 :: -1 :: -1 :: after
(* The 29 numbers of the pixel in row [r] and column [c]. *)
let[@def] numbers (b : bytes) (m : made) (r : int) (c : int) : int list =
  let s1 = on_new b m 2 r c in let s2 = on_new b m 3 r c in let s3 = on_new b m 4 r c in
  let t1 = counts b m 1 r c in let t2 = counts b m 2 r c in let t3 = counts b m 3 r c in
  on_new b m 0 r c :: on_new b m 1 r c :: s1 :: s2 :: s3 :: t1 :: t2 :: t3
    :: three s1 s2 (three s2 s3 (three s1 s3 (three t1 t2 (three t2 t3 (three t1 t3 [distance m 1 r c; distance m 2 r c; distance m 3 r c])))))
(* Their bytes: the second has four, the others one each up to the three distances. *)
let[@def] widths (u : unit) : int list = [1; 4; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 4; 4; 4]

let (period_read @ total) (a : {a : int | -1 <= a && a <= 1}) (b : {b : int | -1 <= b && b <= 1}) (after : int list) (more : int list) (r : {r : int list | read more after === Some r}) :
    {u : unit | read (1 :: 1 :: 1 :: more) (period a b after) === Some (three a b r)} =
  change_told a b; known_def a; known_def b; period_def a b after; three_def a b r; let v = change a b in
  let l2 = one (gain v) after in let l1 = one (loss v) l2 in
  read_one (gain v) after more; read_one (loss v) l2 (1 :: more); read_one v l1 (1 :: 1 :: more)

let (periods_read @ total) (a : {a : int | -1 <= a && a <= 1}) (b : {b : int | -1 <= b && b <= 1}) (c : {c : int | -1 <= c && c <= 1}) (after : int list) (more : int list) (r : {r : int list | read more after === Some r}) :
    {u : unit | read (1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: more) (periods a b c after) === Some (three a b (three b c (three a c r)))} =
  periods_def a b c after; let w1 = 1 :: 1 :: 1 :: more in let w2 = 1 :: 1 :: 1 :: w1 in
  period_read a c after more r; let l1 = period a c after in let r1 = three a c r in period_read b c l1 w1 r1; let l2 = period b c l1 in let r2 = three b c r1 in period_read a b l2 w2 r2

(* A distance fits in four bytes. *)
let (distance_small @ total) (b : bytes) (m : {m : made | made_from b m}) (y : Distance_laws.year) (r : int) (c : {c : int | on_grid m r c}) : {u : unit | -1 <= distance m y r c && distance m y r c <= 600_000_000} = ghost_ (
  opened b m; on_grid_def m r c; at_edge b m y r c; let v = distance m y r c in
  if 0 < v then begin
    let e = one_near b m y r c in none_nearer b m y r c e.line e.column; apart_is m r c e.line e.column; Squares.square_def (Bigint.of_int v);
    let w = Bigint.of_int v in if Bigint.( < ) 600_000_000Z w then begin let _ : {u : unit | Bigint.( <= ) (Bigint.( * ) 600_000_000Z 600_000_000Z) (Bigint.( * ) w w)} = () in () end else () end else ())

let (pixel_read @ total) (b : bytes) (m : {m : made | made_from b m}) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | read (widths ()) (pixel_bytes { b; g = m.grid } r c (distance m 1 r c) (distance m 2 r c) (distance m 3 r c)) === Some (numbers b m r c)} = ghost_ (
  opened b m; let f = { b; g = m.grid } in
  taken_told b m 0 r c; taken_told b m 1 r c; taken_told b m 2 r c; taken_told b m 3 r c; taken_told b m 4 r c; state_told b m 1 r c; state_told b m 2 r c; state_told b m 3 r c;
  let v0 = on_new b m 0 r c in let v1 = on_new b m 1 r c in let s1 = on_new b m 2 r c in let s2 = on_new b m 3 r c in let s3 = on_new b m 4 r c in
  let t1 = counts b m 1 r c in let t2 = counts b m 2 r c in let t3 = counts b m 3 r c in
  Maps_refusals.Fault.value_def 0 v0; Maps_refusals.Fault.value_def 1 v1; Maps_refusals.Fault.value_def 2 s1; Maps_refusals.Fault.value_def 3 s2; Maps_refusals.Fault.value_def 4 s3;
  let d1 = distance m 1 r c in let d2 = distance m 2 r c in let d3 = distance m 3 r c in
  distance_small b m 1 r c; distance_small b m 2 r c; distance_small b m 3 r c;
  pixel_bytes_def f r c d1 d2 d3; widths_def (); numbers_def b m r c; read_def [] [];
  let l3 = four d3 [] in read_four d3 [] []; let l2 = four d2 l3 in read_four d2 l3 [4]; let l1 = four d1 l2 in read_four d1 l2 [4; 4];
  let w = [4; 4; 4] in let e = [d1; d2; d3] in
  periods_read t1 t2 t3 l1 w e; let p1 = periods t1 t2 t3 l1 in let e1 = three t1 t2 (three t2 t3 (three t1 t3 e)) in
  let w1 = 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: w in
  periods_read s1 s2 s3 p1 w1 e1; let p2 = periods s1 s2 s3 p1 in let w2 = 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: w1 in
  let q3 = one t3 p2 in read_one t3 p2 w2; let q2 = one t2 q3 in read_one t2 q3 (1 :: w2); let q1 = one t1 q2 in read_one t1 q2 (1 :: 1 :: w2);
  let o3 = one s3 q1 in read_one s3 q1 (1 :: 1 :: 1 :: w2); let o2 = one s2 o3 in read_one s2 o3 (1 :: 1 :: 1 :: 1 :: w2); let o1 = one s1 o2 in read_one s1 o2 (1 :: 1 :: 1 :: 1 :: 1 :: w2);
  let n1 = four v1 o1 in read_four v1 o1 (1 :: 1 :: 1 :: 1 :: 1 :: 1 :: w2); read_one v0 n1 (4 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: w2))

(* {1 Where each number is in OUT} *)

(* Where part [k] begins: 4 bytes for each new row and column, and then 41 for each pixel. *)
let[@def] offset (m : made) (k : int) : Bigint.t =
  let sides = m.grid.h + m.grid.d in let k = Bigint.of_int k in let s = Bigint.of_int sides in
  if Bigint.( <= ) k s then Bigint.( * ) 4Z k else Bigint.( + ) (Bigint.( * ) 4Z s) (Bigint.( * ) 41Z (Bigint.sub k s))

let (four_size @ total) (v : int) (after : int list) : {u : unit | size (four v after) = Bigint.( + ) 4Z (size after)} =
  four_def v after; match four v after with
  | a :: b :: c :: d :: l -> size_def (a :: b :: c :: d :: l); size_def (b :: c :: d :: l); size_def (c :: d :: l); size_def (d :: l)
  | _ -> ()
let (one_size @ total) (v : int) (after : int list) : {u : unit | size (one v after) = Bigint.( + ) 1Z (size after)} = one_def v after; size_def (one v after)
let (periods_size @ total) (a : int) (b : int) (c : int) (after : int list) : {u : unit | size (periods a b c after) = Bigint.( + ) 9Z (size after)} =
  let three (a : int) (b : int) (after : int list) : {u : unit | size (period a b after) = Bigint.( + ) 3Z (size after)} =
    period_def a b after; let v = change a b in let l2 = one (gain v) after in let l1 = one (loss v) l2 in one_size (gain v) after; one_size (loss v) l2; one_size v l1 in
  periods_def a b c after; let l2 = period a c after in let l1 = period b c l2 in three a c after; three b c l2; three a b l1
let (pixel_size @ total) (f : frame) (r : int) (c : int) (d1 : int) (d2 : int) (d3 : int) : {u : unit | size (pixel_bytes f r c d1 d2 d3) = 41Z} =
  pixel_bytes_def f r c d1 d2 d3; size_def [];
  let s1 = taken f 2 r c in let s2 = taken f 3 r c in let s3 = taken f 4 r c in let t1 = state f 1 r c in let t2 = state f 2 r c in let t3 = state f 3 r c in
  let l3 = four d3 [] in let l2 = four d2 l3 in let l1 = four d1 l2 in four_size d3 []; four_size d2 l3; four_size d1 l2;
  let p1 = periods t1 t2 t3 l1 in let p2 = periods s1 s2 s3 p1 in periods_size t1 t2 t3 l1; periods_size s1 s2 s3 p1;
  let q3 = one t3 p2 in let q2 = one t2 q3 in let q1 = one t1 q2 in one_size t3 p2; one_size t2 q3; one_size t1 q2;
  let o3 = one s3 q1 in let o2 = one s2 o3 in let o1 = one s1 o2 in one_size s3 q1; one_size s2 o3; one_size s1 o2;
  let n1 = four (taken f 1 r c) o1 in four_size (taken f 1 r c) o1; one_size (taken f 0 r c) n1
let (part_size @ total) (b : bytes) (m : made) (k : {k : int | 0 <= k && k < 1_000_000_000 && 0 <= m.grid.h && m.grid.h <= 16_777_216 && 0 <= m.grid.d && m.grid.d <= 16_777_216}) :
    {u : unit | size (part b m k) = Bigint.sub (offset m (k + 1)) (offset m k) && Bigint.( <= ) 0Z (offset m k)} =
  part_def b m k; offset_def m k; offset_def m (k + 1); size_def []; let g = m.grid in
  if k < g.h then four_size (Walk_spec.at g.from_rows k) [] else if k < g.h + g.d then four_size (Walk_spec.at g.from_cols (k - g.h)) []
  else begin let p = k - g.h - g.d in pixel_size { b; g } (Walk_spec.row g.d p) (Walk_spec.col g.d p) (Walk_spec.at m.far1 p) (Walk_spec.at m.far2 p) (Walk_spec.at m.far3 p) end

let rec (from_there @ total) (b : bytes) (m : {m : made | made_from b m}) (i : {i : int | 0 <= i && i <= parts m}) (k : {k : int | i <= k && k <= parts m}) :
    {u : unit | drop (from_part b m i) (Bigint.sub (offset m k) (offset m i)) === from_part b m k && Bigint.( <= ) (offset m i) (offset m k)
      && size (from_part b m i) = Bigint.sub (offset m (parts m)) (offset m i)} = ghost_ (
  opened b m; written b m; Maps_program.parts_are b m; from_part_def b m i; size_def []; drop_def (from_part b m i) 0Z;
  if i = parts m then () else begin
    let later = from_part b m (i + 1) in part_size b m i; size_above (part b m i); sizes (part b m i) later;
    if k = i then from_there b m (i + 1) (i + 1) else begin
      from_there b m (i + 1) k; let n = Bigint.sub (offset m k) (offset m (i + 1)) in past (part b m i) later n;
      let _ : {u : unit | Bigint.add (size (part b m i)) n = Bigint.sub (offset m k) (offset m i)} = () in () end end)
[@@decreases let i : int = i in let n : int = parts m in if 0 <= i && i <= n then n - i else 0]

(* OUT has 4 bytes for each new row and each new column, and 41 for each pixel. *)
let[@def] out (b : bytes) (m : made) = from_part b m 0
let (size_told @ total) (b : bytes) (m : {m : made | made_from b m}) :
    {u : unit | let h = Bigint.of_int m.grid.h in let d = Bigint.of_int m.grid.d in size (out b m) = Bigint.( + ) (Bigint.( * ) 4Z (Bigint.( + ) h d)) (Bigint.( * ) 41Z (Bigint.( * ) h d))} = ghost_ (
  opened b m; written b m; Maps_program.parts_are b m; out_def b m; from_there b m 0 0; offset_def m 0; offset_def m (parts m))
(* The source row of new row [r] is the number at byte 4 r. *)
let (row_at @ total) (b : bytes) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < m.grid.h}) :
    {u : unit | read [4] (drop (out b m) (Bigint.( * ) 4Z (Bigint.of_int r))) === Some [source_of m true r]} = ghost_ (
  opened b m; written b m; Maps_program.parts_are b m; out_def b m; from_there b m 0 r; offset_def m 0; offset_def m r; from_part_def b m r; part_def b m r; source_told b m true r; source_of_def m true r;
  let v = Walk_spec.at m.grid.from_rows r in accepted b; read_def [] []; read_four v [] []; read_first [4] (part b m r) (from_part b m (r + 1)))
(* The source column of new column [c] is the one at byte 4 (rows + c). *)
let (column_at @ total) (b : bytes) (m : {m : made | made_from b m}) (c : {c : int | 0 <= c && c < m.grid.d}) :
    {u : unit | read [4] (drop (out b m) (Bigint.( * ) 4Z (Bigint.( + ) (Bigint.of_int m.grid.h) (Bigint.of_int c)))) === Some [source_of m false c]} = ghost_ (
  opened b m; written b m; Maps_program.parts_are b m; let k = m.grid.h + c in out_def b m; from_there b m 0 k; offset_def m 0; offset_def m k; from_part_def b m k; part_def b m k;
  source_told b m false c; source_of_def m false c; let v = Walk_spec.at m.grid.from_cols c in accepted b; read_def [] []; read_four v [] []; read_first [4] (part b m k) (from_part b m (k + 1)))
(* The 29 numbers of the pixel in row [r] and column [c] begin at byte 4 (rows + columns) + 41 (r columns + c). *)
let (pixel_at @ total) (b : bytes) (m : {m : made | made_from b m}) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | let h = Bigint.of_int m.grid.h in let d = Bigint.of_int m.grid.d in
      read (widths ()) (drop (out b m) (Bigint.( + ) (Bigint.( * ) 4Z (Bigint.( + ) h d)) (Bigint.( * ) 41Z (Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) d) (Bigint.of_int c))))) === Some (numbers b m r c)} = ghost_ (
  opened b m; written b m; Maps_program.parts_are b m; new_place b m r c; on_grid_def m r c; spot_is m.grid.d m.grid.h r c;
  let p = spot m.grid.d r c in let k = m.grid.h + m.grid.d + p in out_def b m; from_there b m 0 k; offset_def m 0; offset_def m k; from_part_def b m k; part_def b m k; pixel_read b m r c;
  distance_def m 1 r c; distance_def m 2 r c; distance_def m 3 r c; far_of_def m 1; far_of_def m 2; far_of_def m 3;
  read_first (widths ()) (part b m k) (from_part b m (k + 1)))
