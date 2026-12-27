(* The landforms as the pipeline for land cover on terrain takes them: [Zone.rows] with the codes 1 to
   11, 13 and 14 for no landform, and 15 outside. *)
open Landforms_spec
open Ring

let[@def] rec row_same (g : grid) (z : Zone.rows) (r : int) (n : int) =
  if 0 < n then Terrain_zone.at z r (n - 1) = at g r (n - 1) && row_same g z r (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec rows_same (g : grid) (z : Zone.rows) (m : int) =
  if 0 < m then Terrain_zone.width z (m - 1) = width g (m - 1) && row_same g z (m - 1) (width g (m - 1)) && rows_same g z (m - 1)
  else true
[@@decreases let m : int = m in if 0 < m then m else 0]

let[@def] is_forms (g : grid) (z : Zone.rows) = Iarray.length z = Iarray.length g && rows_same g z (Iarray.length g)

let rec (check_row @ total) (g : grid) (z : Zone.rows) (r : int) (n : {n : int | 0 <= n}) : {b : bool | b = row_same g z r n} =
  ghost_ (row_same_def g z r n);
  if n = 0 then true else Terrain_zone.value z r (n - 1) = value g r (n - 1) && check_row g z r (n - 1)
[@@decreases let n : int = n in n]

let rec (check_rows @ total) (g : grid) (z : Zone.rows) (m : {m : int | 0 <= m}) : {b : bool | b = rows_same g z m} =
  ghost_ (rows_same_def g z m);
  if m = 0 then true
  else Terrain_zone.width_of z (m - 1) = width_of g (m - 1) && check_row g z (m - 1) (width_of g (m - 1)) && check_rows g z (m - 1)
[@@decreases let m : int = m in m]

(* The same number at every place, and 15 in the one where the other has none. *)
let rec (row_at @ total) (g : grid) (z : Zone.rows) (r : int) (n : {n : int | 0 <= n && row_same g z r n})
    (i : {i : int | 0 <= i && i < n}) : {u : unit | Terrain_zone.at z r i = at g r i} =
  row_same_def g z r n;
  if i = n - 1 then () else row_at g z r (n - 1) i
[@@decreases let n : int = n in n]

let rec (rows_at @ total) (g : grid) (z : Zone.rows) (m : {m : int | 0 <= m && rows_same g z m})
    (r : {r : int | 0 <= r && r < m}) : {u : unit | Terrain_zone.width z r = width g r && row_same g z r (width g r)} =
  rows_same_def g z m;
  if r = m - 1 then () else rows_at g z (m - 1) r
[@@decreases let m : int = m in m]

let (every_place @ total) (g : grid) (z : {z : Zone.rows | is_forms g z}) (r : int) (i : int) :
    {u : unit | if 0 <= i && i < width g r then Terrain_zone.at z r i = at g r i else Terrain_zone.at z r i = 15} =
  is_forms_def g z; width_range g r; width_def g r; Terrain_zone.width_def z r;
  let n : {n : int | n = Iarray.length g && 0 <= n} = Iarray.length g in
  if 0 <= r && r < n then begin
    rows_at g z n r;
    if 0 <= i && i < width g r then row_at g z r (width g r) i else Terrain_zone.beyond z r i
  end else Terrain_zone.beyond z r i

(* 13 and 14 have no kind of terrain, so that pipeline counts them as land without a landform. *)
let (no_kind @ total) (_ : unit) : {u : unit | Terrain_spec.terrain 13 = -1 && Terrain_spec.terrain 14 = -1} =
  Terrain_spec.terrain_def 13; Terrain_spec.terrain_def 14;
  let t = { Codes.first = 1; answers = Terrain_spec.kinds; other = -1 } in
  Codes.listed_def t 13; Codes.listed_def t 14; Codes.unknown t 13; Codes.unknown t 14

(* [same]: the zone has the codes of the map. When it is not set, the zone is of no use. *)
type handed = { same : bool; forms : Zone.rows }

let code (v : int) : Zone.code = if 0 <= v && v <= 15 then v else failwith "code out of range"

let hand_over (g : grid) : {h : handed | h.same = is_forms g h.forms} =
  let row (r : int) : Zone.row =
    let l = (Iarray.init : int -> local_ (int -> Zone.code) -> Zone.code iarray) (width_of g r) (fun i -> code (value g r i)) in
    if Iarray.length l <= 40_000 then l else failwith "row too long" in
  let z = (Iarray.init : int -> local_ (int -> Zone.row) -> Zone.row iarray) (Iarray.length g) row in
  let z : Zone.rows = if Iarray.length z <= 40_000 then z else failwith "too many rows" in
  ghost_ (is_forms_def g z);
  let same = Iarray.length z = Iarray.length g && check_rows g z (Iarray.length g) in
  { same; forms = z }
