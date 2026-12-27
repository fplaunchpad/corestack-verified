(* The landforms as the pipeline for land cover on terrain takes them: [Zone.rows] with the codes 1 to
   11, 13 and 14 for no landform, and 15 outside. *)
open Landforms_spec
open Ring
open Landforms
open Landforms_laws

let[@def] rec row_same (g : grid) (z : Zone.rows) (r : int) (n : int) =
  if 0 < n then Terrain_zone.at z r (n - 1) = at g r (n - 1) && row_same g z r (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec rows_same (g : grid) (z : Zone.rows) (m : int) =
  if 0 < m then Terrain_zone.width z (m - 1) = width g (m - 1) && row_same g z (m - 1) (width g (m - 1)) && rows_same g z (m - 1)
  else true
[@@decreases let m : int = m in if 0 < m then m else 0]

let[@def] is_forms (g : grid) (z : Zone.rows) = Iarray.length z = Iarray.length g && rows_same g z (Iarray.length g)

let rec (row_when @ total) (g : grid) (z : Zone.rows) (r : int) (n : {n : int | 0 <= n})
    (each : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | Terrain_zone.at z r i = at g r i}) @ total) : {u : unit | row_same g z r n} =
  row_same_def g z r n;
  if n = 0 then () else begin
    let k : {k : int | k = n - 1 && 0 <= k} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < k}) : {u : unit | Terrain_zone.at z r i = at g r i} = each i in
    row_when g z r k fewer; each k
  end
[@@decreases let n : int = n in n]

let rec (rows_when @ total) (g : grid) (z : Zone.rows) (m : {m : int | 0 <= m})
    (each : ((r : {r : int | 0 <= r && r < m}) -> {u : unit | Terrain_zone.width z r = width g r && row_same g z r (width g r)}) @ total) :
    {u : unit | rows_same g z m} =
  rows_same_def g z m;
  if m = 0 then () else begin
    let k : {k : int | k = m - 1 && 0 <= k} = m - 1 in
    let (fewer @ total) (r : {r : int | 0 <= r && r < k}) : {u : unit | Terrain_zone.width z r = width g r && row_same g z r (width g r)} = each r in
    rows_when g z k fewer; each k
  end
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

module Codes_ = struct
  type key = { g : grid; r : int }
  type elem = Zone.code
  let[@def] test (k : key) (i : int) (v : Zone.code) = let v : int = v in v = at k.g k.r i
end
module Codes_of = Filled.Filled (Codes_)

module Rows_ = struct
  type key = { g : grid }
  type elem = Zone.row
  let[@def] test (k : key) (r : int) (l : Zone.row) =
    Iarray.length l = width k.g r && Codes_of.all { g = k.g; r } 0 l (width k.g r)
end
module Rows_of = Filled.Filled (Rows_)

(* The classes of an answer. *)
let hand_over (rule : rule) (m : maps) (o : {o : yes | right rule m o}) : {z : Zone.rows | is_forms o.classes z} =
  let g : grid = o.classes in
  let m' : {m : int | m = Iarray.length g && 0 <= m && m <= 40_000} = Iarray.length g in
  let rows : Rows_.key = { g } in
  let line (r : {r : int | 0 <= r && r < m'}) : {l : Zone.row | Rows_.test rows r l} =
    let n : {n : int | n = width g r && 0 <= n && n <= 40_000} = width_of g r in
    let codes : Codes_.key = { g; r } in
    let one (i : {i : int | 0 <= i && i < n}) : {v : Zone.code | Codes_.test codes i v} =
      ghost_ (same_width rule m o r; class_range rule m o r i);
      let v : Zone.code = value g r i in
      ghost_ (Codes_.test_def codes i v);
      v in
    let l : Zone.row = Codes_of.fill codes n one 0 n in
    ghost_ (Rows_.test_def rows r l);
    l in
  let z : Zone.rows = Rows_of.fill rows m' line 0 m' in
  ghost_ (
    let (row @ total) (r : {r : int | 0 <= r && r < m'}) : {u : unit | Terrain_zone.width z r = width g r && row_same g z r (width g r)} =
      let l : Zone.row = Iarray.Refined.get z r in
      Rows_of.at rows 0 z m' r; Rows_of.good_def rows 0 z r; Rows_.test_def rows r l; Terrain_zone.width_def z r; width_range g r;
      let n : {n : int | n = width g r && 0 <= n} = width g r in
      let codes : Codes_.key = { g; r } in
      let (each @ total) (i : {i : int | 0 <= i && i < n}) : {u : unit | Terrain_zone.at z r i = at g r i} =
        Codes_of.at codes 0 l n i; Codes_of.good_def codes 0 l i; Codes_.test_def codes i (Iarray.Refined.get l i);
        Terrain_zone.at_def z r i; Zone.pixel_def l i in
      row_when g z r n each in
    is_forms_def g z; rows_when g z m' row);
  z

let hand_over_from (rule : rule) (m : land_maps) (a : {a : answer | from_right rule m a && a.found.status = 0}) :
    {z : Zone.rows | is_forms a.found.classes z} =
  let m' = with_slopes m a.slope_map in
  let o = a.found in
  ghost_ (from_right_def rule m a; right_def rule m' o);
  hand_over rule m' o
