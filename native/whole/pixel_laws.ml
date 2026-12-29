(* The array of class areas that the later stages take holds the areas of the pixels, and
   then what they say of the array is true of the pixels. *)
open Stages
open Pixel_spec

(* The first [g] numbers of year [j]. Number 14 is land without data in the array and in
   the codes of the pixels alike. *)
let[@def] rec classes_hold (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : int) (g : int) =
  if 0 < g then
    Season_spec.class_area areas j g = land_of maps ground j g && classes_hold areas maps ground j (g - 1)
  else true
[@@decreases let g : int = g in if 0 < g then g else 0]

let[@def] year_holds (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : int) =
  classes_hold areas maps ground j 14 && Season_spec.up_to areas j 14 = inside maps ground j

(* The years from [j] up to and without [m]. *)
let[@def] rec years_hold (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : int) (m : int) =
  if 0 <= j && j < m then year_holds areas maps ground j && years_hold areas maps ground (j + 1) m else true
[@@decreases let j : int = j in let m : int = m in if 0 <= j && j < m then m - j else 0]

let rec (class_of_hold @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : int)
    (n : {n : int | classes_hold areas maps ground j n}) (g : {g : int | 1 <= g && g <= n}) :
    {u : unit | Season_spec.class_area areas j g = land_of maps ground j g} =
  classes_hold_def areas maps ground j n;
  if g = n then () else class_of_hold areas maps ground j (n - 1) g
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The area of all pixels with a code from 0 to [g] in year [j]. *)
let[@def] upto (maps : maps) (ground : Zone.areas) (j : int) (g : int) =
  if 0 <= j && j < Iarray.length maps then
    let i : {i : int | 0 <= i && i < Iarray.length maps} = j in
    let z : Zone.rows = Iarray.Refined.get maps i in
    Zone_laws.sum z ground (Iarray.length z) (g + 1)
  else -1

(* The first [g] numbers add up to the pixels with a code from 1 to [g], when no pixel
   has code 0. *)
let rec (adds_up @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas)
    (j : {j : int | 0 <= j && j < Iarray.length maps && land_of maps ground j 0 = 0})
    (g : {g : int | 0 <= g && g <= 14 && classes_hold areas maps ground j g}) :
    {u : unit | Season_spec.up_to areas j g = upto maps ground j g} =
  upto_def maps ground j g;
  let z : Zone.rows = Iarray.Refined.get maps j in
  classes_hold_def areas maps ground j g; Season_spec.up_to_def areas j g;
  Zone_laws.sum_def z ground (Iarray.length z) (g + 1); land_of_def maps ground j g; land_of_def maps ground j 0;
  if g = 0 then Zone_laws.sum_def z ground (Iarray.length z) 0
  else begin upto_def maps ground j (g - 1); adds_up areas maps ground j (g - 1) end
[@@decreases let g : int = g in g]

let rec (year_of_hold @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j})
    (m : {m : int | years_hold areas maps ground j m}) (k : {k : int | j <= k && k < m}) :
    {u : unit | year_holds areas maps ground k} =
  years_hold_def areas maps ground j m;
  if j = k then () else year_of_hold areas maps ground (j + 1) m k
[@@decreases let j : int = j in let k : int = k in k - j]

(* {1 Crops} *)

let rec (same_years @ total) (ys : Crops_spec.good list) (areas : int iarray) (maps : maps) (ground : Zone.areas)
    (j : {j : int | 0 <= j}) (m : {m : int | j <= m && years_hold areas maps ground j m && Season_spec.are_years ys areas j m}) :
    {u : unit | are_years ys maps ground j m} =
  years_hold_def areas maps ground j m; Season_spec.are_years_def ys areas j m; are_years_def ys maps ground j m;
  match ys with
  | [] -> ()
  | y :: rest ->
    year_holds_def areas maps ground j; Season_spec.is_year_def y areas j; is_year_def y maps ground j;
    class_of_hold areas maps ground j 14 8; class_of_hold areas maps ground j 14 9; class_of_hold areas maps ground j 14 10;
    class_of_hold areas maps ground j 14 11; class_of_hold areas maps ground j 14 14;
    same_years rest areas maps ground (j + 1) m
[@@decreases let j : int = j in let m : int = m in m - j]

(* {1 The common land of a season} *)

(* A pixel of the common land is one of the map of its year, and is inside. *)
let (part_inside @ total) (maps : maps) (j : int) (q : part) (r : int) (c : int) :
    {u : unit | in_part maps j q r c = false || (0 < Zone.pixel (line maps j r) c && Zone.pixel (line maps j r) c < 14
      && in_part maps j Common r c)} =
  in_part_def maps j q r c; in_part_def maps j Common r c; is_common_def maps j r c; code_at_def maps j r c;
  has_data_def (code_at maps j r c)

let rec (row_most @ total) (maps : maps) (j : int) (q : part) (r : int) (p : Zone.pixel_area) (n : {n : int | 0 <= n && n <= 40_000}) :
    {u : unit | let row : Zone.row = line maps j r in 0 <= row_part maps j q r p n && row_part maps j q r p n <= row_part maps j Common r p n
          && row_part maps j Common r p n <= Zone_laws.part_below row p 15 n && Zone_laws.part_below row p 15 n <= n * 2_000_000_000} =
  let row : Zone.row = line maps j r in
  row_part_def maps j q r p n; row_part_def maps j Common r p n; Zone_laws.part_below_def row p 15 n; Zone_laws.part_below_range row p 15 n;
  if n = 0 then () else begin part_inside maps j q r (n - 1); part_inside maps j Common r (n - 1); row_most maps j q r p (n - 1) end
[@@decreases let n : int = n in n]

let rec (rows_most @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps}) (q : part)
    (n : {n : int | 0 <= n && n <= height maps j && n <= 40_000}) :
    {u : unit | let z : Zone.rows = Iarray.Refined.get maps j in
      0 <= rows_part maps ground j q n && rows_part maps ground j q n <= rows_part maps ground j Common n
      && rows_part maps ground j Common n <= Zone_laws.below z ground 15 n && Zone_laws.below z ground 15 n <= n * 80_000_000_000_000} =
  height_def maps j; let z : Zone.rows = Iarray.Refined.get maps j in
  rows_part_def maps ground j q n; rows_part_def maps ground j Common n; Zone_laws.below_def z ground 15 n; Zone_laws.below_range z ground 15 n;
  if n = 0 then () else begin
    let r = n - 1 in
    rows_most maps ground j q r; line_def maps j r; Zone.area_at_range ground r; Zone_laws.row_below_def z ground 15 r;
    row_most maps j q r (Zone.area_at ground r) (Iarray.length (line maps j r)); Zone_laws.row_below_range z ground 15 r
  end
[@@decreases let n : int = n in n]

(* The common land is never more than the land of the watershed, and what is sown of it never more than the common land. *)
let (part_most @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps}) (q : part) :
    {u : unit | 0 <= part_area maps ground j q && part_area maps ground j q <= part_area maps ground j Common
      && part_area maps ground j Common <= inside maps ground j} =
  height_def maps j; part_area_def maps ground j q; part_area_def maps ground j Common; inside_def maps ground j;
  let z : Zone.rows = Iarray.Refined.get maps j in rows_most maps ground j q (Iarray.length z)

let rec (years_most @ total) (maps : maps) (ground : Zone.areas)
    (j : {j : int | 0 <= j && j < Iarray.length maps && part_area maps ground j Common <= 1_400_000_000_000_000})
    (n : {n : int | 0 <= n && n <= 8}) :
    {u : unit | 0 <= sown_years maps ground j n && sown_years maps ground j n <= Arith.times (part_area maps ground j Common) n
      && Arith.times (part_area maps ground j Common) n <= n * 1_400_000_000_000_000} =
  sown_years_def maps ground j n; part_most maps ground j Common; Arith.times_def (part_area maps ground j Common) n;
  if n = 0 then () else begin part_most maps ground j (Sown (n - 1)); years_most maps ground j (n - 1) end
[@@decreases let n : int = n in n]

(* {1 Land without a gap}  When every pixel of the watershed has data in all years, all of it is compared. *)

(* The maps of the years [k] and [j] have the same pixels, and each has data in both. *)
let[@def] alike (maps : maps) (j : int) (k : int) (r : int) (c : int) =
  (code_at maps j r c = 15 && code_at maps k r c = 15) || (has_data (code_at maps j r c) && has_data (code_at maps k r c))

let rec (all_data @ total) (maps : maps) (j : int) (r : int) (c : {c : int | has_data (code_at maps j r c)}) (n : {n : int | 0 <= n && n <= 8})
    (full : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total) :
    {u : unit | data_before maps n r c} =
  data_before_def maps n r c;
  if n = 0 then () else begin full (n - 1) r c; alike_def maps j (n - 1) r c; has_data_def (code_at maps j r c); all_data maps j r c (n - 1) full end
[@@decreases let n : int = n in n]

(* Year [k] of the first eight has as much land with a crop in kharif on the common land as it has in all. *)
let rec (row_full @ total) (maps : maps) (j : int) (k : int) (r : int) (p : int) (n : {n : int | 0 <= n})
    (here : ((c : int) -> {u : unit | alike maps j k r c}) @ total)
    (full : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total) :
    {u : unit | let row : Zone.row = line maps k r in row_part maps j (Sown k) r p n = Zone.part row p 8 n + Zone.part row p 10 n + Zone.part row p 11 n && Zone.part row p 14 n = 0
          && row_part maps j Common r p n = Zone_laws.part_below row p 15 n} =
  let row : Zone.row = line maps k r in
  row_part_def maps j (Sown k) r p n; row_part_def maps j Common r p n; Zone.part_def row p 8 n; Zone.part_def row p 10 n; Zone.part_def row p 11 n; Zone.part_def row p 14 n;
  Zone_laws.part_below_def row p 15 n;
  if n = 0 then () else begin
    let c = n - 1 in
    row_full maps j k r p c here full; here c; alike_def maps j k r c; code_at_def maps k r c; Zone_laws.pixel_range row c;
    in_part_def maps j (Sown k) r c; in_part_def maps j Common r c; is_common_def maps j r c;
    has_data_def (code_at maps j r c); has_data_def (code_at maps k r c); is_kharif_def (code_at maps k r c);
    if has_data (code_at maps j r c) then all_data maps j r c 8 full else ()
  end
[@@decreases let n : int = n in n]

let rec (rows_full @ total) (maps : maps) (ground : Zone.areas) (j : int) (k : {k : int | 0 <= k && k < Iarray.length maps})
    (n : {n : int | 0 <= n && n <= height maps k})
    (here : ((r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total)
    (wide : ((r : int) -> {u : unit | Iarray.length (line maps j r) = Iarray.length (line maps k r)}) @ total)
    (full : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total) :
    {u : unit | let z : Zone.rows = Iarray.Refined.get maps k in
      rows_part maps ground j (Sown k) n = Zone.area z ground 8 n + Zone.area z ground 10 n + Zone.area z ground 11 n && Zone.area z ground 14 n = 0
      && rows_part maps ground j Common n = Zone_laws.below z ground 15 n} =
  height_def maps k; let z : Zone.rows = Iarray.Refined.get maps k in
  rows_part_def maps ground j (Sown k) n; rows_part_def maps ground j Common n; Zone.area_def z ground 8 n; Zone.area_def z ground 10 n;
  Zone.area_def z ground 11 n; Zone.area_def z ground 14 n; Zone_laws.below_def z ground 15 n;
  if n = 0 then () else begin
    let r = n - 1 in
    rows_full maps ground j k r here wide full; wide r; line_def maps k r; Zone.in_row_def z ground 8 r; Zone.in_row_def z ground 10 r;
    Zone.in_row_def z ground 11 r; Zone.in_row_def z ground 14 r; Zone_laws.row_below_def z ground 15 r;
    let (there @ total) (c : int) : {u : unit | alike maps j k r c} = here r c in
    row_full maps j k r (Zone.area_at ground r) (Iarray.length (line maps j r)) there full
  end
[@@decreases let n : int = n in n]

(* The maps of all years have the same rows and columns and the same pixels, all with data. Then the common land of each season
   is the watershed, and the areas are those of whole classes, as native/join takes them. *)
let (without_gap @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps})
    (k : {k : int | 0 <= k && k < Iarray.length maps && height maps j = height maps k})
    (wide : ((r : int) -> {u : unit | Iarray.length (line maps j r) = Iarray.length (line maps k r)}) @ total)
    (here : ((r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total)
    (full : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total) :
    {u : unit | part_area maps ground j (Sown k) = land_of maps ground k 8 + land_of maps ground k 10 + land_of maps ground k 11 && land_of maps ground k 14 = 0
      && part_area maps ground j Common = inside maps ground k} =
  height_def maps k; part_area_def maps ground j (Sown k); part_area_def maps ground j Common; inside_def maps ground k;
  land_of_def maps ground k 8; land_of_def maps ground k 10; land_of_def maps ground k 11; land_of_def maps ground k 14;
  rows_full maps ground j k (height maps k) here wide full

(* The same with the rule of native/join, which has the areas of classes and no pixels. The two rules give the same area sown and
   the same usual area for a season without a gap. *)
let (kharif_joins @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps})
    (m : {m : int | 8 <= m && m = Iarray.length maps && years_hold areas maps ground 0 m})
    (k : {k : int | 0 <= k && k < m && 0 < part_area maps ground j Common && height maps j = height maps k})
    (wide : ((r : int) -> {u : unit | Iarray.length (line maps j r) = Iarray.length (line maps k r)}) @ total)
    (here : ((r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total)
    (full : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total) :
    {u : unit | Season_spec.kharif areas k = part_area maps ground j (Sown k)} =
  without_gap maps ground j k wide here full; year_of_hold areas maps ground 0 m k; year_holds_def areas maps ground k;
  class_of_hold areas maps ground k 14 8; class_of_hold areas maps ground k 14 10; class_of_hold areas maps ground k 14 11;
  class_of_hold areas maps ground k 14 14; Season_spec.kharif_def areas k

let rec (sums_join @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps})
    (m : {m : int | 8 <= m && m = Iarray.length maps && years_hold areas maps ground 0 m
      && 0 < part_area maps ground j Common && part_area maps ground j Common <= 1_400_000_000_000_000})
    (n : {n : int | 0 <= n && n <= 8})
    (high : ((k : {k : int | 0 <= k && k < 8}) -> {u : unit | height maps j = height maps k}) @ total)
    (wide : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> {u : unit | Iarray.length (line maps j r) = Iarray.length (line maps k r)}) @ total)
    (full : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total) :
    {u : unit | Season_spec.kharif_sum areas n = sown_years maps ground j n} =
  Season_spec.kharif_sum_def areas n; sown_years_def maps ground j n;
  if n = 0 then () else begin
    let k = n - 1 in
    let (row @ total) (r : int) : {u : unit | Iarray.length (line maps j r) = Iarray.length (line maps k r)} = wide k r in
    let (cell @ total) (r : int) (c : int) : {u : unit | alike maps j k r c} = full k r c in
    sums_join areas maps ground j m k high wide full; high k; kharif_joins areas maps ground j m k row cell full;
    Balance_spec.plus_def (Season_spec.kharif_sum areas k) (Season_spec.kharif areas k); part_most maps ground j (Sown k);
    years_most maps ground j k
  end
[@@decreases let n : int = n in n]

let (as_in_join @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps})
    (m : {m : int | 8 <= m && m = Iarray.length maps && years_hold areas maps ground 0 m
      && 0 < part_area maps ground j Common && part_area maps ground j Common <= 1_400_000_000_000_000})
    (high : ((k : {k : int | 0 <= k && k < 8}) -> {u : unit | height maps j = height maps k}) @ total)
    (wide : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> {u : unit | Iarray.length (line maps j r) = Iarray.length (line maps k r)}) @ total)
    (own : ((r : int) -> (c : int) -> {u : unit | alike maps j j r c}) @ total)
    (full : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total) :
    {u : unit | sown_area maps ground j = Season_spec.sown8 areas j && usual_area maps ground j = Season_spec.kharif_sum areas 8} =
  let (row @ total) (r : int) : {u : unit | Iarray.length (line maps j r) = Iarray.length (line maps j r)} = () in
  kharif_joins areas maps ground j m j row own full; sums_join areas maps ground j m 8 high wide full; part_most maps ground j (Sown j);
  sown_area_def maps ground j; usual_area_def maps ground j; Season_spec.sown8_def areas j

(* {1 Drought} *)

(* What the season of [Season_spec] says of the weather, with the area sown and the usual area of the pixels beside it. *)
let (land_put @ total) (s : Drought_spec.season) (x : Season_spec.weather) (areas : int iarray) (maps : maps) (ground : Zone.areas)
    (j : {j : int | Season_spec.is_season s x areas j}) (t : {t : Drought_spec.season | t.onset = s.onset && t.rain === s.rain
      && t.normal === s.normal && t.spi === s.spi && t.vci === s.vci && t.mai === s.mai
      && t.sown = sown_area maps ground j && t.usual = usual_area maps ground j}) :
    {u : unit | is_season t x maps ground j} =
  Season_spec.is_season_def s x areas j; is_season_def t x maps ground j

(* When no pixel is without data, the area sown is the land with a crop in kharif that the crops stage reports for the year. *)
let (kharif_agrees @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps
      && 0 < part_area maps ground j Common}) (m : int)
    (y : {y : Crops_spec.year | is_year y maps ground j && y.gap = 0})
    (f : {f : Crops_spec.figures | Crops_spec.right 0 m y f})
    (full : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total)
    (here : ((r : int) -> (c : int) -> {u : unit | alike maps j j r c}) @ total) :
    {u : unit | sown_area maps ground j = 8 * f.kharif_area} =
  without_gap maps ground j j (fun r -> ()) here full; sown_area_def maps ground j;
  is_year_def y maps ground j; Crops_spec.in_kharif_def y; Crops_spec.known_def 0 y; Crops_spec.right_def 0 m y f
