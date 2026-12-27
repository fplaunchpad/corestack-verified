(* The terrain that the water stage takes holds the parts, and then its sums are those of
   the pixels. *)
open Stages
open Join_spec
open Land_spec
open Land_tree

(* {1 Parts to terrain} *)

(* The areas of part [i] in the first [j] years. *)
let[@def] rec has_areas (l : terrain) (areas : int list) (i : int) (j : int) =
  if 0 < j then
    cell l.area (l.years * i + (j - 1)) = area_in areas (j - 1)
    && 0 <= area_in areas (j - 1) && area_in areas (j - 1) <= 2_000_000_000_000
    && has_areas l areas i (j - 1)
  else true
[@@decreases let j : int = j in if 0 < j then j else 0]

(* The first [n] places of the terrain hold the parts, the last one first in the list. *)
let[@def] rec holds (l : terrain) (qs : part list) (n : int) =
  match qs with
  | [] -> n = 0
  | q :: rest ->
    0 < n && n <= 1_000_000 && cell l.kind (n - 1) = q.land_.kind && cell l.soil (n - 1) = q.land_.soil
    && cell l.gradient (n - 1) = q.land_.gradient && has_areas l q.areas (n - 1) l.years
    && holds l rest (n - 1)

(* The land of class [g] in year [j] among the first [n] parts. Class 0 has no data. *)
let[@def] rec class_land (l : terrain) (j : int) (g : int) (n : int) =
  if 0 < n then
    class_land l j g (n - 1) + (if cell l.kind (n - 1) = g then cell l.area (l.years * (n - 1) + j) else 0)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (area_held @ total) (l : terrain) (areas : int list) (i : int)
    (n : {n : int | has_areas l areas i n}) (j : {j : int | 0 <= j && j < n}) :
    {u : unit | cell l.area (l.years * i + j) = area_in areas j
      && 0 <= area_in areas j && area_in areas j <= 2_000_000_000_000} =
  has_areas_def l areas i n;
  if j = n - 1 then () else area_held l areas i (n - 1) j
[@@decreases let n : int = n in if 0 < n then n else 0]

let (all_or_none @ total) (a : Arith.size) : {u : unit | Arith.times 1 a = a && Arith.times 0 a = 0} =
  Arith.one_left a; Arith.zero_left a

(* A terrain that holds the parts has their land, for each year, class, season, wetness
   and rain. *)
let rec (same_sums @ total) (l : {l : terrain | l.years <= 80}) (qs : part list) (n : {n : int | holds l qs n})
    (j : {j : int | 0 <= j && j < l.years}) (g : int) (s : int) (c : int) (p : int) :
    {u : unit | class_land l j g n = list_sum (Class g) qs j
      && land_area l j n = list_sum Land qs j
      && left_out l j n = list_sum (Class 0) qs j
      && volume l j s c p n = list_sum (Volume (l.water_runs_off, s, c, p)) qs j} =
  let v = Volume (l.water_runs_off, s, c, p) in
  holds_def l qs n; class_land_def l j g n; land_area_def l j n; left_out_def l j n; volume_def l j s c p n;
  list_sum_def (Class g) qs j; list_sum_def Land qs j; list_sum_def (Class 0) qs j; list_sum_def v qs j;
  match qs with
  | [] -> ()
  | q :: rest ->
    same_sums l rest (n - 1) j g s c p;
    area_held l q.areas (n - 1) l.years j;
    let a : {a : Arith.size | a = area_in q.areas j} = area_in q.areas j in
    all_or_none a; Arith.times_def (Day.scs p (Join_spec.retained l s c (n - 1))) 0;
    area_of_def l j (n - 1); Join_spec.retained_def l s c (n - 1); retention_def l.water_runs_off q.land_ s c;
    of_part_def (Class g) q j; of_part_def Land q j; of_part_def (Class 0) q j; of_part_def v q j;
    weight_def (Class g) q.land_; weight_def Land q.land_; weight_def (Class 0) q.land_; weight_def v q.land_

(* {1 Sums over pixels and the areas of the zone} *)

(* The code in the pixels of a class of the terrain. *)
let[@def] code_of (g : int) = if g = 0 then 14 else g

type class_ = {g : int | 0 <= g && g <= 13}

let rec (class_row @ total) (x : pixels) (row : Zone.row) (r : int) (p : Zone.pixel_area) (g : class_)
    (n : {n : int | 0 <= n}) :
    {u : unit | row_sum (Class g) x row r p n = Zone.part row p (code_of g) n} =
  row_sum_def (Class g) x row r p n; Zone.part_def row p (code_of g) n; code_of_def g;
  if n = 0 then () else begin
    class_row x row r p g (n - 1);
    let l = land_at x row r (n - 1) in
    land_at_def x row r (n - 1); kind_of_def (Zone.pixel row (n - 1)); counts_def (Zone.pixel row (n - 1));
    weight_def (Class g) l; all_or_none p
  end
[@@decreases let n : int = n in n]

let rec (class_rows @ total) (x : pixels) (z : Zone.rows) (g : class_) (n : {n : int | 0 <= n}) :
    {u : unit | rows_sum (Class g) x z n = Zone.area z x.ground (code_of g) n} =
  rows_sum_def (Class g) x z n; Zone.area_def z x.ground (code_of g) n;
  if n = 0 then () else begin
    class_rows x z g (n - 1);
    in_row_def (Class g) x z (n - 1); Zone.in_row_def z x.ground (code_of g) (n - 1);
    if n - 1 < Iarray.length z then begin
      let row : Zone.row = Iarray.Refined.get z (n - 1) in
      class_row x row (n - 1) (some x.ground (n - 1)) g (Iarray.length row)
    end else ()
  end
[@@decreases let n : int = n in n]

(* What the pixels of class [g] have is the proved area of its code. *)
let (class_sum @ total) (x : pixels) (j : {j : int | 0 <= j && j < Iarray.length x.maps}) (g : class_) :
    {u : unit | sum (Class g) x j = Pixel_spec.land_of x.maps x.ground j (code_of g)} =
  sum_def (Class g) x j; Pixel_spec.land_of_def x.maps x.ground j (code_of g);
  let z : Zone.rows = Iarray.Refined.get x.maps j in
  class_rows x z g (Iarray.length z)

let rec (land_row @ total) (x : pixels) (row : Zone.row) (r : int) (p : Zone.pixel_area)
    (n : {n : int | 0 <= n}) :
    {u : unit | row_sum Land x row r p n + Zone.part row p 14 n + Zone.part row p 0 n
      = Zone_laws.part_below row p 15 n} =
  row_sum_def Land x row r p n; Zone.part_def row p 14 n; Zone.part_def row p 0 n;
  Zone_laws.part_below_def row p 15 n;
  if n = 0 then () else begin
    land_row x row r p (n - 1);
    let l = land_at x row r (n - 1) in
    Zone_laws.pixel_range row (n - 1);
    land_at_def x row r (n - 1); kind_of_def (Zone.pixel row (n - 1)); counts_def (Zone.pixel row (n - 1));
    weight_def Land l; all_or_none p
  end
[@@decreases let n : int = n in n]

let rec (land_rows @ total) (x : pixels) (z : Zone.rows) (n : {n : int | 0 <= n}) :
    {u : unit | rows_sum Land x z n + Zone.area z x.ground 14 n + Zone.area z x.ground 0 n
      = Zone_laws.below z x.ground 15 n} =
  rows_sum_def Land x z n; Zone.area_def z x.ground 14 n; Zone.area_def z x.ground 0 n;
  Zone_laws.below_def z x.ground 15 n;
  if n = 0 then () else begin
    land_rows x z (n - 1);
    in_row_def Land x z (n - 1); Zone.in_row_def z x.ground 14 (n - 1); Zone.in_row_def z x.ground 0 (n - 1);
    Zone_laws.row_below_def z x.ground 15 (n - 1);
    if n - 1 < Iarray.length z then begin
      let row : Zone.row = Iarray.Refined.get z (n - 1) in
      land_row x row (n - 1) (some x.ground (n - 1)) (Iarray.length row)
    end else ()
  end
[@@decreases let n : int = n in n]

(* The land with data is all land inside but the land without data, when no pixel has code
   0. *)
let (land_sum @ total) (x : pixels)
    (j : {j : int | 0 <= j && j < Iarray.length x.maps && Pixel_spec.land_of x.maps x.ground j 0 = 0}) :
    {u : unit | sum Land x j + Pixel_spec.land_of x.maps x.ground j 14 = Pixel_spec.inside x.maps x.ground j} =
  sum_def Land x j; Pixel_spec.land_of_def x.maps x.ground j 14; Pixel_spec.land_of_def x.maps x.ground j 0;
  Pixel_spec.inside_def x.maps x.ground j;
  let z : Zone.rows = Iarray.Refined.get x.maps j in
  land_rows x z (Iarray.length z)

(* {1 No land is lost}  For each year, the land of each class in the parts is the area of
   the pixels of that class, and all parts together are all pixels inside. *)

(* The first [g] classes, from 0. *)
let[@def] rec keeps_classes (l : terrain) (x : pixels) (j : int) (g : int) =
  if 0 < g then
    class_land l j (g - 1) (Iarray.length l.kind) = Pixel_spec.land_of x.maps x.ground j (code_of (g - 1))
    && keeps_classes l x j (g - 1)
  else true
[@@decreases let g : int = g in if 0 < g then g else 0]

let[@def] rec keeps_land (l : terrain) (x : pixels) (j : int) =
  if 0 <= j && j < Iarray.length x.maps then
    keeps_classes l x j 14
    && land_area l j (Iarray.length l.kind) + left_out l j (Iarray.length l.kind)
      = Pixel_spec.inside x.maps x.ground j
    && keeps_land l x (j + 1)
  else true
[@@decreases let j : int = j in if 0 <= j && j < Iarray.length x.maps then Iarray.length x.maps - j else 0]

(* The terrain was made from the pixels. *)
let[@def] made_from (l : terrain) (x : pixels) =
  l.years = Iarray.length x.maps && l.years <= 80 && l.water_runs_off = x.water_runs_off
  && holds l (parts x) (Iarray.length l.kind)

let (same @ total) (l : terrain) (x : {x : pixels | made_from l x}) (j : {j : int | 0 <= j && j < l.years})
    (g : class_) (s : int) (c : int) (p : int) :
    {u : unit | class_land l j g (Iarray.length l.kind) = Pixel_spec.land_of x.maps x.ground j (code_of g)
      && left_out l j (Iarray.length l.kind) = Pixel_spec.land_of x.maps x.ground j 14
      && land_area l j (Iarray.length l.kind) = sum Land x j
      && volume l j s c p (Iarray.length l.kind) = sum (Volume (x.water_runs_off, s, c, p)) x j} =
  made_from_def l x;
  same_sums l (parts x) (Iarray.length l.kind) j g s c p;
  parts_add (Class g) x j; parts_add (Class 0) x j; parts_add Land x j;
  parts_add (Volume (x.water_runs_off, s, c, p)) x j;
  class_sum x j g; class_sum x j 0; code_of_def 0

let rec (classes_kept @ total) (l : terrain) (x : {x : pixels | made_from l x}) (j : {j : int | 0 <= j && j < l.years})
    (g : {g : int | 0 <= g && g <= 14}) : {u : unit | keeps_classes l x j g} =
  keeps_classes_def l x j g;
  if g = 0 then () else begin same l x j (g - 1) 0 0 0; classes_kept l x j (g - 1) end
[@@decreases let g : int = g in g]

(* No pixel of the years from [j] on has code 0. *)
let[@def] rec no_zero (x : pixels) (j : int) =
  if 0 <= j && j < Iarray.length x.maps then
    Pixel_spec.land_of x.maps x.ground j 0 = 0 && no_zero x (j + 1)
  else true
[@@decreases let j : int = j in if 0 <= j && j < Iarray.length x.maps then Iarray.length x.maps - j else 0]

let rec (land_kept @ total) (l : terrain) (x : {x : pixels | made_from l x})
    (j : {j : int | 0 <= j && j <= l.years && no_zero x j}) : {u : unit | keeps_land l x j} =
  keeps_land_def l x j; made_from_def l x; no_zero_def x j;
  if j = l.years then () else begin
    classes_kept l x j 14; same l x j 0 0 0 0; land_sum x j; land_kept l x (j + 1)
  end
[@@decreases let j : int = j in let n : int = l.years in if j < n then n - j else 0]

(* {1 Runoff} *)

(* A day before the end of the maps is in one of their years. *)
let rec (year_in_maps @ total) (d : int) (j : {j : int | 0 <= j}) (m : {m : int | j < m && m <= 80 && d < july m}) :
    {u : unit | j <= year_of d j && year_of d j < m} =
  year_of_def d j;
  if j < 80 && july (j + 1) <= d then year_in_maps d (j + 1) m else ()
[@@decreases let j : int = j in let m : int = m in m - j]

let (same_day @ total) (l : terrain) (x : {x : pixels | made_from l x}) (rain : int iarray)
    (d : {d : int | d < july l.years}) (m : {m : int | m = l.years && 1 <= m}) :
    {u : unit | runoff l (Iarray.length l.kind) rain d = day x rain d} =
  made_from_def l x; year_in_maps d 0 m;
  let j = year_of d 0 in let s = season_of d j in
  let c = column (Spec.wetness (Spec.five rain d)) in let p = Spec.at rain d in
  runoff_def l (Iarray.length l.kind) rain d; day_def x rain d;
  runoff_in_def l (Iarray.length l.kind) rain j s d; day_in_def x rain j s d;
  same l x j 0 s c p

let rec (same_days @ total) (q : int iarray) (l : terrain) (x : {x : pixels | made_from l x}) (rain : int iarray)
    (k : {k : int | 0 <= k}) (m : {m : int | m <= 40_000 && m + 5 <= july l.years && 1 <= l.years
      && holds_runoff q l (Iarray.length l.kind) rain k m}) :
    {u : unit | holds_days q x rain k m} =
  holds_runoff_def q l (Iarray.length l.kind) rain k m; holds_days_def q x rain k m;
  if k < m then begin same_day l x rain (k + 5) l.years; same_days q l x rain (k + 1) m end else ()
[@@decreases let k : int = k in let m : int = m in if k < m then m - k else 0]

let rec (same_gaps @ total) (areas : int list) (l : terrain) (x : {x : pixels | made_from l x})
    (j : {j : int | 0 <= j && are_left_out areas l j}) : {u : unit | are_gaps areas x j} =
  are_left_out_def areas l j; are_gaps_def areas x j; made_from_def l x;
  match areas with
  | [] -> ()
  | _ :: rest -> same l x j 0 0 0 0; same_gaps rest l x (j + 1)
