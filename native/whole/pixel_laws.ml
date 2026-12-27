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

(* {1 Drought} *)

let (same_kharif @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | year_holds areas maps ground j}) :
    {u : unit | Season_spec.kharif areas j = kharif maps ground j} =
  year_holds_def areas maps ground j;
  class_of_hold areas maps ground j 14 8; class_of_hold areas maps ground j 14 10;
  class_of_hold areas maps ground j 14 11; class_of_hold areas maps ground j 14 14;
  Season_spec.kharif_def areas j; kharif_def maps ground j

let rec (same_sum @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (m : {m : int | years_hold areas maps ground 0 m})
    (n : {n : int | 0 <= n && n <= m}) :
    {u : unit | Season_spec.kharif_sum areas n = kharif_sum maps ground n} =
  Season_spec.kharif_sum_def areas n; kharif_sum_def maps ground n;
  if n = 0 then () else begin
    year_of_hold areas maps ground 0 m (n - 1); same_kharif areas maps ground (n - 1);
    same_sum areas maps ground m (n - 1)
  end
[@@decreases let n : int = n in n]

let (same_season @ total) (s : Drought_spec.season) (x : Season_spec.weather) (areas : int iarray) (maps : maps) (ground : Zone.areas)
    (m : {m : int | 8 <= m && years_hold areas maps ground 0 m})
    (j : {j : int | 0 <= j && j < m && Season_spec.is_season s x areas j}) :
    {u : unit | is_season s x maps ground j} =
  Season_spec.is_season_def s x areas j; is_season_def s x maps ground j;
  Season_spec.sown8_def areas j;
  year_of_hold areas maps ground 0 m j; same_kharif areas maps ground j; same_sum areas maps ground m 8

(* The land with a crop in kharif that the crops stage reports for a year is the one that
   drought takes. *)
let (kharif_agrees @ total) (maps : maps) (ground : Zone.areas) (j : int) (m : int)
    (y : {y : Crops_spec.year | is_year y maps ground j && 0 <= y.gap})
    (f : {f : Crops_spec.figures | Crops_spec.right 0 m y f}) :
    {u : unit | kharif maps ground j = f.kharif_area} =
  is_year_def y maps ground j; kharif_def maps ground j; Crops_spec.in_kharif_def y;
  Crops_spec.known_def 0 y; Crops_spec.right_def 0 m y f
