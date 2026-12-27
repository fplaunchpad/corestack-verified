(* The definitions of [Source_spec] said a second time, in the numbers of the input and in days, months and class numbers.
   The code uses many of those definitions as they are, so a mistake in one of them is in both. Here it meets another
   description. All laws are for any row, year, part or place, not only for the first. *)
open Stages
open Parts
open Shared_whole
open Source_spec

(* {1 Numbers} *)

(* A step of the exponent doubles or halves the number, 2^0 is 1, and a fraction is itself. *)
let (scale @ total) (m : int) (e : {e : int | 0 <= e && e < 300}) (d : int) :
    {u : unit | Bigint.( = ) (Exact.above (Binary (m, e + 1))) (Bigint.mul 2Z (Exact.above (Binary (m, e))))
      && Bigint.( = ) (Exact.below (Binary (m, - e - 1))) (Bigint.mul 2Z (Exact.below (Binary (m, - e))))
      && Bigint.( = ) (Exact.above (Binary (m, - e))) (Bigint.of_int m) && Bigint.( = ) (Exact.below (Binary (m, e))) 1Z
      && Bigint.( = ) (Exact.above (Fraction (m, d))) (Bigint.of_int m)
        && Bigint.( = ) (Exact.below (Fraction (m, d))) (Bigint.of_int d)} =
  let up = Binary (m, e + 1) in let here = Binary (m, e) in let down = Binary (m, - e - 1) in let less = Binary (m, - e) in
  Exact.above_def up; Exact.above_def here; Exact.above_def less; Exact.below_def down; Exact.below_def less; Exact.below_def here;
  Exact.above_def (Fraction (m, d)); Exact.below_def (Fraction (m, d));
  Outline_exact.power_def 2Z (e + 1); Outline_exact.power_def 2Z 0;
  let regroup (m : Bigint.t) (p : Bigint.t) : {u : unit
    | Bigint.( = ) (Bigint.mul m (Bigint.mul 2Z p)) (Bigint.mul 2Z (Bigint.mul m p))} = () in
  regroup (Bigint.of_int m) (Outline_exact.power 2Z e)

(* {1 From the input to the scene} *)

module Places = struct
  open Bigint
  (* Column [c] begins [c] widths east of the west side of the maps, and row [r] so many heights south of the north side.
     The centre is half a pixel further. Both sides are given twice. *)
  let (centre @ total) (i : {i : input | good i}) (r : int) (c : int) :
      {u : unit | let g = (scene_of i).grid in let f = i.ground.frame in
        2Z * Outline_spec.centre_x g c = 2Z * Exact.units f.left + (2Z * of_int c + 1Z) * Exact.units f.wide
        && 2Z * Outline_spec.centre_y g r = 2Z * Exact.units f.top - (2Z * of_int r + 1Z) * Exact.units f.high} =
    let g = (scene_of i).grid in let f = i.ground.frame in
    good_def i; holds_def Numbers i; halves_def f; scene_of_def i; grid_of_def f;
    Outline_spec.centre_x_def g c; Outline_spec.centre_y_def g r;
    let twice (a : Bigint.t) (n : Bigint.t) (h : Bigint.t) :
      {u : unit | 2Z * (a + n * h) = 2Z * a + n * (2Z * h) && 2Z * (a - n * h) = 2Z * a - n * (2Z * h)} = () in
    twice (Exact.units f.left) (2Z * of_int c + 1Z) (Exact.half (Exact.units f.wide));
    twice (Exact.units f.top) (2Z * of_int r + 1Z) (Exact.half (Exact.units f.high))
end

(* Soil comes from the sheet of soil, slope from that of slope. *)
let (own_sheets @ total) (i : input) : {u : unit | let s = scene_of i in s.soil === layer_of i.soil && s.slope === layer_of i.slope
    && s.bins === i.bins && s.ground === i.ground && s.covers === i.covers} = scene_of_def i

(* The soil of a pixel is that of the sheet of soil, and its gradient that of its slope. *)
let (own_land @ total) (i : input) (j : int) (r : int) (c : int) :
    {u : unit | let s = scene_of i in let l = land_at s j r c in
      l.soil = under (layer_of i.soil) s.grid r c && l.gradient = gradient i.bins (under (layer_of i.slope) s.grid r c)
      && soil_known s r c = (0 <= Join_spec.group l.soil) && slope_known s r c = (0 <= Join_spec.slope l.gradient)} =
  let s = scene_of i in own_sheets i; land_at_def s j r c; soil_known_def s r c; slope_known_def s r c

(* The corners in their order, by the numbers of the part, the ring and the corner. The first number of a corner is its
   longitude, the second its latitude. *)
let[@def] rec pick (l : ('a : immutable_data) list) (n : int) : 'a option =
  match l with [] -> None | a :: rest -> if n = 0 then Some a else pick rest (n - 1)
let rec (own_corner @ total) (l : (number * number) list) (n : int) :
    {u : unit | match pick l n with None -> pick (ring_of l) n === None
      | Some (x, y) -> (match pick (ring_of l) n with None -> false | Some p -> p.x = Exact.units x && p.y = Exact.units y)
        && (ring_exact l = false || (Exact.exact x && Exact.exact y))} =
  ring_of_def l; ring_exact_def l; pick_def l n; pick_def (ring_of l) n;
  match l with [] -> () | _ :: rest -> if n = 0 then () else own_corner rest (n - 1)
let rec (own_ring @ total) (l : (number * number) list list) (n : int) :
    {u : unit | match pick l n with None -> pick (part_of l) n === None
      | Some r -> pick (part_of l) n === Some (ring_of r) && (part_exact l = false || ring_exact r)} =
  part_of_def l; part_exact_def l; pick_def l n; pick_def (part_of l) n;
  match l with [] -> () | _ :: rest -> if n = 0 then () else own_ring rest (n - 1)
let rec (own_part @ total) (l : outline) (n : int) :
    {u : unit | match pick l n with None -> pick (region_of l) n === None
      | Some p -> pick (region_of l) n === Some (part_of p) && (outline_exact l = false || part_exact p)} =
  region_of_def l; outline_exact_def l; pick_def l n; pick_def (region_of l) n;
  match l with [] -> () | _ :: rest -> if n = 0 then () else own_part rest (n - 1)

(* The area with number [k] is that of row [first + k]. *)
let (own_area @ total) (g : {g : ground | -1_000_000_000_000 <= g.first && g.first <= 1_000_000_000_000})
    (k : {k : int | 0 <= k && k < Iarray.length g.cm2}) : {u : unit | ground_at g (g.first + k) = Iarray.Refined.get g.cm2 k} =
  ground_at_def g (g.first + k); Join_spec.cell_def g.cm2 k

let rec (within_at @ total) (a : int iarray) (low : int) (high : int) (n : {n : int | 0 <= n && Join_spec.within a low high n})
    (k : {k : int | n <= k && k < Iarray.length a}) : {u : unit | low <= Join_spec.cell a k && Join_spec.cell a k <= high} =
  Join_spec.within_def a low high n; if n = k then () else within_at a low high (n + 1) k
[@@decreases let n : int = n in k - n]

(* A slope of up to 90 degrees has the gradient of the last bin that begins at it or below, and any other number has none. *)
let (own_gradient @ total) (b : {b : bins | good_bins b}) (slope : int) :
    {k : int | if 0 <= slope && slope <= 9_000 then
        0 <= k && k < Iarray.length b.starts && Join_spec.cell b.starts k <= slope
        && (k = Iarray.length b.starts - 1 || slope < Join_spec.cell b.starts (k + 1))
        && gradient b slope = Join_spec.cell b.middles k && 0 <= gradient b slope
      else gradient b slope = -1} =
  good_bins_def b; gradient_def b slope;
  if 0 <= slope && slope <= 9_000 then begin
    Source_laws.bin_is b slope 0; let k = bin_from b slope 0 in within_at b.middles 0 1_000_000_000 0 k; k
  end else 0

(* {1 What good input is}  Each law has a condition in other words, and a place where it fails when it does not hold. *)

(* The number of the first byte from the end that differs, -1 for none. *)
let rec (first_other @ total) (a : string) (b : string) (n : int) :
    {k : int | if same_bytes a b n then k = -1 else 0 <= k && k < n && byte_of a k <> byte_of b k} =
  same_bytes_def a b n; if n <= 0 then -1 else if byte_of a (n - 1) = byte_of b (n - 1) then first_other a b (n - 1) else n - 1
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (same_at @ total) (a : string) (b : string) (n : {n : int | same_bytes a b n}) (k : {k : int | 0 <= k && k < n}) :
    {u : unit | byte_of a k = byte_of b k} =
  same_bytes_def a b n; if k = n - 1 then () else same_at a b (n - 1) k
[@@decreases let n : int = n in if 0 < n then n else 0]
(* One name: of one length, not empty, and the same in each byte. *)
let (own_name @ total) (a : string) (b : string) (k : int) :
    {d : int | if same_name a b then 1 <= Outline_map.size a && Outline_map.size a = Outline_map.size b && byte_of a k = byte_of b k
      else Outline_map.size a < 1 || Outline_map.size a <> Outline_map.size b || byte_of a d <> byte_of b d} =
  same_name_def a b; byte_of_def a k; byte_of_def b k;
  let n = Outline_map.size a in
  if same_name a b then begin (if 0 <= k && k < n then same_at a b n k else ()); 0 end else first_other a b n

(* Map [j] is that of the year [year + j]. *)
let rec (own_year @ total) (l : cover list) (year : {y : int | 0 <= y && y <= 2097}) (j : {j : int | 0 <= j}) :
    {d : int | 0 <= d && d <= 2097 - year && if years_from l year
      then (match cover_of l j with None -> true | Some t -> t.year = year + j)
      else (match cover_of l d with None -> false | Some t -> (t.year <> year + d || 2096 < year + d))} =
  years_from_def l year; cover_of_def l j;
  match l with
  | [] -> 0
  | t :: rest ->
    cover_of_def l 0;
    if year = 2097 || t.year <> year then 0
    else begin
      let d = own_year rest (year + 1) (if j = 0 then 0 else j - 1) in
      if years_from rest (year + 1) then 0 else begin cover_of_def l (d + 1); d + 1 end
    end

(* There is a map for each number below the number of maps, and for no other. *)
let rec (each_year @ total) (l : cover list) (year : {y : int | 2017 <= y && y <= 2097
  && years_from l y}) (j : {j : int | 0 <= j}) :
    {u : unit | match cover_of l j with None -> years_of l <= j | Some _ -> j < years_of l} =
  years_from_def l year; cover_of_def l j; years_of_def l;
  match l with
  | [] -> ()
  | _ :: rest -> Source_layers.few_years rest (year + 1); if j = 0 then () else each_year rest (year + 1) (j - 1)

(* Every map has the grid of the ground areas, its four numbers, and the same rows and columns. *)
let[@def] fits_grid (t : cover) (f : frame) (across : int) (down : int) =
  Exact.units t.frame.left = Exact.units f.left && Exact.units t.frame.top = Exact.units f.top
  && Exact.units t.frame.wide = Exact.units f.wide && Exact.units t.frame.high = Exact.units f.high
  && t.raster.across = across && t.raster.down = down
let rec (own_grid @ total) (year : {y : int | 0 <= y && y <= 2097}) (l : {l : cover list | years_from l year}) (f : frame)
    (across : int) (down : int) (j : {j : int | 0 <= j}) :
    {d : int | 0 <= d && d <= 2097 - year && if one_frame l f across down
      then (match cover_of l j with None -> true | Some t -> fits_grid t f across down)
      else (match cover_of l d with None -> false | Some t -> fits_grid t f across down = false)} =
  one_frame_def l f across down; cover_of_def l j; years_from_def l year;
  match l with
  | [] -> 0
  | t :: rest ->
    same_frame_def t.frame f; fits_grid_def t f across down; cover_of_def l 0;
    if fits_grid t f across down then begin
      let d = own_grid (year + 1) rest f across down (if j = 0 then 0 else j - 1) in
      if one_frame rest f across down then 0 else begin cover_of_def l (d + 1); d + 1 end
    end else 0

(* Every map has as many bytes as rows times columns. *)
let rec (own_bytes @ total) (l : cover list) (j : int) :
    {u : unit | match cover_of l j with None -> true
      | Some t -> all_whole l = false || Bigint.( = ) (Bigint.of_int (Outline_map.size t.raster.bytes))
          (Bigint.mul (Bigint.of_int t.raster.down) (Bigint.of_int t.raster.across))} =
  all_whole_def l; cover_of_def l j;
  match l with [] -> () | t :: rest -> Outline_map.whole_def t.raster; if j = 0 then () else own_bytes rest (j - 1)

(* Every row of a sheet has as many cells as the sheet says. *)
let rec (own_cells @ total) (a : Land_spec.layer) (height : int) (width : int) (r : {r : int | 0 <= r && r <= Iarray.length a})
    (k : {k : int | 0 <= k && r <= k && k < Iarray.length a}) :
    {d : int | if Land_spec.has_shape a height width r
      then (match Outline_map.item a k with None -> false | Some row -> Iarray.length row = width)
        && Iarray.length a = height
      else Iarray.length a <> height || (r <= d && d < Iarray.length a && (match Outline_map.item a d with None -> false
        | Some row -> Iarray.length row <> width))} =
  Land_spec.has_shape_def a height width r; Outline_map.item_def a r; Outline_map.item_def a k;
  let row : int iarray = Iarray.Refined.get a r in
  if Iarray.length row <> width then r
  else if r + 1 = Iarray.length a then begin Land_spec.has_shape_def a height width (r + 1); r end
  else own_cells a height width (r + 1) (if k = r then r + 1 else k)
[@@decreases let r : int = r in Iarray.length a - r]

(* Of two bins the later one begins higher, however far apart they are. *)
let rec (own_bins @ total) (a : int iarray) (n : {n : int | 0 < n && n <= Iarray.length a && rising a n})
    (k : {k : int | n - 1 <= k && k < Iarray.length a}) :
    {u : unit | k = n - 1 || Join_spec.cell a (n - 1) < Join_spec.cell a k} =
  rising_def a n; if k = n - 1 then () else if k = n then () else own_bins a (n + 1) k
[@@decreases let n : int = n in Iarray.length a - n]
let rec (fall @ total) (a : int iarray) (n : {n : int | 0 < n}) :
    {k : int | rising a n || (n <= k && k < Iarray.length a && Join_spec.cell a k <= Join_spec.cell a (k - 1))} =
  rising_def a n; if n < Iarray.length a && Join_spec.cell a (n - 1) < Join_spec.cell a n then fall a (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length a then Iarray.length a - n else 0]
let rec (outlier @ total) (a : int iarray) (low : int) (high : int) (n : {n : int | 0 <= n}) :
    {k : int | Join_spec.within a low high n || (n <= k && k < Iarray.length a
      && (Join_spec.cell a k < low || high < Join_spec.cell a k))} =
  Join_spec.within_def a low high n;
  if n < Iarray.length a && low <= Join_spec.cell a n && Join_spec.cell a n <= high then outlier a low high (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length a then Iarray.length a - n else 0]
let (bins_are @ total) (b : bins) (i : {i : int | 0 <= i}) (k : {k : int | i < k && k < Iarray.length b.starts}) :
    {d : int | if good_bins b then Join_spec.cell b.starts 0 = 0 && Join_spec.cell b.starts i < Join_spec.cell b.starts k
        && Iarray.length b.middles = Iarray.length b.starts && 0 <= Join_spec.cell b.middles k && 0 <= Join_spec.cell b.middles i
      else 9_001 < Iarray.length b.starts || Iarray.length b.middles <> Iarray.length b.starts || Join_spec.cell b.starts 0 <> 0
        || (0 < d && Join_spec.cell b.starts d <= Join_spec.cell b.starts (d - 1)) || Join_spec.cell b.middles d < 0
        || 1_000_000_000 < Join_spec.cell b.middles d} =
  good_bins_def b;
  if good_bins b then begin
    let rec from (n : {n : int | 0 < n && n <= i + 1 && rising b.starts n}) : {u : unit | rising b.starts (i + 1)} =
      rising_def b.starts n; if n = i + 1 then () else from (n + 1)
    [@@decreases let n : int = n in i + 1 - n] in
    from 1; own_bins b.starts (i + 1) k; within_at b.middles 0 1_000_000_000 0 k; within_at b.middles 0 1_000_000_000 0 i; 0
  end
  else if rising b.starts 1 then outlier b.middles 0 1_000_000_000 0 else fall b.starts 1

(* {1 The calendar} *)

(* Months count from 1, January. Between 2017 and 2098 each fourth year is a leap year. *)
let[@def] month_days (year : int) (month : int) =
  if month = 2 then (if 4 * Int.Refined.div year 4 = year then 29 else 28)
  else if month = 4 || month = 6 || month = 9 || month = 11 then 30 else 31

(* The days from 26 June 2017 to the first day of a month up to 2098: 5 to 1 July 2017, and then month by month. *)
let[@def] rec first_of (year : int) (month : int) =
  if year < 2017 || 2098 < year || month < 1 || 12 < month || (year = 2017 && month <= 7) then 5
  else if month = 1 then first_of (year - 1) 12 + month_days (year - 1) 12
  else first_of year (month - 1) + month_days year (month - 1)
[@@decreases let y : int = year in let m : int = month in
  if y < 2017 || 2098 < y || m < 1 || 12 < m then 0 else 12 * (y - 2017) + m]

type year = {j : int | 0 <= j && j <= 80}

(* The hydrological year begins on 1 July, and the other seasons on 1 November and 1 March. *)
let rec (seasons_begin @ total) (j : year) :
    {u : unit | let y = 2017 + j in Join_spec.start j 0 = first_of y 7 && Join_spec.start j 1 = first_of y 11
      && Join_spec.start j 2 = first_of (y + 1) 3 && Join_spec.start j 3 = first_of (y + 1) 7 && Join_spec.july j = first_of y 7} =
  let y = 2017 + j in
  let month (y : int) (m : {m : int | 1 <= m && m <= 12}) : {u : unit | first_of y m = (if y < 2017 || 2098 < y || (y = 2017
    && m <= 7) then 5
      else if m = 1 then first_of (y - 1) 12 + 31 else first_of y (m - 1) + month_days y (m - 1))} =
    first_of_def y m; month_days_def (y - 1) 12 in
  if j = 0 then () else begin seasons_begin (j - 1); Join_spec.start_def (j - 1) 3 end;
  Join_spec.start_def j 0; Join_spec.start_def j 1; Join_spec.start_def j 2; Join_spec.start_def j 3;
  Join_spec.july_def j; Join_spec.july_def (j + 1); month y 7;
  month y 8; month y 9; month y 10; month y 11; month y 12;
  month (y + 1) 1; month (y + 1) 2; month (y + 1) 3; month (y + 1) 4; month (y + 1) 5; month (y + 1) 6; month (y + 1) 7;
  month_days_def y 7; month_days_def y 8; month_days_def y 9; month_days_def y 10; month_days_def y 11;
  month_days_def (y + 1) 1; month_days_def (y + 1) 2; month_days_def (y + 1) 3; month_days_def (y + 1) 4; month_days_def (y + 1) 5;
  month_days_def (y + 1) 6
[@@decreases let j : int = j in j]

(* A day from 1 November to the end of February has the map of the year before March, and so on for the other seasons. *)
let (season_of_day @ total) (j : year) (s : {s : int | 0 <= s && s <= 2})
    (d : {d : int | let y = 2017 + j in (if s = 0 then first_of y 7 <= d && d < first_of y 11
      else if s = 1 then first_of y 11 <= d && d < first_of (y + 1) 3 else first_of (y + 1) 3 <= d && d < first_of (y + 1) 7)}) :
    {u : unit | Join_spec.year_of d 0 = j && Join_spec.season_of d j = s} =
  seasons_begin j; Join_laws.season_is d j s

(* {1 The legend} *)

type land_use = Trees | Shrub | Bare | Crops | Built | Water | Nothing
(* The covers of the runoff, for a class of the map in a season. *)
let[@def] use_in (kind : int) (s : int) = match Join_spec.cover kind s with 0 -> Trees | 2 -> Shrub | 3 -> Bare | 4 -> Crops
  | 5 -> Built | 7 -> Water | _ -> Nothing

(* Which land each class is for the curve numbers. A plantation is trees. Cropland is crops in its seasons and shrub in the
   others: class 8 from July to October, 9 from November to February, 10 in both, 11 all year. *)
let (legend @ total) (s : {s : int | 0 <= s && s <= 2}) :
    {u : unit | use_in 1 s === Built && use_in 2 s === Water && use_in 3 s === Water && use_in 4 s === Water
      && use_in 5 s === Shrub && use_in 6 s === Trees && use_in 7 s === Bare
      && use_in 8 s === (if s = 0 then Crops else Shrub) && use_in 9 s === (if s = 1 then Crops else Shrub)
      && use_in 10 s === (if s = 2 then Shrub else Crops) && use_in 11 s === Crops && use_in 12 s === Shrub
        && use_in 13 s === Trees} =
  Join_spec.cover_def 1 s; use_in_def 1 s; Join_spec.cover_def 2 s; use_in_def 2 s; Join_spec.cover_def 3 s; use_in_def 3 s;
    Join_spec.cover_def 4 s; use_in_def 4 s;
  Join_spec.cover_def 5 s; use_in_def 5 s; Join_spec.cover_def 6 s; use_in_def 6 s; Join_spec.cover_def 7 s; use_in_def 7 s;
    Join_spec.cover_def 8 s; use_in_def 8 s;
  Join_spec.cover_def 9 s; use_in_def 9 s; Join_spec.cover_def 10 s; use_in_def 10 s; Join_spec.cover_def 11 s; use_in_def 11 s;
  Join_spec.cover_def 12 s; use_in_def 12 s; Join_spec.cover_def 13 s; use_in_def 13 s

(* The soil codes 1 to 4 and 11 to 14 are the groups A to D, 0 is D, and any other number is not known. *)
let (soil_groups @ total) (code : int) :
    {u : unit | Join_spec.group code = (if code = 1 || code = 11 then 0 else if code = 2 || code = 12 then 1 else if code = 3
      || code = 13 then 2
      else if code = 4 || code = 14 || code = 0 then 3 else -1)} = Join_spec.group_def code

(* A pixel inside has the class of its byte, 1 to 13, also when that is plantation, and any other byte is no data. *)
let (classes @ total) (byte : int) (k : {k : int | 1 <= k && k <= 13}) :
    {u : unit | (Zone.meaning true byte = k) = (byte = k) && (Zone.meaning true byte = 14) = (byte < 1 || 13 < byte)
      && Zone.meaning false byte = 15 && Land_spec.kind_of 14 = 0 && Land_spec.kind_of k = k && Land_spec.counts k
        && Land_spec.counts 14
      && Land_spec.counts 15 = false} =
  Zone.meaning_def true byte; Zone.meaning_def false byte; Land_spec.kind_of_def 14; Land_spec.kind_of_def k;
    Land_spec.counts_def k;
  Land_spec.counts_def 14; Land_spec.counts_def 15

(* {1 Limits} *)

(* The ground is dry up to 35 mm in five days, and average up to 52.5 mm. *)
let (wetness_of @ total) (um : {n : int | 0 <= n && n <= 10_000_000}) :
    {u : unit | Spec.wetness um === (if um <= 35 * 1_000 then Spec.Dry else if 2 * um <= 105 * 1_000
      then Spec.Average else Spec.Wet)} =
  Spec.wetness_def um

(* Vegetation under 40% is severe and under 60% moderate, moisture up to 50% and up to 75%, and sown land up to 75% of the
   usual and under 85%. *)
let (drought_levels @ total) (x : {x : int | 0 <= x && x <= 10_000}) (sown : {a : int | 0 <= a && a <= 100_000_000_000_000_000})
    (usual : {a : int | 0 < a && a <= 100_000_000_000_000_000}) :
    {u : unit | (Drought_spec.vci_level x = 2) = (x < 40 * 100) && (1 <= Drought_spec.vci_level x) = (x < 60 * 100)
      && (Drought_spec.mai_level x = 2) = (x <= 50 * 100) && (1 <= Drought_spec.mai_level x) = (x <= 75 * 100)
      && (Drought_spec.sown_level sown usual = 2) = (4 * sown <= 3 * usual)
      && (1 <= Drought_spec.sown_level sown usual) = (4 * sown <= 3 * usual || 20 * sown < 17 * usual)} =
  Drought_spec.vci_level_def x; Drought_spec.mai_level_def x; Drought_spec.sown_level_def sown usual

(* {1 The conditions}  What each says of the input, and that a refusal for it is not for another reason. *)

let (area_is @ total) (a : int) : {u : unit | is_area a = (0 < a && a <= 2_000_000_000)} = is_area_def a

let (own_shape @ total) (s : {s : sheet | has_cells s}) (k : {k : int | 0 <= k && k < Iarray.length s.cells}) :
    {u : unit | match Outline_map.item s.cells k with None -> false | Some row -> Iarray.length row = s.across} =
  has_cells_def s; let _ = own_cells s.cells (Iarray.length s.cells) s.across 0 k in ()

(* A sheet that is refused has a row with more or fewer cells than it says, or a size that no file has. *)
let (bad_shape @ total) (s : {s : sheet | has_cells s = false && 0 < Iarray.length s.cells}) :
    {d : int | s.across < 0 || 1_000_000_000_000 < s.across || 1_000_000_000_000 < Iarray.length s.cells
      || (match Outline_map.item s.cells d with None -> false | Some row -> Iarray.length row <> s.across)} =
  has_cells_def s; sized_def s; own_cells s.cells (Iarray.length s.cells) s.across 0 0

(* All seven at once, for the pixel in row [r] of the maps, map [j], and rows [a] and [b] of soil and slope. *)
let (good_input @ total) (i : {i : input | good i}) (j : {j : int | 0 <= j && j < years_of i.covers}) (n : int)
    (a : {a : int | 0 <= a && a < Iarray.length i.soil.cells}) (b : {b : int | 0 <= b && b < Iarray.length i.slope.cells}) :
    {u : unit | 1 <= Outline_map.size i.name && Outline_map.size i.name = Outline_map.size i.climate.name
      && byte_of i.name n = byte_of i.climate.name n && 1 <= years_of i.covers && years_of i.covers <= 80
      && Bigint.( < ) 0Z (Exact.units i.ground.frame.wide) && Bigint.( < ) 0Z (Exact.units i.ground.frame.high)
      && Bigint.( < ) 0Z (Exact.units i.soil.frame.wide) && Bigint.( < ) 0Z (Exact.units i.soil.frame.high)
      && Bigint.( < ) 0Z (Exact.units i.slope.frame.wide) && Bigint.( < ) 0Z (Exact.units i.slope.frame.high)
      && outline_exact i.outline && good_bins i.bins
      && (match cover_of i.covers j, i.covers with
          | Some t, first :: _ -> t.year = 2017 + j && fits_grid t i.ground.frame first.raster.across first.raster.down
            && Bigint.( = ) (Bigint.of_int (Outline_map.size t.raster.bytes))
                 (Bigint.mul (Bigint.of_int t.raster.down) (Bigint.of_int t.raster.across))
          | _ -> false)
      && (match Outline_map.item i.soil.cells a with None -> false | Some row -> Iarray.length row = i.soil.across)
      && (match Outline_map.item i.slope.cells b with None -> false | Some row -> Iarray.length row = i.slope.across)} =
  good_def i; holds_def Names i; holds_def Numbers i; holds_def Years i; holds_def Frames i; holds_def Bytes i;
    holds_def Cells i; holds_def Bins i;
  frame_exact_def i.ground.frame; frame_exact_def i.soil.frame; frame_exact_def i.slope.frame;
  Source_layers.few_years i.covers 2017; years_of_def i.covers; each_year i.covers 2017 j; own_bytes i.covers j;
  own_shape i.soil a; own_shape i.slope b;
  let _ = own_name i.name i.climate.name n in let _ = own_year i.covers 2017 j in
  match i.covers with [] -> () | t :: _ -> let _ = own_grid 2017 i.covers i.ground.frame t.raster.across t.raster.down j in ()
