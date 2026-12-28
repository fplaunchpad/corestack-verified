(* Entry 58, kharif-area-sown-percent: the land with a crop in kharif, in percent of the usual one.

   The usual land is the mean of the first eight maps, those of 2017 to 2024. The areas are added up from the maps by
   [Areas.Kernel], and the class of drought is that of [Drought_kernel.sown_land]. *)
open Values
open Two_codes
module Zone = Areas.Zone

(* {1 What is accepted} *)

(* One map for each year from 2017 on, the area of a pixel of each row, and the place of the season in the maps. *)
type input = { maps : int iarray iarray iarray; ground : int iarray; season : int }

(* The pixel outside in one map is outside in the other. *)
let[@def] like (a : int iarray) (i : int) (v : int) = (v < 0) = (item a i < 0)
let[@def] row_like (m : int iarray iarray) (r : int) (row : int iarray) =
  if 0 <= r && r < Iarray.length m then
    let j : {i : int | 0 <= i && i < Iarray.length m} = r in
    let a : int iarray = Iarray.Refined.get m j in
    Iarray.length row = Iarray.length a && Fill.every (like a) row 0 (Iarray.length row)
  else false

(* A map that [Two_codes] accepts, of the same land as [first]. *)
let[@def] map_fits (first : int iarray iarray) (ground : int iarray) (_ : int) (m : int iarray iarray) =
  good { values = m; ground } && Iarray.length m = Iarray.length first && Fill.every (row_like first) m 0 (Iarray.length m)

(* At least eight maps of the same land, and a season among them. *)
let[@def] accepted (i : input) =
  let n : int = Iarray.length i.maps in
  8 <= n && 0 <= i.season && i.season < n
  && (if 0 < n then
        let j : {k : int | 0 <= k && k < Iarray.length i.maps} = 0 in
        let first : int iarray iarray = Iarray.Refined.get i.maps j in
        Fill.every (map_fits first i.ground) i.maps 0 n
      else false)

(* {1 Definition} *)

(* The area of year [j], and -1 when there is no such map. *)
let[@def] area_of (w : which) (i : input) (j : int) =
  if 0 <= j && j < Iarray.length i.maps then
    let k : {k : int | 0 <= k && k < Iarray.length i.maps} = j in
    let m : int iarray iarray = Iarray.Refined.get i.maps k in
    area w { values = m; ground = i.ground } (Iarray.length m)
  else -1

(* One crop in kharif, two crops or three: they have a crop in kharif. *)
let[@def] sown (i : input) (j : int) = area_of (Three (8, 10, 11)) i j

let[@def] rec sown_in (i : input) (n : int) = if 0 < n then sown_in i (n - 1) + sown i (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The years that the percent needs. *)
let[@def transparent] needed (i : input) (j : int) = (0 <= j && j < 8) || j = i.season

let[@def] complete (i : input) (j : int) = area_of No_data i j = 0
(* 5,000 square kilometres. A percent of more can be too large for a machine number. *)
let[@def] fits (i : input) (j : int) = sown i j <= 50_000_000_000_000

let[@def] rec all_fine (i : input) (n : int) = if 0 < n then all_fine i (n - 1) && complete i (n - 1) && fits i (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

module Exact = struct
  open Bigint
  (* [q] is the part [s] of the eighth of [all], in hundredths of a percent, rounded down. *)
  let[@def] is_percent (s : int) (all : int) (q : int) =
    of_int q * of_int all <= 80_000Z * of_int s && 80_000Z * of_int s < (of_int q + 1Z) * of_int all
end

(* [now] is the land sown in the season and [eight] that of the eight years together, in square centimetres. [level]
   is the drought class of the area sown: 0 none, 1 moderate, 2 severe. *)
type figure = { now : int; eight : int; percent : int; level : int }

type answer =
  | Refused          (* the maps, the areas or the season are not as in [accepted] *)
  | Gap of int       (* the map of this year has a pixel without data *)
  | Large of int     (* more than 5,000 square kilometres are sown in this year *)
  | Never            (* no land is sown in any of the eight years *)
  | Percent of figure

let[@def] defined (i : input) (a : answer) =
  match a with
  | Refused -> not (accepted i)
  | Gap j -> accepted i && needed i j && not (complete i j)
  | Large j -> accepted i && needed i j && not (fits i j)
  | Never -> accepted i && all_fine i 8 && sown_in i 8 = 0
  | Percent f ->
    accepted i && all_fine i 8 && complete i i.season && fits i i.season
    && f.now = sown i i.season && f.eight = sown_in i 8 && 0 < f.eight && 0 <= f.percent
    && Exact.is_percent f.now f.eight f.percent && f.level = Drought_spec.sown_level (8 * f.now) f.eight

(* {1 Checks} *)

let (is_like @ total) (a : int iarray) (row : int iarray) : {b : bool | b = Fill.every (like a) row 0 (Iarray.length row)} =
  Helpers.check (like a) row (fun k -> let v = Iarray.Refined.get row k in ghost_ (like_def a k v); (v < 0) = (get a k < 0)) 0

let (check_map @ total) (first : int iarray iarray) (ground : int iarray) (j : int) (m : int iarray iarray) : {b : bool | b = map_fits first ground j m} =
  ghost_ (map_fits_def first ground j m);
  check_good { values = m; ground } && Iarray.length m = Iarray.length first
  && Helpers.check (row_like first) m (fun r ->
    let row = Iarray.Refined.get m r in
    ghost_ (row_like_def first r row);
    if r < Iarray.length first then begin
      let a = Iarray.Refined.get first r in Iarray.length row = Iarray.length a && is_like a row end else false) 0

let (check_accepted @ total) (i : input) : {b : bool | b = accepted i} =
  ghost_ (accepted_def i);
  let n = Iarray.length i.maps in
  8 <= n && 0 <= i.season && i.season < n
  && (let first = Iarray.Refined.get i.maps 0 in
      Helpers.check (map_fits first i.ground) i.maps (fun j -> check_map first i.ground j (Iarray.Refined.get i.maps j)) 0)

(* {1 The areas of a year} *)

let rec (row_three @ total) (r : int iarray) (z : {z : Zone.row | Iarray.length z = Iarray.length r && Fill.every (code_is r) z 0 (Iarray.length r)})
    (a : int) (n : {n : int | 0 <= n && n <= Iarray.length r}) :
    {u : unit | row_area (Three (8, 10, 11)) r a n = Zone.part z a 8 n + Zone.part z a 10 n + Zone.part z a 11 n} =
  row_area_def (Three (8, 10, 11)) r a n; Zone.part_def z a 8 n; Zone.part_def z a 10 n; Zone.part_def z a 11 n;
  if n = 0 then () else begin
    row_three r z a (n - 1); pixel_says r z (n - 1);
    let v = item r (n - 1) in Zone.meaning_def (0 <= v) v; counts_def (Three (8, 10, 11)) v
  end
[@@decreases let n : int = n in n]

let rec (three_add @ total) (p : {p : plot | good p})
    (z : {z : Zone.rows | Iarray.length z = Iarray.length p.values && Fill.every (row_is p.values) z 0 (Iarray.length p.values)})
    (a : {a : Zone.areas | Iarray.length a = Iarray.length p.ground && Fill.every (ground_is p.ground) a 0 (Iarray.length p.ground)})
    (n : {n : int | 0 <= n && n <= Iarray.length p.values}) :
    {u : unit | area (Three (8, 10, 11)) p n = Zone.area z a 8 n + Zone.area z a 10 n + Zone.area z a 11 n} =
  good_def p; area_def (Three (8, 10, 11)) p n; Zone.area_def z a 8 n; Zone.area_def z a 10 n; Zone.area_def z a 11 n;
  if n = 0 then () else begin
    let r : {r : int | r = n - 1 && 0 <= r && r < Iarray.length p.values} = n - 1 in
    three_add p z a r;
    in_row_def (Three (8, 10, 11)) p r; Zone.in_row_def z a 8 r; Zone.in_row_def z a 10 r; Zone.in_row_def z a 11 r;
    let row = Iarray.Refined.get p.values r in
    let zr : Zone.row = Iarray.Refined.get z r in
    let g : Zone.pixel_area = Iarray.Refined.get a r in
    Fill.every_at (row_is p.values) z r 0 (Iarray.length p.values); row_is_def p.values r zr;
    Fill.every_at (ground_is p.ground) a r 0 (Iarray.length p.ground); ground_is_def p.ground r g; Zone.area_at_def a r;
    row_three row zr (item p.ground r) (Iarray.length row)
  end
[@@decreases let n : int = n in n]

type year = { crops : int; gap : int }

let year (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps}) :
    {y : year | y.crops = sown i j && y.gap = area_of No_data i j && 0 <= y.crops} =
  let m = Iarray.Refined.get i.maps j in
  ghost_ (accepted_def i; let first = Iarray.Refined.get i.maps 0 in Fill.every_at (map_fits first i.ground) i.maps j 0 (Iarray.length i.maps); map_fits_def first i.ground j m);
  let p = { values = m; ground = i.ground } in
  ghost_ (good_def p);
  let z = zone m in
  let a = grounds i.ground in
  let #{ Areas.Kernel.a = x; b = y; c = w } = Areas.Kernel.totals z a 8 10 11 in
  let #{ Areas.Kernel.a = gap; b = _; c = _ } = Areas.Kernel.totals z a 14 14 14 in
  ghost_ (three_add p z a (Iarray.length m); adds p z a 8 10 (Iarray.length m); sown_def i j; area_of_def (Three (8, 10, 11)) i j; area_of_def No_data i j;
    area_tally (Three (8, 10, 11)) p (Iarray.length m));
  { crops = x + y + w; gap }

(* {1 The percent of two areas}  [now] and [eight] as in [figure]. The seasons of the pipelines have them as [sown / 8]
   and [usual]. *)

type surface = {a : int | 0 <= a && a <= 50_000_000_000_000}

let (percent_of @ total) (now : surface) (eight : {a : int | 0 < a && a <= 400_000_000_000_000}) :
    {q : int | 0 <= q && Exact.is_percent now eight q} =
  let top = Bigint.mul 80_000Z (Bigint.of_int now) in
  let q = Bigint.div top (Bigint.of_int eight) in
  ghost_ (
    let _ : {u : unit | 0Z <= q && q <= top} = () in
    let _ : {u : unit | top <= 4_000_000_000_000_000_000Z} = () in
    ());
  match Bigint.to_int_opt q with
  | Some q -> ghost_ (Exact.is_percent_def now eight q); q
  | None -> 0

(* {1 The program} *)

type sum = Whole of int | Stopped of answer

(* The first eight years, one after the other. *)
let rec eight_years (i : {i : input | accepted i}) (n : {n : int | 0 <= n && n <= 8 && n <= Iarray.length i.maps && all_fine i n})
    (s : {s : int | s = sown_in i n && 0 <= s && s <= n * 50_000_000_000_000}) :
    {r : sum | match r with
      | Whole s -> all_fine i 8 && s = sown_in i 8 && 0 <= s && s <= 400_000_000_000_000
      | Stopped a -> (match a with Gap _ | Large _ -> defined i a | _ -> false)} =
  if n = 8 then Whole s
  else begin
    ghost_ (accepted_def i);
    let y = year i n in
    ghost_ (complete_def i n; fits_def i n; all_fine_def i (n + 1); sown_in_def i (n + 1); defined_def i (Gap n); defined_def i (Large n));
    if y.gap <> 0 then Stopped (Gap n)
    else if y.crops > 50_000_000_000_000 then Stopped (Large n)
    else eight_years i (n + 1) (s + y.crops)
  end
[@@decreases let n : int = n in 8 - n]

let sown_percent (i : input) : {a : answer | defined i a} =
  if check_accepted i then begin
    ghost_ (accepted_def i; all_fine_def i 0; sown_in_def i 0);
    match eight_years i 0 0 with
    | Stopped a -> a
    | Whole eight ->
      let y = year i i.season in
      ghost_ (complete_def i i.season; fits_def i i.season);
      if y.gap <> 0 then begin ghost_ (defined_def i (Gap i.season)); Gap i.season end
      else if y.crops > 50_000_000_000_000 then begin ghost_ (defined_def i (Large i.season)); Large i.season end
      else if eight = 0 then begin ghost_ (defined_def i Never); Never end
      else begin
        let percent = percent_of y.crops eight in
        let level = Drought_kernel.sown_land (8 * y.crops) eight in
        let f = { now = y.crops; eight; percent; level } in
        ghost_ (defined_def i (Percent f));
        Percent f
      end
  end else begin ghost_ (defined_def i Refused); Refused end

(* {1 A second time, on the values of the maps} *)

(* The number of pixels of a row with a crop in kharif, and that number times the area of a pixel, over all rows. *)
let[@def] rec kharif_in (r : int iarray) (n : int) =
  if n <= 0 then 0 else match item r (n - 1) with 8 | 10 | 11 -> 1 + kharif_in r (n - 1) | _ -> kharif_in r (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] pixels_of (m : int iarray iarray) (r : int) =
  if 0 <= r && r < Iarray.length m then
    let j : {i : int | 0 <= i && i < Iarray.length m} = r in
    let row : int iarray = Iarray.Refined.get m j in
    kharif_in row (Iarray.length row)
  else 0
let[@def] rec square_cm (m : int iarray iarray) (ground : int iarray) (n : int) : Bigint.t =
  if n <= 0 then 0Z
  else Bigint.add (Bigint.mul (Bigint.of_int (item ground (n - 1))) (Bigint.of_int (pixels_of m (n - 1)))) (square_cm m ground (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] land_of (i : input) (j : int) : Bigint.t =
  if 0 <= j && j < Iarray.length i.maps then
    let k : {k : int | 0 <= k && k < Iarray.length i.maps} = j in
    let m : int iarray iarray = Iarray.Refined.get i.maps k in
    square_cm m i.ground (Iarray.length m)
  else 0Z
(* Year [j] when it is among the first [n]. *)
let[@def] upto (i : input) (n : int) (j : int) : Bigint.t = if j < n then land_of i j else 0Z
(* The eight years written out. *)
module Eight = struct
  open Bigint
  let[@def] first (i : input) (n : int) : Bigint.t =
    upto i n 0 + upto i n 1 + upto i n 2 + upto i n 3 + upto i n 4 + upto i n 5 + upto i n 6 + upto i n 7
  let[@def] all (i : input) : Bigint.t =
    land_of i 0 + land_of i 1 + land_of i 2 + land_of i 3 + land_of i 4 + land_of i 5 + land_of i 6 + land_of i 7
end

module Said = struct
  open Bigint
  (* A hundredth of a percent of the mean is [mean / 10,000], and there are [q] whole ones in the land of the season. *)
  let[@def] percent (season : Bigint.t) (eight : Bigint.t) (q : int) =
    let mean_80_000 : Bigint.t = eight in
    0Z < eight && 0Z <= of_int q && of_int q * mean_80_000 <= 80_000Z * season && 80_000Z * season < (of_int q + 1Z) * mean_80_000
  (* The class says the same as the percent before it is rounded: severe up to 75 percent, moderate below 85. *)
  let[@def] class_says (season : Bigint.t) (eight : Bigint.t) (level : int) =
    if 800Z * season <= 75Z * eight then Stdlib.( = ) level 2 else if 800Z * season < 85Z * eight then Stdlib.( = ) level 1 else Stdlib.( = ) level 0
end

(* As a number that is rounded: 85 percent or more is never a class, and below 75 percent is always the severe one. *)
let[@def] class_of_percent (q : int) (level : int) =
  if q < 7_500 then level = 2 else if q = 7_500 then level = 1 || level = 2 else if q < 8_500 then level = 1 else level = 0

let[@def] on_maps (i : input) (a : answer) =
  match a with
  | Percent f ->
    Said.percent (land_of i i.season) (Eight.all i) f.percent && Said.class_says (land_of i i.season) (Eight.all i) f.level
    && class_of_percent f.percent f.level
  | Never -> Eight.all i = 0Z
  | _ -> true

let rec (same_in @ total) (r : int iarray) (n : {n : int | 0 <= n}) : {u : unit | kharif_in r n = number (Three (8, 10, 11)) r n} =
  kharif_in_def r n; number_def (Three (8, 10, 11)) r n; counts_def (Three (8, 10, 11)) (item r (n - 1));
  if n = 0 then () else same_in r (n - 1)
[@@decreases let n : int = n in n]

let rec (same_tally @ total) (m : int iarray iarray) (ground : int iarray) (n : {n : int | 0 <= n && n <= Iarray.length m}) :
    {u : unit | square_cm m ground n = tally (Three (8, 10, 11)) { values = m; ground } n} =
  let p = { values = m; ground } in
  square_cm_def m ground n; tally_def (Three (8, 10, 11)) p n;
  if n = 0 then () else begin
    let r : {r : int | r = n - 1 && 0 <= r && r < Iarray.length m} = n - 1 in
    same_tally m ground r; pixels_of_def m r; number_in_def (Three (8, 10, 11)) p r;
    let row = Iarray.Refined.get m r in same_in row (Iarray.length row)
  end
[@@decreases let n : int = n in n]

let (map_good @ total) (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps}) :
    {u : unit | good { values = Iarray.Refined.get i.maps j; ground = i.ground }} =
  let m = Iarray.Refined.get i.maps j in let first = Iarray.Refined.get i.maps 0 in
  accepted_def i; Fill.every_at (map_fits first i.ground) i.maps j 0 (Iarray.length i.maps); map_fits_def first i.ground j m

let (same_land @ total) (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps}) :
    {u : unit | land_of i j = Bigint.of_int (sown i j)} =
  let m = Iarray.Refined.get i.maps j in
  let p = { values = m; ground = i.ground } in
  map_good i j; good_def p; land_of_def i j; sown_def i j; area_of_def (Three (8, 10, 11)) i j;
  same_tally m i.ground (Iarray.length m); area_tally (Three (8, 10, 11)) p (Iarray.length m)

let rec (small_sum @ total) (i : {i : input | accepted i}) (n : {n : int | 0 <= n && n <= 8 && all_fine i n}) :
    {u : unit | 0 <= sown_in i n && sown_in i n <= n * 50_000_000_000_000 && Bigint.of_int (sown_in i n) = Eight.first i n} =
  accepted_def i; sown_in_def i n; all_fine_def i n; Eight.first_def i n; Eight.first_def i (n - 1);
  let (year @ total) (j : int) : {u : unit | upto i n j = (if j < n then land_of i j else 0Z) && upto i (n - 1) j = (if j < n - 1 then land_of i j else 0Z)} =
    upto_def i n j; upto_def i (n - 1) j in
  year 0; year 1; year 2; year 3; year 4; year 5; year 6; year 7;
  if n = 0 then () else begin
    let j : {j : int | j = n - 1 && 0 <= j && j < Iarray.length i.maps && j < 8} = n - 1 in
    small_sum i j; fits_def i j; same_land i j;
    let m = Iarray.Refined.get i.maps j in
    map_good i j; good_def { values = m; ground = i.ground }; sown_def i j; area_of_def (Three (8, 10, 11)) i j;
    area_tally (Three (8, 10, 11)) { values = m; ground = i.ground } (Iarray.length m)
  end
[@@decreases let n : int = n in n]

let (whole_sum @ total) (i : input) : {u : unit | Eight.first i 8 = Eight.all i} =
  Eight.first_def i 8; Eight.all_def i; upto_def i 8 0; upto_def i 8 1; upto_def i 8 2; upto_def i 8 3; upto_def i 8 4; upto_def i 8 5; upto_def i 8 6; upto_def i 8 7

let (says @ total) (i : input) (a : {a : answer | defined i a}) : {u : unit | on_maps i a} =
  defined_def i a; on_maps_def i a;
  match a with
  | Percent f ->
    accepted_def i; small_sum i 8; whole_sum i; same_land i i.season;
    Exact.is_percent_def f.now f.eight f.percent; Said.percent_def (land_of i i.season) (Eight.all i) f.percent;
    Said.class_says_def (land_of i i.season) (Eight.all i) f.level; class_of_percent_def f.percent f.level;
    fits_def i i.season; Drought_spec.sown_level_def (8 * f.now) f.eight
  | Never -> small_sum i 8; whole_sum i
  | _ -> ()

(* {1 No pixel is left out}  When there is a percent, every pixel inside has a class of land in every year that it needs. *)

let rec (no_gap_row @ total) (r : int iarray) (a : {a : int | 1 <= a && a <= 2_000_000_000}) (n : {n : int | 0 <= n && n <= 40_000 && row_area No_data r a n = 0})
    (k : {k : int | 0 <= k && k < n}) : {u : unit | not (counts No_data (item r k))} =
  row_area_def No_data r a n; row_tally No_data r a (n - 1);
  if k = n - 1 then () else no_gap_row r a (n - 1) k
[@@decreases let n : int = n in n]

let rec (no_gap @ total) (p : {p : plot | good p}) (n : {n : int | 0 <= n && n <= Iarray.length p.values && area No_data p n = 0})
    (r : {i : int | 0 <= i && i < Iarray.length p.values}) (k : {k : int | r < n && 0 <= k && k < Iarray.length (Iarray.Refined.get p.values r)}) :
    {u : unit | (let v = item (Iarray.Refined.get p.values r) k in v < 0 || (1 <= v && v <= 13))} =
  let q : {q : int | q = n - 1 && 0 <= q && q < Iarray.length p.values} = n - 1 in
  good_def p;
  let row = Iarray.Refined.get p.values q in
  let a = Iarray.Refined.get p.ground q in
  area_def No_data p n; area_tally No_data p q; in_row_def No_data p q;
  Fill.every_at (row_fits (width p.values)) p.values q 0 (Iarray.length p.values); row_fits_def (width p.values) q row;
  Fill.every_at ground_fits p.ground q 0 (Iarray.length p.ground); ground_fits_def q a; item_def p.ground q;
  row_tally No_data row a (Iarray.length row);
  if r = q then begin no_gap_row row a (Iarray.length row) k; counts_def No_data (item row k) end
  else no_gap p q r k
[@@decreases let n : int = n in n]

let rec (fine_at @ total) (i : input) (n : {n : int | 0 <= n && all_fine i n}) (j : {j : int | 0 <= j && j < n}) : {u : unit | complete i j && fits i j} =
  all_fine_def i n; if j = n - 1 then () else fine_at i (n - 1) j
[@@decreases let n : int = n in n]

(* [m] is the map of year [j]. *)
let (all_pixels_known @ total) (i : input) (f : {f : figure | defined i (Percent f)}) (j : {k : int | 0 <= k && k < Iarray.length i.maps})
    (m : {m : int iarray iarray | needed i j && m === Iarray.Refined.get i.maps j})
    (r : {i : int | 0 <= i && i < Iarray.length m}) (k : {k : int | 0 <= k && k < Iarray.length (Iarray.Refined.get m r)}) :
    {u : unit | (let v = item (Iarray.Refined.get m r) k in v < 0 || (1 <= v && v <= 13))} =
  defined_def i (Percent f); map_good i j; (if j < 8 then fine_at i 8 j else ()); complete_def i j; area_of_def No_data i j;
  no_gap { values = m; ground = i.ground } (Iarray.length m) r k

(* The program with both contracts. *)
let run (i : input) : {a : answer | defined i a && on_maps i a} =
  let a = sown_percent i in
  ghost_ (says i a);
  a
