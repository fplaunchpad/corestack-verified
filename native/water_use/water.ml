(* The code of [Water_spec]: one pixel with all its years. *)
open Values
open Water_spec

(* {1 The input} *)

let rec (row_from @ total) (low : int) (high : int) (a : row) (k : {k : int | 0 <= k && k <= Iarray.length a}) :
    {b : bool | b = Fill.every ((from_to low) high) a k (Iarray.length a)} =
  ghost_ (Fill.every_def ((from_to low) high) a k (Iarray.length a));
  if k = Iarray.length a then true
  else begin
    let v = Iarray.Refined.get a k in
    ghost_ (Vox_iarray.at_get a k; from_to_def low high k v);
    if v = gone || (low <= v && v <= high) then row_from low high a (k + 1) else false
  end
[@@decreases let k : int = k in let n : int = Iarray.length a in if k <= n then n - k else 0]

let[@inline] (row_ok @ total) (n : int) (low : int) (high : int) (a : row) : {b : bool | b = row_good n low high a} =
  ghost_ (row_good_def n low high a);
  if Iarray.length a = n then row_from low high a 0 else false

let (year_ok @ total) (y : year) : {b : bool | b = year_good y} =
  ghost_ (year_good_def y);
  row_ok 12 0 100_000 y.aet && row_ok 12 0 100_000 y.pet
  && row_ok 14 (-1_000_000) 1_000_000 y.ndvi && row_ok 14 (-100_000) 2_000_000 y.sun
  && row_ok 14 180_000 340_000 y.warm && row_ok 14 180_000 340_000 y.cold
  && row_ok 14 0 10_000_000 y.damp && row_ok 14 40_000 110_000 y.press
  && (let k = y.kind in k = gone || (0 <= k && k <= 255))

let rec (years_ok @ total) (l : year list) : {b : bool | b = years_good l} =
  ghost_ (years_good_def l);
  match l with [] -> true | y :: later -> if year_ok y then years_ok later else false

let (valid_of @ total) (i : input) : {b : bool | b = valid i} =
  ghost_ (valid_def i);
  1900 <= i.first && i.first <= 2100 && arguments_good i.given
  && (let n = size_of_years i.years 100 in 1 <= n && n <= 100) && years_ok i.years

(* {1 The tools} *)

(* A quotient of numbers that are not negative is not larger than the first. *)
let[@inline] (rounded @ total) (a : {a : int | 0 <= a && a <= 2_000_000_000_000}) (b : {b : int | 0 < b && b <= 1_000_000_000}) :
    {q : int | q = round a b && 0 <= q && q <= a} =
  ghost_ (round_def a b);
  let q = Rounding.divide Rounding.Nearest a b in
  ghost_ (Rounding.Exact.between_def 0 a a b; Scaled.Order.larger (Bigint.of_int a) 1Z (Bigint.of_int b); Rounding.stays Rounding.Nearest 0 a a b q);
  q

(* The place [k] of a fill, from the value there and the two next to it. *)
let[@def] near_values (x : int) (before : int) (after : int) =
  if x <> gone then x
  else if before <> gone then (if after <> gone then round (before + after) 2 else round before 1)
  else if after <> gone then round after 1 else gone

let (filled_is @ total) (f : (int -> int) @ total) (n : int) (k : int) :
    {u : unit | filled f n k = near_values (f k) (if 0 < k then f (k - 1) else gone) (if k < n - 1 then f (k + 1) else gone)} =
  filled_def f n k; near_values_def (f k) (if 0 < k then f (k - 1) else gone) (if k < n - 1 then f (k + 1) else gone)

let (one @ total) (a : {a : int | -1_000_000_000_000 < a && a <= 1_000_000_000_000}) (q : {q : int | q = round a 1}) : {u : unit | q = a} =
  ghost_ (let p = Rounding.divide Rounding.Nearest a 1 in
    round_def a 1; Rounding.rounds_def Rounding.Nearest a 1 p; Rounding.Exact.nearest_def a 1 p)

type low = {l : int | -1_000_000 <= l && l <= 0}
type high = {h : int | 0 <= h && h <= 1_000_000_000_000}

let[@inline] (near_values_of @ total) (low : low) (high : high) (x : {v : int | v = gone || (low <= v && v <= high)})
    (before : {v : int | v = gone || (low <= v && v <= high)}) (after : {v : int | v = gone || (low <= v && v <= high)}) :
    {v : int | v = near_values x before after && (v = gone || (low <= v && v <= high))} =
  ghost_ (near_values_def x before after);
  if x <> gone then x
  else if before <> gone then begin
    if after <> gone then begin
      let s = before + after in
      ghost_ (round_def s 2);
      let q = Rounding.divide Rounding.Nearest s 2 in
      ghost_ (Rounding.rounds_def Rounding.Nearest s 2 q; Rounding.Exact.nearest_def s 2 q);
      q
    end else begin ghost_ (one before (round before 1)); before end
  end
  else if after <> gone then begin ghost_ (one after (round after 1)); after end
  else gone

(* {1 Rows of 12 months} *)

type month = {k : int | 0 <= k && k < 12}

let[@inline] (row_of_months @ total) (f : (int -> int) @ total) (g : ((k : month) -> {v : int | v = f k}) @ total) : {a : row | row_of f a} =
  let a = [: g 0; g 1; g 2; g 3; g 4; g 5; g 6; g 7; g 8; g 9; g 10; g 11 :] in
  ghost_ (row_of_def f a;
    item_def a 0; item_def a 1; item_def a 2; item_def a 3; item_def a 4; item_def a 5; item_def a 6; item_def a 7; item_def a 8; item_def a 9; item_def a 10; item_def a 11;
    agrees_def f a 12; agrees_def f a 11; agrees_def f a 10; agrees_def f a 9; agrees_def f a 8; agrees_def f a 7; agrees_def f a 6; agrees_def f a 5;
    agrees_def f a 4; agrees_def f a 3; agrees_def f a 2; agrees_def f a 1; agrees_def f a 0);
  a

(* What a row says of each month. *)
let rec (agrees_at @ total) (f : (int -> int) @ total) (a : row) (n : {n : int | 0 <= n && agrees f a n}) (k : {k : int | 0 <= k && k < n}) : {u : unit | item a k = f k} =
  agrees_def f a n; if k = n - 1 then () else agrees_at f a (n - 1) k
[@@decreases let n : int = n in n]

let (row_at @ total) (f : (int -> int) @ total) (a : {a : row | row_of f a}) (k : month) : {u : unit | item a k = f k && Iarray.length a = 12} =
  row_of_def f a; agrees_at f a 12 k

(* {1 One year} *)

let (good_at @ total) (n : int) (low : int) (high : int) (a : {a : row | row_good n low high a}) (k : {k : int | 0 <= k && k < n}) :
    {u : unit | Iarray.length a = n && (item a k = gone || (low <= item a k && item a k <= high))} =
  row_good_def n low high a; Fill.every_at ((from_to low) high) a k 0 n; from_to_def low high k (Iarray.Refined.get a k); item_def a k

type good_year = {y : year | year_good y}
type place14 = {k : int | 0 <= k && k < 14}

let[@inline] (greenness_of @ total) (y : good_year) (k : place14) :
    {v : int | v = greenness y k && (v = gone || (-1_000_000 <= v && v <= 1_000_000))} =
  let a = y.ndvi in
  ghost_ (year_good_def y; greenness_def y k; filled_is (item y.ndvi) 14 k; good_at 14 (-1_000_000) 1_000_000 a k;
    if 0 < k then good_at 14 (-1_000_000) 1_000_000 a (k - 1); if k < 13 then good_at 14 (-1_000_000) 1_000_000 a (k + 1));
  let x = get a k in
  if x <> gone then begin ghost_ (near_values_def x (if 0 < k then item a (k - 1) else gone) (if k < 13 then item a (k + 1) else gone)); x end
  else near_values_of (-1_000_000) 1_000_000 x (if 0 < k then get a (k - 1) else gone) (if k < 13 then get a (k + 1) else gone)

(* The class once a year. Its number and its limits are in a range that the arithmetic needs. *)
let (class_sane @ total) (kind : int) : {u : unit | Light.sane (of_class kind)} =
  of_class_def kind; Light.sane_def (of_class kind)

(* The growth of a month as the program finds it: a function of the values of that month and of the filled
   NDVI, and of nothing else. The contract asks for a number near the G of the rule. This says which one it is. *)
let[@def] own_growth (t : Vapour.table @ immutable total) (plain : int) (kind : int) (n : int) (sun : int) (warm : int) (cold : int) (damp : int) (press : int) =
  let c = of_class kind in
  if has_parameters plain kind && Light.sane c && -1_000_000 <= n && n <= 1_000_000 && -100_000 <= sun && sun <= 2_000_000 && 180_000 <= warm && warm <= 340_000
    && 180_000 <= cold && cold <= 340_000 && 0 <= damp && damp <= 10_000_000 && 40_000 <= press && press <= 110_000
  then Light.grams t sun n warm cold damp press c else gone

let[@def] own_at (t : Vapour.table @ immutable total) (plain : int) (y : year) (k : int) =
  own_growth t plain y.kind (greenness y k) (item y.sun k) (item y.warm k) (item y.cold k) (item y.damp k) (item y.press k)

let[@def] rec are_own (t : Vapour.table @ immutable total) (plain : int) (y : year) (g : row) (k : int) =
  if 0 < k then item g (k - 1) = own_at t plain y (k - 1) && are_own t plain y g (k - 1) else true
[@@decreases let k : int = k in if 0 < k then k else 0]

let (growth @ total) (t : Vapour.table) (plain : int) (y : good_year) (c : {c : Light.good_class | c === of_class y.kind}) (has : {b : bool | b = has_parameters plain y.kind})
    (k : place14) : {g : int | is_growth plain y k g && g = own_at t plain y k && (g = gone || (0 <= g && g <= 99_610_560))} =
  let n = greenness_of y k in
  let sun = get y.sun k in let warm = get y.warm k in let cold = get y.cold k in let damp = get y.damp k in let press = get y.press k in
  ghost_ (year_good_def y; has_growth_def plain y k; good_at 14 (-100_000) 2_000_000 y.sun k; good_at 14 180_000 340_000 y.warm k; good_at 14 180_000 340_000 y.cold k;
    good_at 14 0 10_000_000 y.damp k; good_at 14 40_000 110_000 y.press k;
    own_at_def t plain y k; own_growth_def t plain y.kind n sun warm cold damp press);
  if has && n <> gone && sun <> gone && warm <> gone && cold <> gone && damp <> gone && press <> gone then begin
    let g = Light.grams t sun n warm cold damp press c in
    ghost_ (is_growth_def plain y k g);
    g
  end else begin ghost_ (is_growth_def plain y k gone); gone end

let (growth_row @ total) (t : Vapour.table) (plain : int) (y : good_year) : {g : row | Iarray.length g = 14 && are_growths plain y g 14 && are_own t plain y g 14} =
  ghost_ (class_sane y.kind);
  let c = of_class y.kind in
  let has = has_parameters plain y.kind in
  let f (k : place14) : {g : int | is_growth plain y k g && g = own_at t plain y k} = growth t plain y c has k in
  let a = [: f 0; f 1; f 2; f 3; f 4; f 5; f 6; f 7; f 8; f 9; f 10; f 11; f 12; f 13 :] in
  ghost_ (let l (k : {k : int | 0 <= k && k <= 14}) : {u : unit | are_growths plain y a k = (if 0 < k then is_growth plain y (k - 1) (item a (k - 1)) && are_growths plain y a (k - 1) else true)
        && are_own t plain y a k = (if 0 < k then item a (k - 1) = own_at t plain y (k - 1) && are_own t plain y a (k - 1) else true)} =
      are_growths_def plain y a k; are_own_def t plain y a k in
    item_def a 0; item_def a 1; item_def a 2; item_def a 3; item_def a 4; item_def a 5; item_def a 6; item_def a 7; item_def a 8; item_def a 9; item_def a 10; item_def a 11; item_def a 12; item_def a 13;
    l 14; l 13; l 12; l 11; l 10; l 9; l 8; l 7; l 6; l 5; l 4; l 3; l 2; l 1; l 0);
  a

(* What the row says of one place, and between which numbers it is. *)
let rec (growth_at @ total) (plain : int) (y : year) (g : row) (n : {n : int | 0 <= n && are_growths plain y g n}) (k : {k : int | 0 <= k && k < n}) :
    {u : unit | is_growth plain y k (item g k) && (item g k = gone || (0 <= item g k && item g k <= 99_610_560))} =
  are_growths_def plain y g n; is_growth_def plain y k (item g k);
  if k = n - 1 then () else growth_at plain y g (n - 1) k
[@@decreases let n : int = n in n]

type arguments_ok = {a : arguments | arguments_good a}

let[@inline] (gpp_of @ total) (plain : int) (y : year) (again : int) (g : {g : row | Iarray.length g = 14 && are_growths plain y g 14}) (k : month) :
    {v : int | v = ((gpp again) g) k && (v = gone || (0 <= v && v <= 99_610_560))} =
  let at (j : place14) : {v : int | v = item g j && (v = gone || (0 <= v && v <= 99_610_560))} = ghost_ (growth_at plain y g 14 j); get g j in
  ghost_ (gpp_def again g k; filled_is (item g) 14 (k + 1));
  let x = at (k + 1) in
  if again = 1 then near_values_of 0 99_610_560 x (at k) (if k < 12 then at (k + 2) else gone) else x

let (gpp_range @ total) (plain : int) (y : year) (again : int) (g : {g : row | Iarray.length g = 14 && are_growths plain y g 14}) (k : month) :
    {u : unit | ((gpp again) g) k = gone || (0 <= ((gpp again) g) k && ((gpp again) g) k <= 99_610_560)} =
  let _ = gpp_of plain y again g k in ()

let (gpp_row @ total) (plain : int) (y : year) (again : int) (g : {g : row | Iarray.length g = 14 && are_growths plain y g 14}) :
    {r : row | row_of ((gpp again) g) r} =
  row_of_months ((gpp again) g) (fun k -> gpp_of plain y again g k)

(* The two rates of a month. *)
let[@inline] (rate @ total) (a : {a : row | row_good 12 0 100_000 a}) (k : month) : {v : int | v = item a k && (v = gone || (0 <= v && v <= 100_000))} =
  ghost_ (good_at 12 0 100_000 a k); get a k

let[@inline] (mai_of @ total) (y : good_year) (k : month) : {v : int | v = (mai_before y) k && (v = gone || (0 <= v && v <= 100_000_000_000))} =
  ghost_ (year_good_def y; mai_before_def y k);
  let e = rate y.aet k in let p = rate y.pet k in
  if e = gone || p = gone || p = 0 then gone else rounded (1_000_000 * e) p

(* A row, and with [again] = 1 the row after the fill. *)
let[@inline] (refilled @ total) (f : (int -> int) @ total) (g : (int -> int) @ total) (high : high)
    (range : ((k : month) -> {u : unit | f k = gone || (0 <= f k && f k <= high)}) @ total)
    (says : ((k : int) -> {u : unit | g k = filled f 12 k}) @ total)
    (a : {a : row | row_of f a}) : {r : row | row_of g r} =
  let at (k : month) : {v : int | v = f k && (v = gone || (0 <= v && v <= high))} = ghost_ (row_at f a k; range k); get a k in
  row_of_months g (fun k ->
    ghost_ (says k; filled_is f 12 k);
    near_values_of 0 high (at k) (if 0 < k then at (k - 1) else gone) (if k < 11 then at (k + 1) else gone))

let rec (same_row @ total) (f : (int -> int) @ total) (g : (int -> int) @ total) (same : ((k : int) -> {u : unit | f k = g k}) @ total) (a : row)
    (n : {n : int | 0 <= n && agrees f a n}) : {u : unit | agrees g a n} =
  agrees_def f a n; agrees_def g a n; if n = 0 then () else begin same (n - 1); same_row f g same a (n - 1) end
[@@decreases let n : int = n in n]

let (mai_row @ total) (again : int) (y : good_year) : {r : row | row_of ((mai again) y) r} =
  let a = row_of_months (mai_before y) (fun k -> mai_of y k) in
  if again = 1 then
    refilled (mai_before y) ((mai again) y) 100_000_000_000 (fun k -> let _ = mai_of y k in ()) (fun k -> mai_def again y k) a
  else begin
    ghost_ (row_of_def (mai_before y) a; row_of_def ((mai again) y) a; same_row (mai_before y) ((mai again) y) (fun k -> mai_def again y k) a 12);
    a
  end

let (rwdi_row @ total) (again : int) (y : year) (m : {m : row | row_of ((mai again) y) m}) : {r : row | row_of ((rwdi again) y) r} =
  row_of_months ((rwdi again) y) (fun k ->
    ghost_ (rwdi_def again y k; row_at ((mai again) y) m k);
    let v = get m k in
    if v = gone then gone else if 1_000_000 < v then 0 else 1_000_000 - v)

let (wue_row @ total) (again : int) (y : good_year) (g : row) (p : {p : row | row_of ((gpp again) g) p})
    (range : ((k : month) -> {u : unit | ((gpp again) g) k = gone || (0 <= ((gpp again) g) k && ((gpp again) g) k <= 99_610_560)}) @ total) :
    {r : row | row_of (((wue again) y) g) r} =
  let one (k : month) : {v : int | v = (((wue_before again) y) g) k && (v = gone || (0 <= v && v <= 100_000_000_000))} =
    ghost_ (wue_before_def again y g k; row_at ((gpp again) g) p k; range k; year_good_def y);
    let v = get p k in let e = rate y.aet k in
    if v = gone || e = gone || e = 0 then gone else rounded (1000 * v) e in
  let a = row_of_months (((wue_before again) y) g) (fun k -> one k) in
  if again = 1 then
    refilled (((wue_before again) y) g) (((wue again) y) g) 100_000_000_000 (fun k -> let _ = one k in ()) (fun k -> wue_def again y g k) a
  else begin
    ghost_ (row_of_def (((wue_before again) y) g) a; row_of_def (((wue again) y) g) a;
      same_row (((wue_before again) y) g) (((wue again) y) g) (fun k -> wue_def again y g k) a 12);
    a
  end

let (mean @ total) (least : int) (a : row) : {q : int | is_annual_mean least a q} =
  let r = { low = 0; high = 1_000_000_000_000 } in
  ghost_ (a_value_def (); Means.fits_def r);
  let q = Means.mean_of Rounding.Nearest r a 0 12 least gone in
  ghost_ (is_annual_mean_def least a q);
  q

(* {1 Annual totals} *)

let rec (day_sum @ total) (year : int) (a : {a : row | row_good 12 0 100_000 a}) (n : {n : int | 0 <= n && n <= 12 && (n = 0 || Means.count (a_value ()) a 0 n = n)})
    (k : {k : int | 0 <= k && k <= n}) (s : {s : int | s = sum_of_days year a k && 0 <= s && s <= 3_100_000 * k}) : {s : int | s = sum_of_days year a n && 0 <= s && s <= 40_000_000} =
  if k = n then s
  else begin
    ghost_ (sum_of_days_def year a (k + 1); let r = a_value () in a_value_def (); Means.fits_def r; Means.all_known r a 0 n k; known_def r a k; present_def r (item a k));
    let v = rate a k in
    let d = days year k in
    ghost_ (days_def year k; over_days_def v d);
    day_sum year a n (k + 1) (s + over_days v d)
  end
[@@decreases let k : int = k in let n : int = n in n - k]

let (total @ total) (year : int) (months : {m : int | 1 <= m}) (a : {a : row | row_good 12 0 100_000 a}) : {t : int | t = annual_total year months a} =
  let r = { low = 0; high = 1_000_000_000_000 } in
  ghost_ (a_value_def (); Means.fits_def r; annual_total_def year months a; sum_of_days_def year a 0; Means.ranges r a 0 12; Means.sum_at_least_0 r a 0 12);
  let #{ Means.n; s } = Means.tally r a 0 12 in
  if n = 12 then day_sum year a 12 0 0 else if n < months then gone
  else begin
    ghost_ (round_def (365 * s) n);
    Rounding.divide Rounding.Nearest (365 * s) n
  end

let (year_of @ total) (t : Vapour.table) (a : arguments_ok) (year : int) (y : good_year) : {r : year_result | is_year a year y r && are_own t a.plain y r.g14 14} =
  ghost_ (arguments_good_def a; year_good_def y);
  let g14 = growth_row t a.plain y in
  let gpp12 = gpp_row a.plain y a.again g14 in
  let mai12 = mai_row a.again y in
  let rwdi12 = rwdi_row a.again y mai12 in
  let wue12 = wue_row a.again y g14 gpp12 (fun k -> gpp_range a.plain y a.again g14 k) in
  let r = { aet_total = total year a.months y.aet; pet_total = total year a.months y.pet; g14; gpp12; mai12; rwdi12; wue12;
    gpp_mean = mean a.least gpp12; mai_mean = mean a.least mai12; rwdi_mean = mean a.least rwdi12; wue_mean = mean a.least wue12 } in
  ghost_ (is_year_def a year y r);
  r

(* {1 Drought} *)

type tally = #{ seen : int; dry : int; sum : int }

(* The values of a row are from 0 to 10^11, as [mai_range] says. *)
let (mai_range @ total) (again : int) (y : good_year) (k : month) :
    {u : unit | ((mai again) y) k = gone || (0 <= ((mai again) y) k && ((mai again) y) k <= 100_000_000_000)} =
  ghost_ (
    let at (k : month) : {v : int | v = (mai_before y) k && (v = gone || (0 <= v && v <= 100_000_000_000))} = mai_of y k in
    mai_def again y k; filled_is (mai_before y) 12 k;
    let _ = at k in let b = if 0 < k then at (k - 1) else gone in let c = if k < 11 then at (k + 1) else gone in
    let _ = near_values_of 0 100_000_000_000 (at k) b c in ())

let rec (size_range @ total) (l : int list) (most : {m : int | 0 <= m && m <= 100}) : {u : unit | 0 <= size l most && size l most <= most + 1} =
  size_def l most; match l with [] -> () | _ :: later -> if most = 0 then () else size_range later (most - 1)

let rec (years_range @ total) (l : year list) (most : {m : int | 0 <= m && m <= 100}) : {u : unit | 0 <= size_of_years l most && size_of_years l most <= most + 1} =
  size_of_years_def l most; match l with [] -> () | _ :: later -> if most = 0 then () else years_range later (most - 1)

let (place_of @ total) (m : {m : int | 1 <= m && m <= 12}) : {k : month | k = place m} = ghost_ (place_def m); place m

let rec (season_of @ total) (again : int) (y : good_year) (r : {r : row | row_of ((mai again) y) r}) (limit : int) (l : {l : int list | season_good l})
    (n : {n : int | 0 <= n && n <= 12 && size l n <= n}) :
    {t : tally | t.#seen = seen ((mai again) y) l && t.#dry = dry_months ((mai again) y) limit l && t.#sum = sum_present ((mai again) y) l
      && 0 <= t.#dry && t.#dry <= t.#seen && t.#seen <= n && 0 <= t.#sum && t.#sum <= 100_000_000_000 * n} =
  ghost_ (season_good_def l; seen_def ((mai again) y) l; dry_months_def ((mai again) y) limit l; sum_present_def ((mai again) y) l; size_def l n);
  match l with
  | [] -> #{ seen = 0; dry = 0; sum = 0 }
  | m :: later ->
    let k = place_of m in
    ghost_ (if 0 < n then size_range later (n - 1); row_at ((mai again) y) r k; mai_range again y k);
    let v = get r k in
    let #{ seen; dry; sum } = season_of again y r limit later (n - 1) in
    if v = gone then #{ seen; dry; sum } else #{ seen = seen + 1; dry = (if v <= limit then dry + 1 else dry); sum = sum + v }

let (state_of @ total) (a : arguments_ok) (y : good_year) (r : {r : row | row_of ((mai a.again) y) r}) :
    {s : state | s === state a y && (match s with Drought m -> 0 <= m && m <= 1_200_000_000_000 | _ -> true)} =
  ghost_ (arguments_good_def a; state_def a y);
  let #{ seen; dry; sum } = season_of a.again y r a.limit a.season 12 in
  if seen < a.need then Unknown else if a.dry <= dry then begin
    let q = rounded sum seen in Drought q end
  else No_drought

let[@def] rec all_own (t : Vapour.table @ immutable total) (plain : int) (l : year list) (r : year_result list) =
  match l, r with
  | [], [] -> true
  | y :: later, s :: rest -> are_own t plain y s.g14 14 && all_own t plain later rest
  | _ -> false

type years_seen = #{ all : year_result list; found : int; count : int; total_strength : int }

let rec (years_of @ total) (t : Vapour.table) (a : arguments_ok) (year : int) (l : {l : year list | years_good l}) (n : {n : int | 0 <= n && n <= 100 && size_of_years l n <= n}) :
    {s : years_seen | are_years a year l s.#all && all_own t a.plain l s.#all && s.#found = droughts a l && s.#count = counted a l && s.#total_strength = strength a l
      && 0 <= s.#found && s.#found <= n && 0 <= s.#count && s.#count <= n && 0 <= s.#total_strength && s.#total_strength <= 1_200_000_000_000 * n} =
  ghost_ (arguments_good_def a; years_good_def l; size_of_years_def l n; droughts_def a l; counted_def a l; strength_def a l);
  match l with
  | [] -> ghost_ (are_years_def a year l []; all_own_def t a.plain l []); #{ all = []; found = 0; count = 0; total_strength = 0 }
  | y :: later ->
    let r = year_of t a year y in
    ghost_ (if 0 < n then years_range later (n - 1); is_year_def a year y r);
    let state = state_of a y r.mai12 in
    let #{ all; found; count; total_strength } = years_of t a (year + 1) later (n - 1) in
    let all = r :: all in
    ghost_ (are_years_def a year l all; all_own_def t a.plain l all);
    match state with
    | Unknown -> #{ all; found; count = count + a.blank; total_strength }
    | No_drought -> #{ all; found; count = count + 1; total_strength }
    | Drought m -> #{ all; found = found + 1; count = count + 1; total_strength = total_strength + m }

let[@inline] (over @ total) (n : {n : int | 0 <= n && n <= 1_000_000_000_000_000}) (d : {d : int | 0 <= d && d <= 100}) : {q : int | q = (if d = 0 then gone else round n d)} =
  if d = 0 then gone else begin ghost_ (round_def n d); Rounding.divide Rounding.Nearest n d end

(* One pixel. *)
let (pixel @ total) (t : Vapour.table) (i : input) : {r : answer option | is_answer i r && (match r with Some r -> all_own t i.given.plain i.years r.all | None -> true)} =
  if valid_of i then begin
    let a = i.given in
    ghost_ (valid_def i);
    let #{ all; found; count; total_strength } = years_of t a i.first i.years 100 in
    ghost_ (period_def a i.years; intensity_def a i.years);
    let r = Some { all; return_period = over (1000 * count) found; drought_intensity = over total_strength found } in
    ghost_ (is_answer_def i r);
    r
  end else begin ghost_ (is_answer_def i None); None end
