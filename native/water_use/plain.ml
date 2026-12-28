(* The rule a second time, on the numbers of the input and of the answer, in other words than [Water_spec].
   Each law holds for every accepted input. A month [k] is from 0 for July to 11 for June. *)
open Values
open Water_spec

type month = Water.month

(* {1 Rounding}  [q] is the nearest whole number to [n / d], and a half goes up: 2 q d <= 2 n + d < 2 (q + 1) d. *)

module Exact = struct
  open Bigint
  let[@def] nearest (n : int) (d : int) (q : int) =
    2Z * of_int q * of_int d <= 2Z * of_int n + of_int d && 2Z * of_int n + of_int d < 2Z * (of_int q + 1Z) * of_int d
end
open Exact

let (round_says @ total) (n : int) (d : {d : int | 0 < d && d <= 1_000_000_000_000}) : {u : unit | nearest n d (round n d)} =
  ghost_ (
    let q = Rounding.divide Rounding.Nearest n d in
    round_def n d; Rounding.rounds_def Rounding.Nearest n d q; Rounding.Exact.nearest_def n d q; nearest_def n d q;
    let open Bigint in
    let _ : {u : unit | 2Z * (of_int q + 1Z) * of_int d = 2Z * of_int q * of_int d + 2Z * of_int d} = () in ())

(* {1 The fill}  [here], [before] and [after] are the values before the fill, [gone] when they are missing or do not exist. *)

let[@def] fill_says (again : int) (here : int) (before : int) (after : int) (v : int) =
  if here <> gone || again = 0 then v = here
  else if before = gone && after = gone then v = gone
  else if before = gone then v = after
  else if after = gone then v = before
  else (if before <= after then before <= v && v <= after else after <= v && v <= before) && (2 * v = before + after || 2 * v = before + after + 1)

type calm = {v : int | v = gone || (-1_000_000 <= v && v <= 1_000_000_000_000)}

let (near_says @ total) (here : calm) (before : calm) (after : calm) : {u : unit | fill_says 1 here before after (Water.near_values here before after)} =
  ghost_ (
    let v = Water.near_values here before after in
    Water.near_values_def here before after; fill_says_def 1 here before after v;
    if here = gone && before <> gone && after <> gone then begin
      let s = before + after in round_says s 2; nearest_def s 2 (round s 2) end
    else if here = gone && before <> gone then Water.one before (round before 1)
    else if here = gone && after <> gone then Water.one after (round after 1);
    ())

let (filled_says @ total) (f : (int -> int) @ total) (n : int) (k : {k : int | 0 <= k && k < n})
    (range : ((j : {j : int | 0 <= j && j < n}) -> {u : unit | f j = gone || (-1_000_000 <= f j && f j <= 1_000_000_000_000)}) @ total) :
    {u : unit | fill_says 1 (f k) (if k = 0 then gone else f (k - 1)) (if k = n - 1 then gone else f (k + 1)) (filled f n k)} =
  ghost_ (Water.filled_is f n k; range k; if 0 < k then range (k - 1); if k < n - 1 then range (k + 1);
    near_says (f k) (if k = 0 then gone else f (k - 1)) (if k = n - 1 then gone else f (k + 1)))

(* One fill never reaches further than one month: what is more than one place away has no part in the value. *)
let (one_month @ total) (f : (int -> int) @ total) (g : (int -> int) @ total) (n : int)
    (k : {k : int | f k = g k && (k <= 0 || f (k - 1) = g (k - 1)) && (n - 1 <= k || f (k + 1) = g (k + 1))}) : {u : unit | filled f n k = filled g n k} =
  ghost_ (Water.filled_is f n k; Water.filled_is g n k)

(* And between two missing months a missing one stays so. *)
let (stays_gone @ total) (f : (int -> int) @ total) (n : int)
    (k : {k : int | f k = gone && (k <= 0 || f (k - 1) = gone) && (n - 1 <= k || f (k + 1) = gone)}) : {u : unit | filled f n k = gone} =
  ghost_ (filled_def f n k)

(* {1 Moisture and dryness} *)

type good_year = Water.good_year

(* The month has both rates, and PET is not 0. *)
let[@def] both (y : year) (k : int) = item y.aet k <> gone && item y.pet k <> gone && item y.pet k <> 0

(* [m] is the MAI and [r] the RWDI. A month without a value of its own takes it from the months next to
   it that have one, and these are the numbers of the answer itself. *)
let[@def] mai_says (again : int) (y : year) (k : int) (m : row) =
  if both y k then nearest (1_000_000 * item y.aet k) (item y.pet k) (item m k)
  else fill_says again gone (if 0 < k && both y (k - 1) then item m (k - 1) else gone) (if k < 11 && both y (k + 1) then item m (k + 1) else gone) (item m k)

let[@def] rwdi_says (m : int) (r : int) =
  if m = gone then r = gone else if m <= 1_000_000 then m + r = 1_000_000 && 0 <= r && r <= 1_000_000 else r = 0

let (mai_own @ total) (again : int) (y : good_year) (k : month) :
    {u : unit | (if both y k then (mai_before y) k = round (1_000_000 * item y.aet k) (item y.pet k) && ((mai again) y) k = (mai_before y) k && (mai_before y) k <> gone
        && 0 < item y.pet k && item y.pet k <= 100_000 && 0 <= item y.aet k && item y.aet k <= 100_000
      else (mai_before y) k = gone) && ((mai_before y) k = gone || (0 <= (mai_before y) k && (mai_before y) k <= 100_000_000_000))} =
  ghost_ (year_good_def y; both_def y k; mai_before_def y k; mai_def again y k; filled_def (mai_before y) 12 k;
    Water.good_at 12 0 100_000 y.aet k; Water.good_at 12 0 100_000 y.pet k; if both y k then begin let _ = Water.rounded (1_000_000 * item y.aet k) (item y.pet k) in () end; ())

let (mai_law @ total) (again : {a : int | a = 0 || a = 1}) (y : good_year) (m : {m : row | row_of ((mai again) y) m}) (k : month) : {u : unit | mai_says again y k m} =
  ghost_ (mai_says_def again y k m; mai_own again y k; Water.row_at ((mai again) y) m k; mai_def again y k;
    if 0 < k then begin mai_own again y (k - 1); Water.row_at ((mai again) y) m (k - 1) end;
    if k < 11 then begin mai_own again y (k + 1); Water.row_at ((mai again) y) m (k + 1) end;
    if both y k then round_says (1_000_000 * item y.aet k) (item y.pet k)
    else begin
      let b = if 0 < k && both y (k - 1) then item m (k - 1) else gone in
      let a = if k < 11 && both y (k + 1) then item m (k + 1) else gone in
      fill_says_def again gone b a (item m k); fill_says_def 1 gone b a (item m k);
      if again = 1 then filled_says (mai_before y) 12 k (fun j -> mai_own again y j) else ()
    end)

let (rwdi_law @ total) (again : int) (y : good_year) (m : {m : row | row_of ((mai again) y) m}) (r : {r : row | row_of ((rwdi again) y) r}) (k : month) :
    {u : unit | rwdi_says (item m k) (item r k)} =
  ghost_ (rwdi_says_def (item m k) (item r k); rwdi_def again y k; Water.row_at ((mai again) y) m k; Water.row_at ((rwdi again) y) r k; Water.mai_range again y k)

(* {1 The table of the classes}  By columns, where rule_2.md has it by lines. A class that is not among
   them has the numbers of grassland, 10. *)

let[@def] col_e (c : int) =
  match c with 1 -> 962 | 2 -> 1268 | 3 -> 1086 | 4 -> 1165 | 5 -> 1051 | 6 -> 1281 | 7 -> 841 | 8 -> 1239 | 9 -> 1206 | 12 -> 1044 | 14 -> 1044 | _ -> 860
let[@def] col_cold (c : int) = match c with 4 -> -600 | 5 -> -700 | _ -> -800
let[@def] col_mild (c : int) =
  match c with 1 -> 831 | 2 -> 909 | 3 -> 1044 | 4 -> 994 | 5 -> 950 | 6 -> 861 | 7 -> 880 | 8 -> 1139 | 9 -> 1139 | _ -> 1202
let[@def] col_damp (c : int) = match c with 2 -> 800 | _ -> 650
let[@def] col_dry (c : int) =
  match c with 1 -> 4600 | 2 -> 3100 | 3 -> 2300 | 4 -> 1650 | 5 -> 2400 | 6 -> 4700 | 7 -> 4800 | 8 -> 3200 | 9 -> 3100 | 12 -> 4300 | 14 -> 4300 | _ -> 5300

let (table_says @ total) (c : int) :
    {u : unit | let p = of_class c in p.e = col_e c && p.tlow = col_cold c && p.thigh = col_mild c && p.vlow = col_damp c && p.vhigh = col_dry c} =
  of_class_def c; col_e_def c; col_cold_def c; col_mild_def c; col_damp_def c; col_dry_def c

let[@def] no_class (plain : int) (c : int) = c = gone || (plain <> 0 && (c < 1 || c = 11 || c = 13 || 14 < c))

(* {1 The growth of the 14 months} *)

(* The NDVI of place [j], or the mean of the two next to it. *)
let[@def] green (y : year) (j : int) =
  let here = item y.ndvi j in
  let before = if j = 0 then gone else item y.ndvi (j - 1) in
  let after = if j = 13 then gone else item y.ndvi (j + 1) in
  if here <> gone then here else if before = gone then after else if after = gone then before
  else let s = before + after + 1 in Int.Refined.div (if s < 0 then s - 1 else s) 2

let[@def] month_missing (plain : int) (y : year) (j : int) =
  green y j = gone || item y.sun j = gone || item y.warm j = gone || item y.cold j = gone || item y.damp j = gone || item y.press j = gone
  || no_class plain y.kind

(* [Air.close] is what lean/Results.lean shows to be the G of the rule within 1, for these arguments in this order:
   sun ndvi warm cold damp press e tlow thigh vlow vhigh. edges.ml has weathers that differ in one of them alone. *)
let[@def] growth_says (plain : int) (y : year) (j : int) (g : int) =
  if month_missing plain y j then g = gone
  else
    0 <= g && g <= 99_610_560
    && (let n = Bigint.of_int in
      Air.close (n (item y.sun j)) (n (green y j)) (n (item y.warm j)) (n (item y.cold j)) (n (item y.damp j)) (n (item y.press j))
        (n (col_e y.kind)) (n (col_cold y.kind)) (n (col_mild y.kind)) (n (col_damp y.kind)) (n (col_dry y.kind)) (n g))
    && (0 < item y.sun j || g = 0) && (135_483 < green y j || g = 0) && (273_150 + 10 * col_cold y.kind < item y.cold j || g = 0)

let (green_law @ total) (y : good_year) (j : Water.place14) : {u : unit | green y j = greenness y j && (green y j = gone || (-1_000_000 <= green y j && green y j <= 1_000_000))} =
  ghost_ (green_def y j; greenness_def y j; year_good_def y;
    let at (j : Water.place14) : {u : unit | item y.ndvi j = gone || (-1_000_000 <= item y.ndvi j && item y.ndvi j <= 1_000_000)} = Water.good_at 14 (-1_000_000) 1_000_000 y.ndvi j in
    at j; if 0 < j then at (j - 1); if j < 13 then at (j + 1);
    let here = item y.ndvi j in let before = if j = 0 then gone else item y.ndvi (j - 1) in let after = if j = 13 then gone else item y.ndvi (j + 1) in
    filled_says (item y.ndvi) 14 j (fun k -> at k);
    fill_says_def 1 here before after (filled (item y.ndvi) 14 j))

module Zero = struct
  open Bigint
  let (one @ total) (a : t) (b : t) (c : t) (d : t) (x : {x : t | x = a * b * c * d && (a = 0Z || b = 0Z || c = 0Z)}) : {u : unit | x = 0Z} =
    ghost_ (let _ : {u : unit | a * b = 0Z || c = 0Z} = () in let _ : {u : unit | a * b * c = 0Z} = () in ())
end

(* No light, no leaf or a cold night: no growth. *)
let (no_growth @ total) (sun : int) (n : int) (warm : int) (cold : int) (d : int) (p : int) (c : {c : Light.land_class | Light.sane c})
    (g : {g : int | Light.is_close sun n warm cold d p c g && -1_000_000 <= n && n <= 1_000_000 && 0 <= cold && cold <= 1_000_000
      && (sun <= 0 || n <= 135_483 || cold <= 273_150 + 10 * c.tlow)}) : {u : unit | g = 0} =
  ghost_ (
    let w (v : int) : {u : unit | Vapour.whole v = Bigint.of_int v} = Vapour.whole_def v in
    w sun; w n; w warm; w cold; w d; w p; w c.e; w c.tlow; w c.thigh; w c.vlow; w c.vhigh; w g; Light.sane_def c;
    let i = Bigint.of_int in
    let es = Bigint.add (Air.saturation (i warm)) 2Z in
    Light.is_close_def sun n warm cold d p c g;
    Air.close_def (i sun) (i n) (i warm) (i cold) (i d) (i p) (i c.e) (i c.tlow) (i c.thigh) (i c.vlow) (i c.vhigh) (i g);
    Air.above_def es (i sun) (i n) (i cold) (i d) (i p) (i c.e) (i c.tlow) (i c.thigh) (i c.vlow) (i c.vhigh);
    Air.light_def (i sun) (i c.e); Air.leaf_def (i n); Air.mild_def (i cold) (i c.tlow) (i c.thigh);
    let l = Bigint.sub (Bigint.mul 31Z (i n)) 4_200_000Z in Air.clamp_def l 25_000_000Z;
    let m = Bigint.sub (Bigint.sub (i cold) 273_150Z) (Bigint.mul 10Z (i c.tlow)) in let top = Bigint.mul 10Z (Bigint.sub (i c.thigh) (i c.tlow)) in Air.clamp_def m top;
    Zero.one (Air.light (i sun) (i c.e)) (Air.leaf (i n)) (Air.mild (i cold) (i c.tlow) (i c.thigh)) (Air.damp_air es (i d) (i p) (i c.vlow) (i c.vhigh))
      (Air.above es (i sun) (i n) (i cold) (i d) (i p) (i c.e) (i c.tlow) (i c.thigh) (i c.vlow) (i c.vhigh)))

let (growth_law @ total) (plain : {p : int | p = 0 || p = 1}) (y : good_year) (g : {g : row | are_growths plain y g 14}) (j : Water.place14) : {u : unit | growth_says plain y j (item g j)} =
  ghost_ (
    let v = item g j in
    growth_says_def plain y j v; month_missing_def plain y j; no_class_def plain y.kind; green_law y j; Water.growth_at plain y g 14 j;
    is_growth_def plain y j v; has_growth_def plain y j; has_parameters_def plain y.kind; with_plants_def y.kind; year_good_def y;
    Water.good_at 14 180_000 340_000 y.cold j;
    table_says y.kind; Water.class_sane y.kind;
    let c = of_class y.kind in
    let n (v : int) : {u : unit | Vapour.whole v = Bigint.of_int v} = Vapour.whole_def v in
    n (item y.sun j); n (green y j); n (item y.warm j); n (item y.cold j); n (item y.damp j); n (item y.press j);
    n c.e; n c.tlow; n c.thigh; n c.vlow; n c.vhigh; n v;
    Light.is_close_def (item y.sun j) (greenness y j) (item y.warm j) (item y.cold j) (item y.damp j) (item y.press j) c v;
    if month_missing plain y j then ()
    else if item y.sun j <= 0 || green y j <= 135_483 || item y.cold j <= 273_150 + 10 * c.tlow then
      no_growth (item y.sun j) (greenness y j) (item y.warm j) (item y.cold j) (item y.damp j) (item y.press j) c v;
    ())

(* {1 GPP and WUE} *)

let[@def] gpp_says (again : int) (g : row) (p : row) (k : int) =
  fill_says again (item g (k + 1)) (item g k) (if k = 11 then item g 13 else item g (k + 2)) (item p k)

let (gpp_law @ total) (plain : int) (again : {a : int | a = 0 || a = 1}) (y : year) (g : {g : row | Iarray.length g = 14 && are_growths plain y g 14}) (p : {p : row | row_of ((gpp again) g) p}) (k : month) :
    {u : unit | gpp_says again g p k && (item p k = gone || (0 <= item p k && item p k <= 99_610_560))} =
  ghost_ (gpp_says_def again g p k; Water.row_at ((gpp again) g) p k; gpp_def again g k; Water.gpp_range plain y again g k;
    fill_says_def again (item g (k + 1)) (item g k) (item g (k + 2)) (item p k); fill_says_def 1 (item g (k + 1)) (item g k) (item g (k + 2)) (item p k);
    if again = 1 then filled_says (item g) 14 (k + 1) (fun j -> Water.growth_at plain y g 14 j) else ())

(* The month has a GPP and an AET above 0. *)
let[@def] watered (y : year) (p : row) (k : int) = item p k <> gone && item y.aet k <> gone && item y.aet k <> 0

let[@def] wue_says (again : int) (y : year) (p : row) (w : row) (k : int) =
  if watered y p k then nearest (1000 * item p k) (item y.aet k) (item w k)
  else fill_says again gone (if 0 < k && watered y p (k - 1) then item w (k - 1) else gone) (if k < 11 && watered y p (k + 1) then item w (k + 1) else gone) (item w k)

let (wue_law @ total) (plain : int) (again : {a : int | a = 0 || a = 1}) (y : good_year) (g : {g : row | Iarray.length g = 14 && are_growths plain y g 14}) (p : {p : row | row_of ((gpp again) g) p})
    (w : {w : row | row_of (((wue again) y) g) w}) (k : month) : {u : unit | wue_says again y p w k} =
  ghost_ (
    let f = ((wue_before again) y) g in
    let own (k : month) : {u : unit | (if watered y p k then f k = round (1000 * item p k) (item y.aet k) && (((wue again) y) g) k = f k && f k <> gone
          && 0 < item y.aet k && item y.aet k <= 100_000 else f k = gone) && (f k = gone || (0 <= f k && f k <= 100_000_000_000))} =
      year_good_def y; watered_def y p k; wue_before_def again y g k; wue_def again y g k; filled_def f 12 k; Water.good_at 12 0 100_000 y.aet k;
      Water.row_at ((gpp again) g) p k; Water.gpp_range plain y again g k;
      if watered y p k then begin let _ = Water.rounded (1000 * item p k) (item y.aet k) in () end; () in
    wue_says_def again y p w k; own k; Water.row_at (((wue again) y) g) w k; wue_def again y g k;
    if 0 < k then begin own (k - 1); Water.row_at (((wue again) y) g) w (k - 1) end;
    if k < 11 then begin own (k + 1); Water.row_at (((wue again) y) g) w (k + 1) end;
    if watered y p k then round_says (1000 * item p k) (item y.aet k)
    else begin
      let b = if 0 < k && watered y p (k - 1) then item w (k - 1) else gone in
      let a = if k < 11 && watered y p (k + 1) then item w (k + 1) else gone in
      fill_says_def again gone b a (item w k); fill_says_def 1 gone b a (item w k);
      if again = 1 then filled_says f 12 k (fun j -> own j) else ()
    end)

let (wue_range @ total) (plain : int) (again : int) (y : good_year) (g : {g : row | Iarray.length g = 14 && are_growths plain y g 14}) (p : {p : row | row_of ((gpp again) g) p}) (k : month) :
    {u : unit | (((wue again) y) g) k = gone || (0 <= (((wue again) y) g) k && (((wue again) y) g) k <= 100_000_000_000)} =
  ghost_ (
    let f = ((wue_before again) y) g in
    let own (k : month) : {v : int | v = f k && (v = gone || (0 <= v && v <= 100_000_000_000))} =
      year_good_def y; wue_before_def again y g k; Water.good_at 12 0 100_000 y.aet k; Water.gpp_range plain y again g k;
      let v = ((gpp again) g) k in let e = item y.aet k in
      if v = gone || e = gone || e = 0 then gone else Water.rounded (1000 * v) e in
    wue_def again y g k; Water.filled_is f 12 k;
    let _ = Water.near_values_of 0 100_000_000_000 (own k) (if 0 < k then own (k - 1) else gone) (if k < 11 then own (k + 1) else gone) in ())

(* {1 Annual figures}  All twelve months written out. *)

let[@def] one (v : int) = if v = gone then 0 else 1
let[@def] amount (v : int) = if v = gone then 0 else v
let[@def] how_many (a : row) =
  one (item a 0) + one (item a 1) + one (item a 2) + one (item a 3) + one (item a 4) + one (item a 5)
  + one (item a 6) + one (item a 7) + one (item a 8) + one (item a 9) + one (item a 10) + one (item a 11)
let[@def] in_all (a : row) =
  amount (item a 0) + amount (item a 1) + amount (item a 2) + amount (item a 3) + amount (item a 4) + amount (item a 5)
  + amount (item a 6) + amount (item a 7) + amount (item a 8) + amount (item a 9) + amount (item a 10) + amount (item a 11)

let[@def] mean_says (least : int) (a : row) (q : int) = if how_many a < least || how_many a = 0 then q = gone else nearest (in_all a) (how_many a) q

(* The year [year] + 1 has the February. *)
let[@def] long_february (year : int) =
  let r = Int.Refined.rem (year + 1) 400 in
  r = 0 || (Int.Refined.rem r 4 = 0 && r <> 100 && r <> 200 && r <> 300)

let[@def] total_says (year : int) (months : int) (a : row) (t : int) =
  if how_many a = 12 then
    t = 31 * (item a 0 + item a 1 + item a 3 + item a 5 + item a 6 + item a 8 + item a 10) + 30 * (item a 2 + item a 4 + item a 9 + item a 11)
      + (if long_february year then 29 * item a 7 else 28 * item a 7)
  else if how_many a < months then t = gone else nearest (365 * in_all a) (how_many a) t

type cells = {a : row | Iarray.length a = 12}

let (counts_law @ total) (a : cells) (high : {h : int | 0 <= h && h <= 1_000_000_000_000})
    (range : ((k : month) -> {u : unit | item a k = gone || (0 <= item a k && item a k <= high)}) @ total) :
    {u : unit | Means.count (a_value ()) a 0 12 = how_many a && Means.sum (a_value ()) a 0 12 = in_all a && 0 <= how_many a && how_many a <= 12 && 0 <= in_all a && in_all a <= 12 * high} =
  ghost_ (a_value_def (); let r = a_value () in how_many_def a; in_all_def a;
    let s (k : month) : {u : unit | Means.count r a 0 (k + 1) = Means.count r a 0 k + one (item a k) && Means.sum r a 0 (k + 1) = Means.sum r a 0 k + amount (item a k)
        && 0 <= one (item a k) && one (item a k) <= 1 && 0 <= amount (item a k) && amount (item a k) <= high} =
      Means.count_def r a 0 (k + 1); Means.sum_def r a 0 (k + 1); known_def r a k; present_def r (item a k); range k; one_def (item a k); amount_def (item a k) in
    Means.count_def r a 0 0; Means.sum_def r a 0 0;
    s 0; s 1; s 2; s 3; s 4; s 5; s 6; s 7; s 8; s 9; s 10; s 11)

let (mean_law @ total) (least : int) (a : cells) (q : {q : int | is_annual_mean least a q})
    (range : ((k : month) -> {u : unit | item a k = gone || (0 <= item a k && item a k <= 100_000_000_000)}) @ total) : {u : unit | mean_says least a q} =
  ghost_ (counts_law a 100_000_000_000 (fun k -> range k); is_annual_mean_def least a q; mean_says_def least a q; let r = a_value () in
    Means.is_mean_def Rounding.Nearest r a 0 12 least gone q;
    let n = how_many a in let s = in_all a in
    if n < least || n = 0 then () else begin
      Rounding.rounds_def Rounding.Nearest s n q; Rounding.Exact.nearest_def s n q; nearest_def s n q end)

let (february @ total) (year : {y : int | 0 <= y && y <= 10_000}) : {u : unit | leap (year + 1) = long_february year} =
  ghost_ (let y = year + 1 in
    leap_def y; long_february_def year;
    let n = Int.Refined.div y 400 in let r = Int.Refined.rem y 400 in
    let c = Int.Refined.div r 100 in let d = Int.Refined.rem r 100 in
    let _ : {u : unit | y = 400 * n + 100 * c + d && 0 <= c && c <= 3 && 0 <= d && d < 100} = () in
    let y100 = Int.Refined.rem y 100 in let y4 = Int.Refined.rem y 4 in let r4 = Int.Refined.rem r 4 in let d4 = Int.Refined.rem d 4 in
    let _ : {u : unit | y100 = d} = () in
    let _ : {u : unit | y4 = d4 && r4 = d4} = () in
    ())

(* All twelve are there when they count to twelve. *)
let (all_there @ total) (a : {a : row | how_many a = 12}) (k : month) : {u : unit | item a k <> gone} =
  ghost_ (how_many_def a;
    let o (k : int) : {u : unit | 0 <= one (item a k) && one (item a k) <= 1 && (item a k <> gone || one (item a k) = 0)} = one_def (item a k) in
    o 0; o 1; o 2; o 3; o 4; o 5; o 6; o 7; o 8; o 9; o 10; o 11)

(* One more month of the sum. *)
let[@def] month_days (year : int) (k : int) (m : int) =
  if k = 2 || k = 4 || k = 9 || k = 11 then 30 * m else if k = 7 then (if long_february year then 29 * m else 28 * m) else 31 * m

type full = {a : row | row_good 12 0 100_000 a && how_many a = 12}

let (next_month @ total) (year : {y : int | 0 <= y && y <= 10_000}) (a : full) (k : month) (s : {s : int | s = sum_of_days year a k && 0 <= s && s <= 3_100_000 * k}) :
    {u : unit | sum_of_days year a (k + 1) = s + month_days year k (item a k) && 0 <= item a k && item a k <= 100_000 && 0 <= month_days year k (item a k) && month_days year k (item a k) <= 3_100_000} =
  ghost_ (sum_of_days_def year a (k + 1); february year; days_def year k; over_days_def (item a k) (days year k); month_days_def year k (item a k);
    all_there a k; Water.good_at 12 0 100_000 a k)

let (twelve_months @ total) (year : {y : int | 0 <= y && y <= 10_000}) (a : full) :
    {u : unit | sum_of_days year a 12 = 31 * (item a 0 + item a 1 + item a 3 + item a 5 + item a 6 + item a 8 + item a 10) + 30 * (item a 2 + item a 4 + item a 9 + item a 11)
      + (if long_february year then 29 * item a 7 else 28 * item a 7)} =
  ghost_ (sum_of_days_def year a 0;
    let step (k : month) (s : {s : int | s = sum_of_days year a k && 0 <= s && s <= 3_100_000 * k}) :
        {r : int | r = sum_of_days year a (k + 1) && 0 <= item a k && item a k <= 100_000 && r <= 3_100_000 * (k + 1)
          && r = s + (if k = 2 || k = 4 || k = 9 || k = 11 then 30 * item a k else if k = 7 then (if long_february year then 29 * item a k else 28 * item a k) else 31 * item a k)} =
      next_month year a k s; month_days_def year k (item a k); s + month_days year k (item a k) in
    let s = step 0 0 in let s = step 1 s in let s = step 2 s in let s = step 3 s in let s = step 4 s in let s = step 5 s in
    let s = step 6 s in let s = step 7 s in let s = step 8 s in let s = step 9 s in let s = step 10 s in let _ = step 11 s in ())

let (total_law @ total) (year : {y : int | 0 <= y && y <= 10_000}) (months : {m : int | 1 <= m}) (a : {a : row | row_good 12 0 100_000 a}) : {u : unit | total_says year months a (annual_total year months a)} =
  ghost_ (row_good_def 12 0 100_000 a;
    let at (k : month) : {u : unit | item a k = gone || (0 <= item a k && item a k <= 100_000)} = Water.good_at 12 0 100_000 a k in
    counts_law a 100_000 (fun k -> at k);
    total_says_def year months a (annual_total year months a); annual_total_def year months a;
    let n = how_many a in
    if n = 12 then begin
      twelve_months year a
    end else if n < months then () else round_says (365 * in_all a) n)
