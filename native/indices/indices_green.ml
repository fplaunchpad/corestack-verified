(* The code for VCI. Results are proved equal to the definitions in [Indices_spec]. *)
open Values
open Rounding
open Indices_spec

let[@inline] (get2 @ total) (m : images) (i : int) (p : int) : {v : int | v = read m i p} =
  ghost_ (read_def m i p);
  if 0 <= i && i < Iarray.length m then begin
    let row = Iarray.Refined.get m i in
    if 0 <= p && p < Iarray.length row then get row p else -1_000_000
  end else -1_000_000

let[@inline] (max_of @ total) (a : int) (b : int) : {m : int | m = larger a b} =
  ghost_ (larger_def a b); if a < b then b else a
let[@inline] (min_of @ total) (a : int) (b : int) : {m : int | m = smaller a b} =
  ghost_ (smaller_def a b); if a < b then a else b

let (leap @ total) (year : int) : {l : int | l = leap_day year && 0 <= l && l <= 1} =
  ghost_ (leap_day_def year);
  if Int.Refined.rem year 4 = 0 && (Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)
  then 1 else 0

let (start @ total) (l : {l : int | 0 <= l && l <= 1}) (w : {w : int | 1 <= w && w <= 53}) :
    {d : int | d = week_start l w && 1 <= d && d <= 367} =
  ghost_ (week_start_def l w);
  if w <= 9 then 7 * (w - 1) + 1 else if w <= 52 then 64 + l + 7 * (w - 10) else 366 + l

(* {1 Reflectance} *)

let (index_of @ total) (n : int) (b : int) : {q : int | is_index n b q} =
  ghost_ (reflectance_def n; reflectance_def b);
  if 0 <= n && n <= 16_000 && 0 <= b && b <= 16_000 && 0 < n + b then begin
    let q = divide Nearest (10_000 * (n - b)) (n + b) in
    ghost_ (is_index_def n b q); q
  end else begin ghost_ (is_index_def n b (-1_000_000)); (-1_000_000) end

let (is_clear @ total) (q : int) : {b : bool | b = clear_state q} =
  ghost_ (clear_state_def q);
  if 0 <= q && q < 65_535 then
    (Int.Refined.rem q 4 = 0 || Int.Refined.rem q 4 = 3)
    && Int.Refined.rem (Int.Refined.div q 4) 2 = 0
    && Int.Refined.rem (Int.Refined.div q 1024) 2 = 0
  else false

(* {1 The value of a year} *)

type season_view = {r : view | 0 <= r.season && r.season <= 200 && 19 <= r.window && r.window <= 40 && 1 <= r.least}

let (green_of @ total) (x : images) (i : int) (p : int) :
    {v : int | v = green x i p && (v = -1_000_000 || (-10_000 <= v && v <= 10_000))} =
  ghost_ (green_def x i p);
  let v = get2 x i p in
  if -10_000 <= v && v <= 10_000 then v else -1_000_000

(* The first composite that has a day in the window. *)
type start_of = #{ l : int; day : int; stop : int; at : int }

let (window_of @ total) (r : season_view) (j : int) :
    {t : start_of | t.#l = leap_day (r.first + j) && t.#day = week_start t.#l r.window
      && t.#stop = week_start t.#l (r.window + 4) && 15 <= t.#at && t.#at <= 34
      && 8 * t.#at + 1 <= t.#day && t.#day < 8 * t.#at + 9 && t.#stop = t.#day + 28} =
  let l = leap (r.first + j) in
  let day = start l r.window in
  let stop = start l (r.window + 4) in
  ghost_ (week_start_def l r.window; week_start_def l (r.window + 4));
  #{ l; day; stop; at = Int.Refined.div (day - 1) 8 }

(* Composites before the window, and after it, add nothing. *)
let (outside @ total) (r : season_view) (only_clear : bool) (j : int) (p : int)
    (t : {t : start_of | t.#l = leap_day (r.first + j) && t.#day = week_start t.#l r.window
      && t.#stop = week_start t.#l (r.window + 4)})
    (k : {k : int | 8 * k + 9 <= t.#day || t.#stop <= 8 * k + 1}) :
    {u : unit | not (used r only_clear j k p)} =
  used_def r only_clear j k p; overlap_def t.#l r.window k;
  larger_def (8 * k + 1) (week_start t.#l r.window); smaller_def (8 * k + 9) (week_start t.#l (r.window + 4))

let rec (before @ total) (r : season_view) (x : images) (only_clear : bool) (j : int) (p : int)
    (t : {t : start_of | t.#l = leap_day (r.first + j) && t.#day = week_start t.#l r.window
      && t.#stop = week_start t.#l (r.window + 4)})
    (k : {k : int | 15 <= k && k <= 38 && 8 * k + 1 <= t.#day}) :
    {u : unit | highest r x only_clear j p k = -1_000_000} =
  highest_def r x only_clear j p k;
  if k = 15 then () else begin
    before r x only_clear j p t (k - 1); outside r only_clear j p t (k - 1); larger_def (-1_000_000) (-1_000_000)
  end
[@@decreases let k : int = k in k]

let rec (at_least_none @ total) (r : season_view) (x : images) (only_clear : bool) (j : int) (p : int)
    (k : {k : int | 15 <= k && k <= 38}) : {u : unit | (-1_000_000) <= highest r x only_clear j p k} =
  highest_def r x only_clear j p k;
  if k = 15 then () else begin
    at_least_none r x only_clear j p (k - 1);
    let v = if used r only_clear j (k - 1) p then green x (place j (k - 1)) p else -1_000_000 in
    larger_def (highest r x only_clear j p (k - 1)) v
  end
[@@decreases let k : int = k in k]

let rec (after @ total) (r : season_view) (x : images) (only_clear : bool) (j : int) (p : int)
    (t : {t : start_of | t.#l = leap_day (r.first + j) && t.#day = week_start t.#l r.window
      && t.#stop = week_start t.#l (r.window + 4)})
    (m : {m : int | 15 <= m && m <= 38 && t.#stop <= 8 * m + 1}) (k : {k : int | m <= k && k <= 38}) :
    {u : unit | (-1_000_000) <= highest r x only_clear j p m && highest r x only_clear j p k = highest r x only_clear j p m} =
  at_least_none r x only_clear j p m;
  if k = m then () else begin
    highest_def r x only_clear j p k;
    after r x only_clear j p t m (k - 1); outside r only_clear j p t (k - 1);
    larger_def (highest r x only_clear j p (k - 1)) (-1_000_000)
  end
[@@decreases let k : int = k in let m : int = m in k - m]

let (keep @ total) (a : {a : int | (-1_000_000) <= a}) : {u : unit | larger a (-1_000_000) = a} = larger_def a (-1_000_000)

type value = #{ clear : int; any : int }

let rec (scan @ total) (r : season_view) (x : images) (j : int) (p : int)
    (t : {t : start_of | t.#l = leap_day (r.first + j) && t.#day = week_start t.#l r.window
      && t.#stop = week_start t.#l (r.window + 4)})
    (k : {k : int | 15 <= k && k <= 38})
    (clear : {c : int | c = highest r x true j p k && (c = -1_000_000 || (-10_000 <= c && c <= 10_000))})
    (any : {c : int | c = highest r x false j p k && (c = -1_000_000 || (-10_000 <= c && c <= 10_000))}) :
    {v : value | v.#clear = highest r x true j p 38 && v.#any = highest r x false j p 38
      && (v.#clear = -1_000_000 || (-10_000 <= v.#clear && v.#clear <= 10_000))
      && (v.#any = -1_000_000 || (-10_000 <= v.#any && v.#any <= 10_000))} =
  if k = 38 then #{ clear; any }
  else if t.#stop <= 8 * k + 1 then begin
    ghost_ (after r x true j p t k 38; after r x false j p t k 38);
    #{ clear; any }
  end else begin
    ghost_ (highest_def r x true j p (k + 1); highest_def r x false j p (k + 1);
            used_def r true j k p; used_def r false j k p; overlap_def t.#l r.window k; place_def j k;
            larger_def (8 * k + 1) t.#day; smaller_def (8 * k + 9) t.#stop);
    let a = max_of (8 * k + 1) t.#day in
    let b = min_of (8 * k + 9) t.#stop in
    if b - a >= 4 then begin
      let i = 23 * j + (k - 15) in
      let v = green_of x i p in
      let c = get2 r.clear i p in
      let w = if c = 1 then v else -1_000_000 in
      ghost_ (larger_def clear w; larger_def any v);
      scan r x j p t (k + 1) (max_of clear w) (max_of any v)
    end else begin
      ghost_ (keep clear; keep any);
      scan r x j p t (k + 1) clear any
    end
  end
[@@decreases let k : int = k in 38 - k]

let[@def] fine (v : int) = v = -1_000_000 || (-10_000 <= v && v <= 10_000)

let (values @ total) (r : season_view) (x : images) (j : int) (p : int) :
    {v : value | v.#clear = highest r x true j p 38 && v.#any = highest r x false j p 38
      && fine v.#clear && fine v.#any} =
  let t = window_of r j in
  ghost_ (before r x true j p t t.#at; before r x false j p t t.#at);
  let v = scan r x j p t t.#at (-1_000_000) (-1_000_000) in
  ghost_ (fine_def v.#clear; fine_def v.#any);
  v

(* {1 The range of the years} *)

type span = { least : int; most : int; n : int; last : int }

let[@def] good_span (r : view) (x : images) (p : int) (n : int) (s : span) =
  s.least = low r x p n && s.most = high r x p n && s.n = years r x p n
  && 0 <= s.n && s.n <= n
  && ((s.least = 1_000_000 && s.most = -1_000_000) || (-10_000 <= s.least && s.least <= s.most && s.most <= 10_000))

let rec (range_of @ total) (r : season_view) (x : images) (p : int) (n : {n : int | 0 <= n && n <= r.season})
    (s : {s : span | good_span r x p n s}) :
    {s : span | good_span r x p (r.season + 1) s && s.last = best r x r.season p && fine s.last} =
  let v = values r x n p in
  let c = v.#clear in
  let b = if c <> -1_000_000 then c else v.#any in
  ghost_ (best_def r x n p; counts_def r x n p; good_span_def r x p n s;
          low_def r x p (n + 1); high_def r x p (n + 1); years_def r x p (n + 1);
          fine_def c; fine_def v.#any; fine_def b);
  let counted = b <> -1_000_000 && (r.cloudy_years || c <> -1_000_000) in
  let least = min_of s.least (if counted then b else 1_000_000) in
  let most = max_of s.most (if counted then b else -1_000_000) in
  ghost_ (smaller_def s.least (if counted then b else 1_000_000); larger_def s.most (if counted then b else -1_000_000));
  let s : span = { least; most; n = (if counted then s.n + 1 else s.n); last = b } in
  ghost_ (good_span_def r x p (n + 1) s);
  if n = r.season then s else range_of r x p (n + 1) s
[@@decreases let n : int = n in r.season - n]

let (condition_of @ total) (r : season_view) (x : images) (p : int) :
    {f : fraction | f === condition r x p && 0 <= f.top && f.top <= f.bottom && f.bottom <= 20_000} =
  let s0 : span = { least = 1_000_000; most = -1_000_000; n = 0; last = -1_000_000 } in
  ghost_ (low_def r x p 0; high_def r x p 0; years_def r x p 0; good_span_def r x p 0 s0);
  let s = range_of r x p 0 s0 in
  ghost_ (good_span_def r x p (r.season + 1) s; fine_def s.last; condition_def r x p);
  if s.last <> -1_000_000 && r.least <= s.n && s.least < s.most then begin
    let b = s.most - s.least in
    let v = s.last - s.least in
    ghost_ (smaller_def b v; larger_def 0 (smaller b v));
    { top = max_of 0 (min_of b v); bottom = b }
  end
  else { top = 0; bottom = 0 }

(* {1 The mean over the pixels}  In units of 10^-13. The products are exact in [Whole]. *)

(* [q] is the whole number below 10^13 a / b. It is exact when nothing is left over. *)
type part = #{ q : int; exact : bool }

module Part = struct
  open Bigint
  let[@def] near (f : fraction) (q : int) (exact : bool) =
    of_int q * of_int f.bottom <= of_int 10_000_000_000_000 * of_int f.top
    && of_int 10_000_000_000_000 * of_int f.top < (of_int q + of_int 1) * of_int f.bottom
    && (if exact then of_int 10_000_000_000_000 * of_int f.top <= of_int q * of_int f.bottom
        else of_int q * of_int f.bottom < of_int 10_000_000_000_000 * of_int f.top)
end

type unit_fraction = {f : fraction | 0 <= f.top && f.top <= f.bottom && f.bottom <= 20_000}
type proper = {f : unit_fraction | 0 < f.bottom}

let (part_of @ total) (f : proper) :
    {t : part | Part.near f t.#q t.#exact && 0 <= t.#q && t.#q <= 10_000_000_000_000} =
  let n = 10_000_000_000_000 * f.top in
  let q = Int.Refined.div n f.bottom in
  let e = Int.Refined.rem n f.bottom = 0 in
  ghost_ (Part.near_def f q e);
  #{ q; exact = e }

(* Products of exact numbers keep their order. *)
module Order = struct
  open Bigint
  let (times @ total) (a : Bigint.t) (b : {b : Bigint.t | a <= b}) (c : {c : Bigint.t | 0Z <= c}) :
      {u : unit | a * c <= b * c} = ()
  let (strict @ total) (a : Bigint.t) (b : {b : Bigint.t | a < b}) (c : {c : Bigint.t | 0Z < c}) :
      {u : unit | a * c < b * c} = ()

  (* s x / c <= p <= s y / d gives x / c <= y / d *)
  let (cross @ total) (s : {s : Bigint.t | 0Z < s}) (x : Bigint.t) (y : Bigint.t) (c : {c : Bigint.t | 0Z < c})
      (d : {d : Bigint.t | 0Z < d}) (p : {p : Bigint.t | s * x <= p * c && p * d <= s * y}) :
      {u : unit | x * d <= y * c} =
    times (s * x) (p * c) d; times (p * d) (s * y) c

  let (cross_strict @ total) (s : {s : Bigint.t | 0Z < s}) (x : Bigint.t) (y : Bigint.t) (c : {c : Bigint.t | 0Z < c})
      (d : {d : Bigint.t | 0Z < d}) (p : {p : Bigint.t | s * x <= p * c && p * d < s * y}) :
      {u : unit | x * d < y * c} =
    times (s * x) (p * c) d; strict (p * d) (s * y) c
end

let big = Bigint.of_int

(* The condition with the smaller part is the lower one. *)
let (picks_first @ total) (a : proper) (b : proper) (q : int) (e : bool) (p : int)
    (g : {g : bool | Part.near a q e && Part.near b p g && (q < p || (q = p && e)) && 0 <= q && p <= 10_000_000_000_000}) :
    {u : unit | Whole.no_more a b} =
  Part.near_def a q e; Part.near_def b p g; Whole.no_more_def a b;
  if q < p then Order.times (Bigint.add (big q) 1Z) (big p) (big a.bottom) else ();
  Order.cross (big 10_000_000_000_000) (big a.top) (big b.top) (big a.bottom) (big b.bottom) (big p)

let (picks_second @ total) (a : proper) (b : proper) (q : int) (e : bool) (p : int)
    (g : {g : bool | Part.near a q e && Part.near b p g && (p < q || (q = p && g && not e)) && 0 <= p && q <= 10_000_000_000_000}) :
    {u : unit | not (Whole.no_more a b)} =
  Part.near_def a q e; Part.near_def b p g; Whole.no_more_def a b;
  if p < q then begin
    Order.times (Bigint.add (big p) 1Z) (big q) (big b.bottom);
    Order.strict (Bigint.mul (big 10_000_000_000_000) (big b.top)) (Bigint.mul (big q) (big b.bottom)) (big a.bottom);
    Order.times (Bigint.mul (big q) (big a.bottom)) (Bigint.mul (big 10_000_000_000_000) (big a.top)) (big b.bottom)
  end else
    Order.cross_strict (big 10_000_000_000_000) (big b.top) (big a.top) (big b.bottom) (big a.bottom) (big p)

let (condition_small @ total) (r : season_view) (ndvi : images) (ndwi : images) (p : int) :
    {u : unit | 0 <= (pixel r ndvi ndwi p).top && (pixel r ndvi ndwi p).top <= (pixel r ndvi ndwi p).bottom
      && (pixel r ndvi ndwi p).bottom <= 20_000} =
  let a = condition_of r ndvi p in
  let b = condition_of r ndwi p in
  pixel_def r ndvi ndwi p; lower_def a b

(* The condition of a pixel, as a part. A missing one has [there = false]. *)
type pixel_part = #{ there : bool; q : int; exact : bool }

let (pixel_of @ total) (r : season_view) (ndvi : images) (ndwi : images) (p : int) :
    {t : pixel_part | t.#there = (0 < (pixel r ndvi ndwi p).bottom) && 0 <= (pixel r ndvi ndwi p).top
      && 0 <= (pixel r ndvi ndwi p).bottom
      && (t.#there = false || (Part.near (pixel r ndvi ndwi p) t.#q t.#exact && 0 <= t.#q && t.#q <= 10_000_000_000_000))} =
  let a = condition_of r ndvi p in
  let b = condition_of r ndwi p in
  ghost_ (pixel_def r ndvi ndwi p; lower_def a b);
  if a.bottom = 0 then begin
    if b.bottom = 0 then #{ there = false; q = 0; exact = true }
    else let t = part_of b in #{ there = true; q = t.#q; exact = t.#exact }
  end else if b.bottom = 0 then let t = part_of a in #{ there = true; q = t.#q; exact = t.#exact }
  else begin
    let s = part_of a in
    let t = part_of b in
    if s.#q < t.#q || (s.#q = t.#q && s.#exact) then begin
      ghost_ (picks_first a b s.#q s.#exact t.#q t.#exact);
      #{ there = true; q = s.#q; exact = s.#exact }
    end else begin
      ghost_ (if t.#q < s.#q || t.#exact then picks_second a b s.#q s.#exact t.#q t.#exact else ();
              Part.near_def a s.#q s.#exact; Part.near_def b t.#q t.#exact);
      #{ there = true; q = t.#q; exact = t.#exact }
    end
  end

(* {2 The sum}  [q] is under the sum of the conditions, and [q + m] not, where [m] is the number
   of pixels with something left over. *)
type tally = { k : int; q : int; m : int }

module Bounds = struct
  open Bigint
  let[@def] hold (s : Whole.sum) (q : int) (m : int) =
    0Z < s.den && of_int q * s.den <= of_int 10_000_000_000_000 * s.num
    && of_int 10_000_000_000_000 * s.num <= (of_int q + of_int m) * s.den
    && (of_int m = 0Z || of_int 10_000_000_000_000 * s.num < (of_int q + of_int m) * s.den)
end

let (grow @ total) (s : Whole.sum) (q : {q : int | 0 <= q && q <= 1_000_000_000_000_000_000})
    (m : {m : int | 0 <= m && m <= 100_000 && Bounds.hold s q m}) (f : proper) (p : {p : int | 0 <= p && p <= 10_000_000_000_000})
    (e : {e : bool | Part.near f p e}) :
    {u : unit | Bounds.hold (Whole.add s f) (q + p) (if e then m else m + 1)} =
  let n = if e then m else m + 1 in
  Bounds.hold_def s q m; Part.near_def f p e; Whole.add_def s f; Bounds.hold_def (Whole.add s f) (q + p) n;
  let ten = big 10_000_000_000_000 in
  let b = big f.bottom in let a = big f.top in
  let left = Bigint.mul ten s.num in let part = Bigint.mul ten a in
  Order.strict 0Z s.den b;
  Order.times (Bigint.mul (big q) s.den) left b;
  Order.times (Bigint.mul (big p) b) part s.den;
  Order.times left (Bigint.mul (Bigint.add (big q) (big m)) s.den) b;
  if m = 0 then () else Order.strict left (Bigint.mul (Bigint.add (big q) (big m)) s.den) b;
  if e then Order.times part (Bigint.mul (big p) b) s.den
  else Order.strict part (Bigint.mul (Bigint.add (big p) 1Z) b) s.den

let[@def] fits_tally (r : view) (ndvi : images) (ndwi : images) (crop : int iarray) (n : int) (t : tally) =
  t.k = known_pixels r ndvi ndwi crop n && 0 <= t.m && t.m <= t.k && t.k <= n
  && 0 <= t.q && t.q <= 10_000_000_000_000 * t.k
  && Bounds.hold (total r ndvi ndwi crop n) t.q t.m

type cropland = {c : int iarray | Iarray.length c <= 100_000}

let rec (tally_of @ total) (r : season_view) (ndvi : images) (ndwi : images) (crop : cropland)
    (n : {n : int | 0 <= n && n <= Iarray.length crop}) (t : {t : tally | fits_tally r ndvi ndwi crop n t}) :
    {t : tally | fits_tally r ndvi ndwi crop (Iarray.length crop) t} =
  if n = Iarray.length crop then t
  else begin
    let p = get crop n in
    let x = pixel_of r ndvi ndwi p in
    ghost_ (fits_tally_def r ndvi ndwi crop n t; total_def r ndvi ndwi crop (n + 1);
            known_pixels_def r ndvi ndwi crop (n + 1));
    if x.#there then begin
      ghost_ (Part.near_def (pixel r ndvi ndwi p) x.#q x.#exact);
      let u : tally = { k = t.k + 1; q = t.q + x.#q; m = (if x.#exact then t.m else t.m + 1) } in
      ghost_ (
        let f = pixel r ndvi ndwi p in
        condition_small r ndvi ndwi p;
        grow (total r ndvi ndwi crop n) t.q t.m f x.#q x.#exact;
        fits_tally_def r ndvi ndwi crop (n + 1) u);
      tally_of r ndvi ndwi crop (n + 1) u
    end else begin
      ghost_ (fits_tally_def r ndvi ndwi crop (n + 1) t);
      tally_of r ndvi ndwi crop (n + 1) t
    end
  end
[@@decreases let n : int = n in Iarray.length crop - n]

(* [vci] is the VCI when [sure]. Else the true mean is within 10^-9 of the next whole number,
   from below, or at least that number: then the VCI is [vci] or [vci + 1]. *)
type answer = { vci : int; sure : bool }

let[@def] is_answer (r : view) (ndvi : images) (ndwi : images) (crop : int iarray) (a : answer) =
  if a.sure then is_vci r ndvi ndwi crop a.vci
  else
    let n : int = Iarray.length crop in
    let k : int = known_pixels r ndvi ndwi crop n in
    let s : Whole.sum = total r ndvi ndwi crop n in
    0 < k && 0 <= a.vci && (is_vci r ndvi ndwi crop (a.vci + 1)
      || (is_vci r ndvi ndwi crop a.vci && Whole.just_under s k (a.vci + 1)))

let (finish @ total) (s : Whole.sum) (q : {q : int | 0 <= q && q <= 1_000_000_000_000_000_000})
    (m : {m : int | 0 <= m && Bounds.hold s q m}) (k : {k : int | 0 < k && m <= k && k <= 100_000})
    (v : {v : int | 0 <= v && v <= 10_000})
    (rest : {r : int | 0 <= r && r < 1_000_000_000 * k
      && Bigint.of_int q = Bigint.add (Bigint.mul (Bigint.of_int v) (Bigint.of_int (1_000_000_000 * k))) (Bigint.of_int r)}) :
    {u : unit | if rest + (if m = 0 then 0 else m - 1) < 1_000_000_000 * k then Whole.is_mean s k v
      else (Whole.is_mean s k (v + 1) || (Whole.is_mean s k v && Whole.just_under s k (v + 1)))} =
  Bounds.hold_def s q m; Whole.is_mean_def s k v; Whole.is_mean_def s k (v + 1); Whole.just_under_def s k (v + 1);
  let d = big (1_000_000_000 * k) in
  let vd = Bigint.mul (big v) d in
  Order.times vd (big q) s.den;
  Order.times (big q) (Bigint.add vd d) s.den;
  if rest + (if m = 0 then 0 else m - 1) < 1_000_000_000 * k then begin
    if m = 0 then Order.strict (big q) (Bigint.add vd d) s.den
    else Order.times (Bigint.add (big q) (big m)) (Bigint.add vd d) s.den
  end else begin
    Order.times (Bigint.add (big q) (big m)) (Bigint.add (Bigint.add vd d) d) s.den;
    Order.times (Bigint.add vd d) (Bigint.add (big q) (big m)) s.den;
    Order.times (Bigint.add (Bigint.add vd d) 1Z) (Bigint.add (big q) (big m)) s.den;
    Order.times (big m) (big k) s.den
  end

(* The sum has a denominator above 0, and lies from 0 to the number of pixels. *)
module Size = struct
  open Bigint
  let[@def] within (s : Whole.sum) (k : int) = 0Z < s.den && 0Z <= s.num && s.num <= of_int k * s.den
end

let rec (total_size @ total) (r : season_view) (ndvi : images) (ndwi : images) (crop : cropland)
    (n : {n : int | 0 <= n && n <= Iarray.length crop}) :
    {u : unit | 0 <= known_pixels r ndvi ndwi crop n && known_pixels r ndvi ndwi crop n <= n
      && Size.within (total r ndvi ndwi crop n) (known_pixels r ndvi ndwi crop n)} =
  total_def r ndvi ndwi crop n; known_pixels_def r ndvi ndwi crop n;
  Size.within_def (total r ndvi ndwi crop n) (known_pixels r ndvi ndwi crop n);
  if n = 0 then () else begin
    total_size r ndvi ndwi crop (n - 1);
    let s = total r ndvi ndwi crop (n - 1) in let k = known_pixels r ndvi ndwi crop (n - 1) in
    Size.within_def s k;
    let p = item crop (n - 1) in
    condition_small r ndvi ndwi p;
    let f = pixel r ndvi ndwi p in
    if f.bottom = 0 then () else begin
      Whole.add_def s f; let b = big f.bottom in
      Order.strict 0Z s.den b; Order.times 0Z s.num b; Order.times 0Z (big f.top) s.den;
      Order.times s.num (Bigint.mul (big k) s.den) b; Order.times (big f.top) b s.den
    end
  end
[@@decreases let n : int = n in n]

let (vci_of @ total) (r : season_view) (ndvi : images) (ndwi : images) (crop : cropland) :
    {a : answer | is_answer r ndvi ndwi crop a && -1 <= a.vci && a.vci <= 10_000} =
  let t0 : tally = { k = 0; q = 0; m = 0 } in
  ghost_ (total_def r ndvi ndwi crop 0; known_pixels_def r ndvi ndwi crop 0;
          Bounds.hold_def (total r ndvi ndwi crop 0) 0 0; fits_tally_def r ndvi ndwi crop 0 t0);
  let t = tally_of r ndvi ndwi crop 0 t0 in
  ghost_ (fits_tally_def r ndvi ndwi crop (Iarray.length crop) t);
  if t.k = 0 then begin
    let a : answer = { vci = -1; sure = true } in
    ghost_ (is_vci_def r ndvi ndwi crop (-1); is_answer_def r ndvi ndwi crop a);
    a
  end else begin
    let d = 1_000_000_000 * t.k in
    let v = Int.Refined.div t.q d in
    let rest = Int.Refined.rem t.q d in
    let sure = rest + (if t.m = 0 then 0 else t.m - 1) < d in
    let a : answer = { vci = v; sure } in
    ghost_ (
      let s = total r ndvi ndwi crop (Iarray.length crop) in
      is_vci_def r ndvi ndwi crop v; is_vci_def r ndvi ndwi crop (v + 1); is_answer_def r ndvi ndwi crop a;
      finish s t.q t.m t.k v rest);
    a
  end
