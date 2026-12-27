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

(* {1 The mean over the pixels}  In exact fractions. *)

(* Products of exact numbers keep their order. *)
module Order = struct
  open Bigint
  let (times @ total) (a : Bigint.t) (b : {b : Bigint.t | a <= b}) (c : {c : Bigint.t | 0Z <= c}) :
      {u : unit | a * c <= b * c} = ()
  let (strict @ total) (a : Bigint.t) (b : {b : Bigint.t | a < b}) (c : {c : Bigint.t | 0Z < c}) :
      {u : unit | a * c < b * c} = ()
end

let big = Bigint.of_int

let (pixel_of @ total) (r : season_view) (ndvi : images) (ndwi : images) (p : int) :
    {f : fraction | f === pixel r ndvi ndwi p && 0 <= f.top && f.top <= f.bottom && f.bottom <= 20_000} =
  let a = condition_of r ndvi p in
  let b = condition_of r ndwi p in
  ghost_ (pixel_def r ndvi ndwi p; lower_def a b; Whole.no_more_def a b);
  if a.bottom = 0 then b else if b.bottom = 0 then a
  else if Bigint.( <= ) (Bigint.mul (big a.top) (big b.bottom)) (Bigint.mul (big b.top) (big a.bottom)) then a else b

(* A sum with a denominator above 0, that lies from 0 to [k]. *)
module Size = struct
  open Bigint
  let[@def] within (s : Whole.sum) (k : int) = 0Z < s.den && 0Z <= s.num && s.num <= of_int k * s.den
end

(* The same number, with a denominator that may be smaller. *)
module Same = struct
  open Bigint
  let[@def] value (s : Whole.sum) (t : Whole.sum) = 0Z < t.den && s.num * t.den = t.num * s.den

  let (cancel @ total) (x : Bigint.t) (y : Bigint.t) (c : {c : Bigint.t | 0Z < c && x * c = y * c}) : {u : unit | x = y} =
    if x < y then Order.strict x y c; if y < x then Order.strict y x c; ()

  let (join @ total) (s : Whole.sum) (t : {t : Whole.sum | value s t}) (u : {u : Whole.sum | value t u}) : {v : unit | value s u} =
    value_def s t; value_def t u; value_def s u; cancel (s.num * u.den) (u.num * s.den) t.den

  (* Adds a fraction. The denominator grows only when [f.bottom] does not divide it. All bottoms
     are at most 20,000, so it stays under 40,000 bits for any number of pixels. *)
  let (add @ total) (t : {t : Whole.sum | 0Z < t.den}) (f : {f : fraction | Stdlib.( < ) 0 f.bottom}) :
      {u : Whole.sum | value (Whole.add t f) u} =
    let b = of_int f.bottom in let a = of_int f.top in
    let q = t.den / b in
    ghost_ (Whole.add_def t f);
    if q * b = t.den then begin
      let u : Whole.sum = { num = t.num + a * q; den = t.den } in ghost_ (value_def (Whole.add t f) u); u
    end else begin
      let u : Whole.sum = { num = t.num * b + a * t.den; den = t.den * b } in ghost_ (value_def (Whole.add t f) u); u
    end

  let (add_same @ total) (s : {s : Whole.sum | 0Z < s.den}) (t : {t : Whole.sum | value s t}) (f : {f : fraction | Stdlib.( < ) 0 f.bottom}) :
      {v : unit | value (Whole.add s f) (Whole.add t f)} =
    value_def s t; Whole.add_def s f; Whole.add_def t f; value_def (Whole.add s f) (Whole.add t f);
    let (scaled @ total) (b : Bigint.t) : {v : unit | (s.num * t.den) * (b * b) = (t.num * s.den) * (b * b)} = () in
    scaled (of_int f.bottom)
end

type cropland = {c : int iarray | Iarray.length c <= 100_000}
type tally = { k : int; sum : Whole.sum }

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
    let f = pixel_of r ndvi ndwi (item crop (n - 1)) in
    if f.bottom = 0 then () else begin
      Whole.add_def s f; let b = big f.bottom in
      Order.strict 0Z s.den b; Order.times 0Z s.num b; Order.times 0Z (big f.top) s.den;
      Order.times s.num (Bigint.mul (big k) s.den) b; Order.times (big f.top) b s.den
    end
  end
[@@decreases let n : int = n in n]

let rec (tally_of @ total) (r : season_view) (ndvi : images) (ndwi : images) (crop : cropland)
    (n : {n : int | 0 <= n && n <= Iarray.length crop})
    (t : {t : tally | t.k = known_pixels r ndvi ndwi crop n && Same.value (total r ndvi ndwi crop n) t.sum}) :
    {t : tally | t.k = known_pixels r ndvi ndwi crop (Iarray.length crop) && Same.value (total r ndvi ndwi crop (Iarray.length crop)) t.sum} =
  if n = Iarray.length crop then t
  else begin
    let f = pixel_of r ndvi ndwi (get crop n) in
    ghost_ (total_def r ndvi ndwi crop (n + 1); known_pixels_def r ndvi ndwi crop (n + 1); total_size r ndvi ndwi crop n;
            Size.within_def (total r ndvi ndwi crop n) t.k);
    if f.bottom = 0 then tally_of r ndvi ndwi crop (n + 1) t
    else begin
      ghost_ (Same.value_def (total r ndvi ndwi crop n) t.sum);
      let u = Same.add t.sum f in
      ghost_ (let s = total r ndvi ndwi crop n in Same.add_same s t.sum f; Same.join (Whole.add s f) (Whole.add t.sum f) u);
      tally_of r ndvi ndwi crop (n + 1) { k = t.k + 1; sum = u }
    end
  end
[@@decreases let n : int = n in Iarray.length crop - n]

(* The whole number [q] with q d <= m < (q + 1) d, by halving. *)
let rec (halve @ total) (m : Bigint.t) (d : Bigint.t) (low : {q : int | 0 <= q && Bigint.( <= ) (Bigint.mul (Bigint.of_int q) d) m})
    (high : {q : int | low < q && q <= 10_001 && Bigint.( < ) m (Bigint.mul (Bigint.of_int q) d)}) :
    {q : int | 0 <= q && q <= 10_000 && Bigint.( <= ) (Bigint.mul (Bigint.of_int q) d) m
      && Bigint.( < ) m (Bigint.mul (Bigint.add (Bigint.of_int q) 1Z) d)} =
  if high = low + 1 then low
  else begin
    let q = Int.Refined.div (low + high) 2 in
    if Bigint.( <= ) (Bigint.mul (big q) d) m then halve m d q high else halve m d low q
  end
[@@decreases let low : int = low in let high : int = high in high - low]

(* A mean of [t] is one of [s]. *)
let (carry @ total) (s : {s : Whole.sum | Bigint.( < ) 0Z s.den}) (t : {t : Whole.sum | Same.value s t}) (k : int) (q : {q : int | Whole.is_mean t k q}) :
    {u : unit | Whole.is_mean s k q} =
  Same.value_def s t; Whole.is_mean_def s k q; Whole.is_mean_def t k q;
  let a = Bigint.mul (big q) (big k) in let b = Bigint.mul (Bigint.add (big q) 1Z) (big k) in
  let m = Bigint.mul 10_000Z t.num in let n = Bigint.mul 10_000Z s.num in
  Order.times (Bigint.mul a t.den) m s.den; Order.strict m (Bigint.mul b t.den) s.den;
  if Bigint.( < ) n (Bigint.mul a s.den) then Order.strict n (Bigint.mul a s.den) t.den;
  if Bigint.( <= ) (Bigint.mul b s.den) n then Order.times (Bigint.mul b s.den) n t.den; ()

let (small_sum @ total) (s : Whole.sum) (t : {t : Whole.sum | Same.value s t}) (k : {k : int | 0 < k && Size.within s k}) :
    {u : unit | Size.within t k} =
  Same.value_def s t; Size.within_def s k; Size.within_def t k;
  let kt = Bigint.mul (big k) t.den in
  Order.times 0Z s.num t.den; Order.times s.num (Bigint.mul (big k) s.den) t.den;
  if Bigint.( < ) t.num 0Z then Order.strict t.num 0Z s.den;
  if Bigint.( < ) kt t.num then Order.strict kt t.num s.den; ()

let (exact_vci @ total) (r : season_view) (ndvi : images) (ndwi : images) (crop : cropland) :
    {q : int | is_vci r ndvi ndwi crop q && -1 <= q && q <= 10_000} =
  let t0 : tally = { k = 0; sum = { num = 0Z; den = 1Z } } in
  ghost_ (total_def r ndvi ndwi crop 0; known_pixels_def r ndvi ndwi crop 0; Same.value_def (total r ndvi ndwi crop 0) t0.sum);
  let t = tally_of r ndvi ndwi crop 0 t0 in
  ghost_ (let s = total r ndvi ndwi crop (Iarray.length crop) in total_size r ndvi ndwi crop (Iarray.length crop); Size.within_def s t.k; Same.value_def s t.sum);
  if t.k = 0 then begin ghost_ (is_vci_def r ndvi ndwi crop (-1)); -1 end
  else begin
    let m = Bigint.mul 10_000Z t.sum.num in
    let d = Bigint.mul (big t.k) t.sum.den in
    ghost_ (small_sum (total r ndvi ndwi crop (Iarray.length crop)) t.sum t.k; Size.within_def t.sum t.k);
    let q = halve m d 0 10_001 in
    ghost_ (Whole.is_mean_def t.sum t.k q; carry (total r ndvi ndwi crop (Iarray.length crop)) t.sum t.k q; is_vci_def r ndvi ndwi crop q);
    q
  end

(* {1 A short way}  The conditions in billionths, each rounded down, add up to at most the exact sum and miss less than one
   for each pixel. When both ends give the same hundredth of a percent, the exact sum is not needed: its denominators
   grow with the number of different pixels. *)
module Near = struct
  open Bigint
  let[@def] between (s : Whole.sum) (low : int) (k : int) =
    of_int low * s.den <= 1000000000Z * s.num && 1000000000Z * s.num <= (of_int low + of_int k) * s.den

  let (more @ total) (s : {s : Whole.sum | 0Z < s.den}) (low : int) (k : {k : int | between s low k}) (f : {f : fraction | Stdlib.( < ) 0 f.bottom})
      (g : {g : int | of_int g * of_int f.bottom <= 1000000000Z * of_int f.top && 1000000000Z * of_int f.top < of_int g * of_int f.bottom + of_int f.bottom}) :
      {u : unit | (let t : Whole.sum = Whole.add s f in 0Z < t.den && (of_int low + of_int g) * t.den <= 1000000000Z * t.num
        && 1000000000Z * t.num <= (of_int low + of_int k + of_int g + 1Z) * t.den)} =
    between_def s low k; Whole.add_def s f;
    let b = of_int f.bottom in let a = of_int f.top in let l = of_int low in let n = of_int k in let c = of_int g in
    Order.strict 0Z s.den b;
    Order.times (l * s.den) (1000000000Z * s.num) b; Order.times (1000000000Z * s.num) ((l + n) * s.den) b;
    Order.times (c * b) (1000000000Z * a) s.den; Order.times (1000000000Z * a) (c * b + b) s.den;
    let split (d : Bigint.t) (b : Bigint.t) (x : Bigint.t) (y : Bigint.t) (m : Bigint.t) (a : Bigint.t) :
      {u : unit | (x + y) * (d * b) = x * d * b + y * b * d && 1000000000Z * (m * b + a * d) = 1000000000Z * m * b + 1000000000Z * a * d
        && (y * b + b) * d = (y + 1Z) * (d * b)} = () in
    split s.den b l c s.num a; split s.den b (l + n) (c + 1Z) s.num a; split s.den b (l + n) c s.num a

  (* Both ends lie from [q] up to [q + 1]. *)
  let (mean @ total) (s : {s : Whole.sum | 0Z < s.den}) (low : int) (k : {k : int | Stdlib.( < ) 0 k && between s low k})
      (q : {q : int | of_int q * (of_int k * 1000000000Z) <= 10000Z * of_int low
        && 10000Z * (of_int low + of_int k) < (of_int q + 1Z) * (of_int k * 1000000000Z)}) : {u : unit | Whole.is_mean s k q} =
    between_def s low k; Whole.is_mean_def s k q;
    let l = of_int low in let n = of_int k in let c = of_int q in let g = 1000000000Z in
    Order.times (c * (n * g)) (10000Z * l) s.den; Order.strict (10000Z * (l + n)) ((c + 1Z) * (n * g)) s.den;
    let split (c : Bigint.t) (n : Bigint.t) (d : Bigint.t) (l : Bigint.t) : {u : unit | c * (n * 1000000000Z) * d = c * n * d * 1000000000Z && 10000Z * l * d = 10000Z * (l * d)} = () in
    split c n s.den l; split (c + 1Z) n s.den (l + n);
    if 10000Z * s.num < c * n * s.den then Order.strict (10000Z * s.num) (c * n * s.den) g;
    if (c + 1Z) * n * s.den <= 10000Z * s.num then Order.times ((c + 1Z) * n * s.den) (10000Z * s.num) g; ()
end

type near = { known : int; low : int }

let rec (near_of @ total) (r : season_view) (ndvi : images) (ndwi : images) (crop : cropland)
    (n : {n : int | 0 <= n && n <= Iarray.length crop})
    (t : {t : near | t.known = known_pixels r ndvi ndwi crop n && Near.between (total r ndvi ndwi crop n) t.low t.known && 0 <= t.low && t.low <= 1_000_000_000 * n}) :
    {t : near | (let m : int = Iarray.length crop in t.known = known_pixels r ndvi ndwi crop m && Near.between (total r ndvi ndwi crop m) t.low t.known
      && 0 <= t.low && t.low <= 100_000_000_000_000)} =
  if n = Iarray.length crop then t
  else begin
    let f = pixel_of r ndvi ndwi (get crop n) in
    ghost_ (total_def r ndvi ndwi crop (n + 1); known_pixels_def r ndvi ndwi crop (n + 1); total_size r ndvi ndwi crop n;
            Size.within_def (total r ndvi ndwi crop n) t.known);
    if f.bottom = 0 then near_of r ndvi ndwi crop (n + 1) t
    else begin
      let g = divide Down (1_000_000_000 * f.top) f.bottom in
      ghost_ (rounds_def Down (1_000_000_000 * f.top) f.bottom g; Exact.down_def (1_000_000_000 * f.top) f.bottom g;
              Exact.between_def 0 1_000_000_000 (1_000_000_000 * f.top) f.bottom; stays Down 0 1_000_000_000 (1_000_000_000 * f.top) f.bottom g;
              let s = total r ndvi ndwi crop n in Near.more s t.low t.known f g; Near.between_def (Whole.add s f) (t.low + g) (t.known + 1));
      near_of r ndvi ndwi crop (n + 1) { known = t.known + 1; low = t.low + g }
    end
  end
[@@decreases let n : int = n in Iarray.length crop - n]

let (vci_of @ total) (r : season_view) (ndvi : images) (ndwi : images) (crop : cropland) :
    {q : int | is_vci r ndvi ndwi crop q && -1 <= q && q <= 10_000} =
  let t0 : near = { known = 0; low = 0 } in
  ghost_ (total_def r ndvi ndwi crop 0; known_pixels_def r ndvi ndwi crop 0; Near.between_def (total r ndvi ndwi crop 0) 0 0);
  let t = near_of r ndvi ndwi crop 0 t0 in
  let n = ghost_ (Iarray.length crop) in
  ghost_ (total_size r ndvi ndwi crop n; Size.within_def (total r ndvi ndwi crop n) t.known);
  if t.known = 0 then begin ghost_ (is_vci_def r ndvi ndwi crop (-1)); -1 end
  else begin
    let d = 1_000_000_000 * t.known in
    let q = divide Down (10_000 * t.low) d in let p = divide Down (10_000 * (t.low + t.known)) d in
    if p = q && 0 <= q && q <= 10_000 then begin
      ghost_ (rounds_def Down (10_000 * t.low) d q; Exact.down_def (10_000 * t.low) d q;
              rounds_def Down (10_000 * (t.low + t.known)) d p; Exact.down_def (10_000 * (t.low + t.known)) d p;
              Near.mean (total r ndvi ndwi crop n) t.low t.known q; is_vci_def r ndvi ndwi crop q);
      q
    end else exact_vci r ndvi ndwi crop
  end
