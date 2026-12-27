(* The code for MAI, rain, normal rain and the side of -1.5 on which SPI lies. Results are
   proved equal to the definitions in [Indices_spec]. *)
open Values
open Rounding
open Indices_spec
open Indices_green

(* {1 Moisture} *)

type day = {d : int | 1 <= d && d <= 1_000}
type sums = #{ et : int; pet : int }

let (depth_of @ total) (x : images) (i : int) (p : int) : {v : int | v = depth x i p && -1 <= v && v <= 32_700} =
  ghost_ (depth_def x i p);
  let v = get2 x i p in
  if 0 <= v && v <= 32_700 then v else -1

let rec (stays_missing @ total) (x : images) (j : int) (d : day) (p : int) (n : {n : int | 0 <= n && n <= 1_000 && over_days x j d p n = -1})
    (m : {m : int | n <= m && m <= 1_000}) : {u : unit | over_days x j d p m = -1} =
  if m = n then ()
  else begin
    over_days_def x j d p m;
    stays_missing x j d p n (m - 1);
    plus_def (over_days x j d p (m - 1)) (depth x (place j (composite (d + (m - 1)))) p)
  end
[@@decreases let m : int = m in let n : int = n in m - n]

(* Day after day, for both series. Stops at the first day that is missing. *)
let rec (both @ total) (et : images) (pet : images) (j : int) (d : day) (p : int) (n : {n : int | 0 <= n && n <= 28})
    (e : {e : int | e = over_days et j d p n && 0 <= e && e <= 32_700 * n})
    (t : {t : int | t = over_days pet j d p n && 0 <= t && t <= 32_700 * n}) :
    {s : sums | s.#et = (if 0 <= over_days et j d p 28 && 0 < over_days pet j d p 28 then over_days et j d p 28 else 0)
      && s.#pet = (if 0 <= over_days et j d p 28 && 0 < over_days pet j d p 28 then over_days pet j d p 28 else 0)
      && 0 <= s.#et && s.#et <= 1_000_000 && 0 <= s.#pet && s.#pet <= 1_000_000} =
  if n = 28 then (if 0 < t then #{ et = e; pet = t } else #{ et = 0; pet = 0 })
  else begin
    let k = Int.Refined.div (d + n - 1) 8 in
    let i = 23 * j + (k - 15) in
    ghost_ (composite_def (d + n); place_def j k; over_days_def et j d p (n + 1); over_days_def pet j d p (n + 1));
    let a = depth_of et i p in
    let b = depth_of pet i p in
    ghost_ (plus_def e a; plus_def t b);
    if a < 0 then begin ghost_ (stays_missing et j d p (n + 1) 28); #{ et = 0; pet = 0 } end
    else if b < 0 then begin ghost_ (stays_missing pet j d p (n + 1) 28); #{ et = 0; pet = 0 } end
    else both et pet j d p (n + 1) (e + a) (t + b)
  end
[@@decreases let n : int = n in 28 - n]

let rec (add_pixels @ total) (et : images) (pet : images) (j : int) (d : day) (crop : cropland)
    (n : {n : int | 0 <= n && n <= Iarray.length crop})
    (e : {e : int | e = water et et pet j d crop n && 0 <= e && e <= 1_000_000 * n})
    (t : {t : int | t = water pet et pet j d crop n && 0 <= t && t <= 1_000_000 * n}) :
    {s : sums | s.#et = water et et pet j d crop (Iarray.length crop) && s.#pet = water pet et pet j d crop (Iarray.length crop)
      && 0 <= s.#et && s.#et <= 100_000_000_000 && 0 <= s.#pet && s.#pet <= 100_000_000_000} =
  if n = Iarray.length crop then #{ et = e; pet = t }
  else begin
    let p = get crop n in
    ghost_ (over_days_def et j d p 0; over_days_def pet j d p 0;
            share_of_def et et pet j d p; share_of_def pet et pet j d p;
            water_def et et pet j d crop (n + 1); water_def pet et pet j d crop (n + 1));
    let s = both et pet j d p 0 0 0 in
    add_pixels et pet j d crop (n + 1) (e + s.#et) (t + s.#pet)
  end
[@@decreases let n : int = n in Iarray.length crop - n]

let (moisture @ total) (e : {e : int | 0 <= e && e <= 100_000_000_000}) (p : {p : int | 0 <= p && p <= 100_000_000_000}) :
    {q : int | is_moisture e p q && -1 <= q && q <= 100_000} =
  if p = 0 then begin ghost_ (is_moisture_def e p (-1)); -1 end
  else if 10 * p < e then begin ghost_ (is_moisture_def e p 100_000); 100_000 end
  else begin
    let m = divide Down (- (10_000 * e)) p in
    let q = - m in
    ghost_ (is_moisture_def e p q; Exact.between_def (-100_000) 0 (- (10_000 * e)) p;
            stays Down (-100_000) 0 (- (10_000 * e)) p m);
    q
  end

let (mai_of @ total) (et : images) (pet : images) (year : int) (j : int) (s : {s : int | 1 <= s && s <= 48}) (crop : cropland) :
    {q : int | is_mai et pet year j s crop q && -1 <= q && q <= 100_000} =
  let l = leap year in
  ghost_ (week_start_def l s; window_day_def year s);
  let d = start l s in
  ghost_ (water_def et et pet j d crop 0; water_def pet et pet j d crop 0);
  let s1 = add_pixels et pet j d crop 0 0 0 in
  let q = moisture s1.#et s1.#pet in
  ghost_ (is_mai_def et pet year j s crop q);
  q

(* {1 Rain} *)

let (fall_of @ total) (x : images) (i : int) (c : int) : {v : int | v = fall x i c && -1 <= v && v <= 2_000_000} =
  ghost_ (fall_def x i c);
  let v = get2 x i c in
  if 0 <= v && v <= 2_000_000 then v else -1

let (join @ total) (a : {a : int | -1 <= a && a <= 2_000_000_000_000_000_000}) (b : {b : int | -1 <= b && b <= 2_000_000_000_000_000_000}) :
    {s : int | s = plus a b && -1 <= s && (s = -1 || (0 <= a && 0 <= b && s = a + b))} =
  ghost_ (plus_def a b); if a < 0 || b < 0 then -1 else a + b

let rec (days_of @ total) (x : images) (j : int) (d : int) (c : int) (n : {n : int | 0 <= n && n <= 60}) :
    {s : int | s = days x j d c n && -1 <= s && s <= 2_000_000 * n} =
  ghost_ (days_def x j d c n);
  if n = 0 then 0 else
    let a = days_of x j d c (n - 1) in
    let b = fall_of x (366 * j + (d - 1) + (n - 1)) c in
    join a b
[@@decreases let n : int = n in n]

let rec (pixels_of @ total) (x : images) (j : int) (d : int) (m : {m : int | 0 <= m && m <= 60}) (cells : cropland)
    (n : {n : int | 0 <= n && n <= Iarray.length cells}) (s : {s : int | s = pixels x j d m cells n && -1 <= s && s <= 120_000_000 * n}) :
    {s : int | s = pixels x j d m cells (Iarray.length cells) && -1 <= s && s <= 12_000_000_000_000} =
  if n = Iarray.length cells then s
  else begin
    ghost_ (pixels_def x j d m cells (n + 1));
    let a = days_of x j d (get cells n) m in
    pixels_of x j d m cells (n + 1) (join s a)
  end
[@@decreases let n : int = n in Iarray.length cells - n]

let (fallen_of @ total) (x : images) (first : int) (cells : cropland) (m : {m : int | m = 1 || m = 4})
    (w : {w : int | 1 <= w && w <= 49}) (j : int) :
    {s : int | s = fallen x first cells m w j && -1 <= s && s <= 12_000_000_000_000} =
  let l = leap (first + j) in
  let a = start l w in
  let b = start l (w + m) in
  ghost_ (fallen_def x first cells m w j; week_start_def l w; week_start_def l (w + m); pixels_def x j a (b - a) cells 0);
  pixels_of x j a (b - a) cells 0 0

type season = {n : int | 0 <= n && n <= 200}

let rec (past_of @ total) (x : images) (first : int) (cells : cropland) (m : {m : int | m = 1 || m = 4})
    (w : {w : int | 1 <= w && w <= 49}) (n : season) :
    {s : int | s = past x first cells m w n && -1 <= s && s <= 12_000_000_000_000 * n} =
  ghost_ (past_def x first cells m w n);
  if n = 0 then 0 else
    let a = past_of x first cells m w (n - 1) in
    let b = fallen_of x first cells m w (n - 1) in
    join a b
[@@decreases let n : int = n in n]

let rec (times_of @ total) (k : {k : int | 0 <= k && k <= 1_000_000_000}) (n : season) :
    {t : int | t = times k n && 0 <= t && t <= 1_000_000_000 * n && (t = 0) = (k = 0 || n = 0)} =
  ghost_ (times_def k n);
  if n = 0 then 0 else times_of k (n - 1) + k
[@@decreases let n : int = n in n]

let (quotient @ total) (s : {s : int | -1 <= s && s <= 2_400_000_000_000_000}) (k : {k : int | 0 <= k && k <= 1_000_000_000_000}) :
    {q : int | is_quotient s k q} =
  if s < 0 || k = 0 then begin ghost_ (is_quotient_def s k (-1)); -1 end
  else begin let q = divide Nearest s k in ghost_ (is_quotient_def s k q); q end

let (rain_of @ total) (x : images) (first : int) (cells : cropland) (w : {w : int | 1 <= w && w <= 49}) (season : season) :
    {q : int | is_rain x first cells w season q} =
  let q = quotient (fallen_of x first cells 1 w season) (Iarray.length cells) in
  ghost_ (is_rain_def x first cells w season q); q

let (normal_of @ total) (x : images) (first : int) (cells : cropland) (w : {w : int | 1 <= w && w <= 49}) (season : season) :
    {q : int | is_normal x first cells w season q} =
  let q = quotient (past_of x first cells 1 w season) (times_of (Iarray.length cells) season) in
  ghost_ (is_normal_def x first cells w season q); q

(* {1 SPI} *)

type record = { wet : int; most : int; fewest : int; all : int }

let[@def] is_record (x : images) (first : int) (cells : int iarray) (s : int) (n : int) (r : record) =
  r.wet = wet x first cells s n && r.most = most x first cells s n && r.fewest = fewest x first cells s n
  && r.all = past x first cells 4 s n && 0 <= r.wet && r.wet <= n && -1 <= r.all && r.all <= 12_000_000_000_000 * n

let rec (record_of @ total) (x : images) (first : int) (cells : cropland) (s : {w : int | 1 <= w && w <= 49}) (n : season) :
    {r : record | is_record x first cells s n r} =
  ghost_ (wet_def x first cells s n; most_def x first cells s n; fewest_def x first cells s n; past_def x first cells 4 s n);
  if n = 0 then begin
    let r : record = { wet = 0; most = 0; fewest = 0; all = 0 } in
    ghost_ (is_record_def x first cells s n r); r
  end else begin
    let q = record_of x first cells s (n - 1) in
    let b = fallen_of x first cells 4 s (n - 1) in
    ghost_ (is_record_def x first cells s (n - 1) q);
    let r : record = {
      wet = (if 0 < b then q.wet + 1 else q.wet); most = max_of q.most b;
      fewest = (if b <= 0 then q.fewest else if q.fewest = 0 || b < q.fewest then b else q.fewest);
      all = join q.all b } in
    ghost_ (is_record_def x first cells s n r); r
  end
[@@decreases let n : int = n in n]

type billionths = {g : int | 0 <= g && g <= 1_000_000_000}

let (chance_of @ total) (dry : season) (wet : season) (g : billionths) :
    {h : int | h = chance dry wet g && 0 <= h && h <= 400_000_000_000} =
  ghost_ (chance_def dry wet g);
  1_000_000_000 * dry + times_of g wet

let (verdict_of @ total) (x : images) (first : int) (cells : cropland) (s : {w : int | 1 <= w && w <= 49}) (season : season)
    (low : billionths) (high : billionths) : {v : verdict | v === verdict x first cells s season low high} =
  let r = record_of x first cells s season in
  let now = fallen_of x first cells 4 s season in
  ghost_ (is_record_def x first cells s season r; has_spi_def x first cells s season;
          verdict_def x first cells s season low high);
  if not (0 < Iarray.length cells && 0 <= now && 0 <= r.all && 3 <= r.wet && r.fewest < r.most) then Missing
  else begin
    let rain = 0 < now in
    if chance_of (season - r.wet) r.wet (if rain then high else 0) < 66_807_201 * season then Low
    else if 66_807_202 * season <= chance_of (season - r.wet) r.wet (if rain then low else 0) then Not_low
    else Open
  end

let (spi_of @ total) (v : verdict) : {s : int | s = as_spi v} =
  ghost_ (as_spi_def v);
  match v with Missing -> -1_000_000 | Open -> -2_000_000 | Low -> -1_501 | Not_low -> -1_500
