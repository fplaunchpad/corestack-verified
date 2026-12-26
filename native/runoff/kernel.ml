(* The code that ships. Every result is proved equal to its definition in [Spec]. *)
open Arith
open Spec
open Laws

(* {1 Input} *)

let rec (checked @ total) (l : int iarray) (low : int) (high : int)
    (n : {n : int | 0 <= n && n <= Iarray.length l}) :
    {b : bool | b = between l low high n} =
  ghost_ (between_def l low high n);
  if n = 0 then true
  else
    let v = Iarray.Refined.get l (n - 1) in
    if low <= v && v <= high then checked l low high (n - 1) else false
[@@decreases let n : int = n in n]

let[@inline] (get @ total) (l : int iarray) (low : int) (high : int) (other : int) (i : int) :
    {v : int | v = read l low high other i} =
  ghost_ (read_def l low high other i);
  if 0 <= i && i < Iarray.length l then
    let v = Iarray.Refined.get l i in
    if low <= v && v <= high then v else other
  else other

let (rain_of @ total) (rain : rain) (d : int) :
    {v : int | v = at rain d && -1 <= v && v <= 2_000_000} =
  ghost_ (at_def rain d; at_range rain d);
  get rain 0 2_000_000 (-1) d

let (held @ total) (s : retentions) (i : int) : {v : retention | v = Spec.held s i} =
  ghost_ (held_def s i; held_range s i);
  get s 0 10_000_000 10_000_000 i

let (part @ total) (a : parts) (i : int) : {v : size | v = part_at a i} =
  ghost_ (part_at_def a i; part_range a i);
  get a 0 2_000_000_000_000 0 i

(* The total area, one unit at a time. *)
let rec (area_loop @ total) (a : parts) (i : {i : int | 0 <= i && i <= Iarray.length a})
    (t : {t : int | t = area a i}) : {t : int | t = area a (Iarray.length a)} =
  if i = Iarray.length a then t
  else begin
    ghost_ (area_def a (i + 1));
    area_loop a (i + 1) (t + part a i)
  end
[@@decreases let i : int = i in Iarray.length a - i]

let (total_area @ total) (a : {a : parts | Iarray.length a <= 1_000_000}) :
    {t : int | t = area a (Iarray.length a) && 0 <= t} =
  ghost_ (area_def a 0; area_range a (Iarray.length a));
  area_loop a 0 0

(* {1 Runoff of a day} *)

let (scs @ total) (p : depth) (s : retention) :
    {q : int | q = Spec.scs p s && 0 <= q && q <= p} =
  ghost_ (scs_def p s; scs_range p s);
  if 5 * p <= s then 0
  else begin
    let x = 5 * p - s in
    ghost_ (square p s);
    let #{ q; r = _ } = divide (mul x x) (5 * (5 * p + 4 * s)) p in
    q
  end

let rec (volume @ total) (s : retentions)
    (a : {a : ground | Iarray.length a = Iarray.length s}) (p : depth)
    (i : {i : int | 0 <= i && i <= Iarray.length a}) (v : {v : int | v = Spec.volume s a p i}) :
    {v : int | v = Spec.volume s a p (Iarray.length a)} =
  if i = Iarray.length a then v
  else begin
    let q = scs p (held s i) in
    let c = part a i in
    let t = mul_area c q in
    ghost_ (volume_def s a p (i + 1); swap q c);
    volume s a p (i + 1) (v + t)
  end
[@@decreases let i : int = i in Iarray.length a - i]

(* The total area is worked out once and handed on. *)
let (depth @ total) (s : retentions)
    (a : {a : ground | Iarray.length a = Iarray.length s})
    (w : {w : int | w = area a (Iarray.length a)}) (p : depth) :
    {q : int | q = Spec.depth s a p} =
  ghost_ (Spec.depth_def s a p; volume_def s a p 0;
          area_range a (Iarray.length a));
  if w <= 0 then -1
  else begin
    let v = volume s a p 0 0 in
    ghost_ (volume_range s a p (Iarray.length a));
    let #{ q; r = _ } = divide v w p in
    q
  end

(* {1 The five days before} *)

let[@inline] (amount @ total) (r : int) : {a : int | a = Spec.amount r} =
  ghost_ (amount_def r);
  if r < 0 then 0 else r

let[@inline] (gap @ total) (r : int) : {a : int | a = Spec.gap r} =
  ghost_ (gap_def r);
  if r < 0 then 1 else 0

type window = #{ total : int; missing : int }

let (window @ total) (rain : rain) (d : {d : int | 0 <= d && d <= Iarray.length rain}) :
    {w : window | w.#total = five rain d && w.#missing = gaps rain d} =
  let a = rain_of rain (d - 5) in
  let b = rain_of rain (d - 4) in
  let c = rain_of rain (d - 3) in
  let e = rain_of rain (d - 2) in
  let f = rain_of rain (d - 1) in
  ghost_ (five_def rain d; gaps_def rain d);
  #{ total = amount a + amount b + amount c + amount e + amount f;
     missing = gap a + gap b + gap c + gap e + gap f }

(* From the days before [d + 1] to the days before [d]. *)
let (back @ total) (rain : rain) (d : {d : int | 0 <= d && d < Iarray.length rain})
    (total : {t : int | t = five rain (d + 1)}) (missing : {t : int | t = gaps rain (d + 1)}) :
    {w : window | w.#total = five rain d && w.#missing = gaps rain d} =
  let next = rain_of rain d in
  let oldest = rain_of rain (d - 5) in
  ghost_ (five_def rain d; five_def rain (d + 1); gaps_def rain d; gaps_def rain (d + 1));
  #{ total = total - amount next + amount oldest;
     missing = missing - gap next + gap oldest }

(* {1 Series} The loops run from the last day to the first. *)

let (unit_day @ total) (rain : rain) (dry : retention) (average : retention) (wet : retention)
    (d : {d : int | 0 <= d && d < Iarray.length rain})
    (total : {t : int | t = five rain d}) (missing : {t : int | t = gaps rain d}) :
    {q : int | q = Spec.unit_day rain dry average wet d} =
  let p = rain_of rain d in
  ghost_ (unit_day_def rain dry average wet d; wetness_def total;
          retained_def dry average wet (wetness total));
  if p < 0 || missing > 0 then -1
  else if total <= 35_000 then scs p dry
  else if total <= 52_500 then scs p average
  else scs p wet

let rec (unit_loop @ total) (rain : rain) (dry : retention) (average : retention)
    (wet : retention) (d : {d : int | 0 <= d && d <= Iarray.length rain})
    (total : {t : int | t = five rain d}) (missing : {t : int | t = gaps rain d})
    (days : {l : int list | l === unit_days rain dry average wet d}) :
    {l : int list | l === unit_days rain dry average wet 0} =
  if d = 0 then days
  else begin
    let #{ total; missing } = back rain (d - 1) total missing in
    let q = unit_day rain dry average wet (d - 1) total missing in
    ghost_ (unit_days_def rain dry average wet (d - 1));
    unit_loop rain dry average wet (d - 1) total missing (q :: days)
  end
[@@decreases let d : int = d in d]

let (unit_days @ total) (rain : rain) (dry : retention) (average : retention) (wet : retention) :
    {l : int list | l === Spec.unit_days rain dry average wet 0} =
  let n = Iarray.length rain in
  let #{ total; missing } = window rain n in
  ghost_ (unit_days_def rain dry average wet n);
  unit_loop rain dry average wet n total missing []

let (watershed_day @ total) (rain : rain) (dry : retentions)
    (average : {s : retentions | Iarray.length s = Iarray.length dry})
    (wet : {s : retentions | Iarray.length s = Iarray.length dry})
    (a : {a : ground | Iarray.length a = Iarray.length dry})
    (w : {w : int | w = area a (Iarray.length a)})
    (d : {d : int | 0 <= d && d < Iarray.length rain})
    (total : {t : int | t = five rain d}) (missing : {t : int | t = gaps rain d}) :
    {q : int | q = Spec.watershed_day rain dry average wet a d} =
  let p = rain_of rain d in
  ghost_ (watershed_day_def rain dry average wet a d; wetness_def total;
          depth_when_def dry average wet a p (wetness total));
  if p < 0 || missing > 0 then -1
  else if total <= 35_000 then depth dry a w p
  else if total <= 52_500 then depth average a w p
  else depth wet a w p

let rec (watershed_loop @ total) (rain : rain) (dry : retentions)
    (average : {s : retentions | Iarray.length s = Iarray.length dry})
    (wet : {s : retentions | Iarray.length s = Iarray.length dry})
    (a : {a : ground | Iarray.length a = Iarray.length dry})
    (w : {w : int | w = area a (Iarray.length a)})
    (d : {d : int | 0 <= d && d <= Iarray.length rain})
    (total : {t : int | t = five rain d}) (missing : {t : int | t = gaps rain d})
    (days : {l : int list | l === watershed_days rain dry average wet a d}) :
    {l : int list | l === watershed_days rain dry average wet a 0} =
  if d = 0 then days
  else begin
    let #{ total; missing } = back rain (d - 1) total missing in
    let q = watershed_day rain dry average wet a w (d - 1) total missing in
    ghost_ (watershed_days_def rain dry average wet a (d - 1));
    watershed_loop rain dry average wet a w (d - 1) total missing (q :: days)
  end
[@@decreases let d : int = d in d]

let (watershed_days @ total) (rain : rain) (dry : retentions)
    (average : {s : retentions | Iarray.length s = Iarray.length dry})
    (wet : {s : retentions | Iarray.length s = Iarray.length dry})
    (a : {a : ground | Iarray.length a = Iarray.length dry})
    (w : {w : int | w = area a (Iarray.length a)}) :
    {l : int list | l === Spec.watershed_days rain dry average wet a 0} =
  let n = Iarray.length rain in
  let #{ total; missing } = window rain n in
  ghost_ (watershed_days_def rain dry average wet a n);
  watershed_loop rain dry average wet a w n total missing []
