(* [Air.saturation] in machine numbers, and the table of its values for every thousandth of a K. *)
open Values
open Scaled

let[@def] whole (v : int) = Bigint.of_int v

(* {1 The series} *)

(* The [y] and [r] of a step, with a bound of the result. For the warm side it is 1.14 and for the cold side 1. *)
type small = {y : int | 0 <= y && y <= 3_500_000_000_000_000}

let[@inline] (step @ total) (up : bool) (y : {y : small | not up || y <= 1_200_000_000_000_000}) (k : {k : int | 1 <= k && k <= 13})
    (r : {r : int | 0 <= r && r <= (if up then 11_400_000_000_000_000 else 10_000_000_000_000_000)}) :
    {s : int | 0 <= s && s <= (if up then 11_400_000_000_000_000 else 10_000_000_000_000_000)
      && whole s = Air.step up (whole y) (whole k) (whole r)} =
  let p = mul y r in
  let q = Int.Refined.div p k in
  ghost_ (mul_most y r 11_400_000_000_000_000 p; product_def y r; whole_def y; whole_def k; whole_def r;
    Air.step_def up (whole y) (whole k) (whole r);
    Order.twice (product y r) 10_000_000_000_000_000Z (whole k) (Bigint.of_int p) (Bigint.of_int q));
  let s = if up then 10_000_000_000_000_000 + q else 10_000_000_000_000_000 - q in
  ghost_ (whole_def s);
  s

let (series @ total) (up : bool) (y : {y : small | not up || y <= 1_200_000_000_000_000}) :
    {s : int | 0 <= s && s <= (if up then 11_400_000_000_000_000 else 10_000_000_000_000_000) && whole s = Air.series up (whole y)} =
  ghost_ (Air.series_def up (whole y); Air.later_steps_def up (whole y); whole_def 1; whole_def 2; whole_def 3; whole_def 4; whole_def 5; whole_def 6; whole_def 7;
    whole_def 8; whole_def 9; whole_def 10; whole_def 11; whole_def 12; whole_def 13; whole_def 10_000_000_000_000_000);
  step up y 1 (step up y 2 (step up y 3 (step up y 4 (step up y 5 (step up y 6 (step up y 7 (step up y 8 (step up y 9
    (step up y 10 (step up y 11 (step up y 12 (step up y 13 10_000_000_000_000_000))))))))))))

let[@inline] (squared @ total) (r : factor) (most : {m : factor | r <= m} @ ghost) :
    {s : int | 0 <= s && whole s = Air.squared (whole r) && Bigint.( <= ) (Bigint.mul 10_000_000_000_000_000Z (whole s)) (Bigint.mul (whole most) (whole most))} =
  let s = mul r r in
  ghost_ (whole_def r; whole_def s; whole_def most; Air.squared_def (whole r); product_def r r;
    Order.within (Bigint.of_int r) (Bigint.of_int r) (Bigint.of_int most) (Bigint.of_int most));
  s

(* {1 The pressure} *)

type warm = {w : int | 180_000 <= w && w <= 340_000}

let (saturation @ total) (w : warm) : {s : int | 0 <= s && s <= 50_000_000_000_000 && whole s = Air.saturation (whole w)} =
  let up = 273_150 <= w in
  let away = if up then w - 273_150 else 273_150 - w in
  let d = 3200 * (w - 29_650) in
  ghost_ (whole_def w; whole_def away; Air.away_def (whole w); Air.part_def (whole w); Air.saturation_def (whole w); Air.power_def (whole w);
    Product.fits_def (1767 * away) 100_000_000; Product.fits_def d 100_000_000; product_def (1767 * away) 100_000_000;
    product_def d (if up then 1_200_000_000_000_000 else 3_500_000_000_000_000));
  let y = long (1767 * away) 100_000_000 d (ghost_ (if up then 1_200_000_000_000_000 else 3_500_000_000_000_000)) in
  ghost_ (whole_def y);
  let r = series up y in
  ghost_ (whole_def 11_400_000_000_000_000; whole_def 13_000_000_000_000_000; whole_def 17_000_000_000_000_000; whole_def 29_000_000_000_000_000; whole_def 85_000_000_000_000_000);
  let r = squared r (ghost_ 11_400_000_000_000_000) in
  ghost_ (whole_def r);
  let r = squared r (ghost_ 13_000_000_000_000_000) in
  ghost_ (whole_def r);
  let r = squared r (ghost_ 17_000_000_000_000_000) in
  ghost_ (whole_def r);
  let r = squared r (ghost_ 29_000_000_000_000_000) in
  ghost_ (whole_def r);
  let r = squared r (ghost_ 85_000_000_000_000_000) in
  ghost_ (whole_def r);
  (* 6112 r would be no machine number. *)
  let s = 6112 * Int.Refined.div r 100_000_000 + Int.Refined.div (6112 * Int.Refined.rem r 100_000_000) 100_000_000 in
  ghost_ (whole_def s);
  s

(* {1 The table} *)

let[@def] is_pressure (i : int) (v : int) = 0 <= v && v <= 50_000_000_000_000 && whole v = Air.saturation (whole (180_000 + i))

type table = {t : int iarray | Iarray.length t = 160_001 && Fill.every is_pressure t 0 160_001}

let (table @ total) (room : {t : int iarray | Iarray.length t = 160_001}) : table =
  Fill.tabulate is_pressure 160_001 (fun i -> let v = saturation (180_000 + i) in ghost_ (is_pressure_def i v); v) room

let[@inline] (read @ total) (t : table) (w : warm) : {s : int | 0 <= s && s <= 50_000_000_000_000 && whole s = Air.saturation (whole w)} =
  ghost_ (Fill.every_at is_pressure t (w - 180_000) 0 160_001; is_pressure_def (w - 180_000) (Iarray.Refined.get t (w - 180_000)));
  Iarray.Refined.get t (w - 180_000)
