(* What the figures mean on the values of the input, in other words than the definition.

   [how_many f n] is the number of places i < n for which [f i] is true, and [f] reads the columns
   itself. The laws here say that every count of the definition is such a number. *)
open Values
open Risk_spec
open Tables

(* {1 Counting} *)

let[@def] rec how_many (f : (int -> bool) @ total stateless) (n : int) =
  if 0 < n then (if f (n - 1) then 1 else 0) + how_many f (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (same_number @ total) (f : (int -> bool) @ total stateless) (g : (int -> bool) @ total stateless) (n : {n : int | 0 <= n})
    (same : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | f i = g i}) @ total) : {u : unit | how_many f n = how_many g n} =
  ghost_ (how_many_def f n; how_many_def g n; if n = 0 then () else begin same (n - 1); same_number f g (n - 1) (fun i -> same i) end)
[@@decreases let n : int = n in n]

let rec (number_range @ total) (f : (int -> bool) @ total stateless) (n : {n : int | 0 <= n}) : {u : unit | 0 <= how_many f n && how_many f n <= n} =
  ghost_ (how_many_def f n; if n = 0 then () else number_range f (n - 1))
[@@decreases let n : int = n in n]

(* A number of 0 means that there is none, and one place is enough for 1. *)
let rec (one_is_enough @ total) (f : (int -> bool) @ total stateless) (n : int) (i : {i : int | 0 <= i && i < n && f i}) : {u : unit | 1 <= how_many f n} =
  ghost_ (how_many_def f n; number_range f (n - 1); if i = n - 1 then () else one_is_enough f (n - 1) i)
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (one_of_them @ total) (f : (int -> bool) @ total stateless) (n : {n : int | 0 <= n && 1 <= how_many f n}) : {i : int | 0 <= i && i < n && f i} =
  ghost_ (how_many_def f n);
  if f (n - 1) then n - 1 else one_of_them f (n - 1)
[@@decreases let n : int = n in n]

(* A sum of [By_key] is such a number. *)
let rec (sum_is_number @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (k : int) (f : (int -> bool) @ total stateless) (n : {n : int | 0 <= n})
    (same : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | (if key i = k then value i else 0) = (if f i then 1 else 0)}) @ total) :
    {u : unit | By_key.sum key value k n = how_many f n} =
  ghost_ (how_many_def f n; By_key.sum_def key value k n;
    if n = 0 then () else begin same (n - 1); sum_is_number key value k f (n - 1) (fun i -> same i) end)
[@@decreases let n : int = n in n]

(* {1 Powers and classes} *)

(* A power by squaring. *)
let[@def] rec pow (x : Bigint.t) (e : int) : Bigint.t =
  if e < 1 then 1Z
  else
    let h = pow (Bigint.mul x x) (Int.Refined.div e 2) in
    if e = 2 * Int.Refined.div e 2 then h else Bigint.mul x h
[@@decreases let e : int = e in if 0 < e then e else 0]

let rec (square @ total) (x : Bigint.t) (e : {e : int | 0 <= e && e <= 1_000}) : {u : unit | power (Bigint.mul x x) e = power x (2 * e)} =
  ghost_ (power_def (Bigint.mul x x) e; power_def x (2 * e); power_def x (2 * e - 1); if e = 0 then () else square x (e - 1))
[@@decreases let e : int = e in e]

let rec (power_is_pow @ total) (x : Bigint.t) (e : {e : int | 0 <= e && e <= 1_000}) : {u : unit | power x e = pow x e} =
  ghost_ (pow_def x e; power_def x e;
    if e = 0 then () else begin
      let h = Int.Refined.div e 2 in
      square x h; power_is_pow (Bigint.mul x x) h; power_def x (2 * h + 1)
    end)
[@@decreases let e : int = e in e]

(* Limit [i] to the power 29, as in section 5: N at 0, 25 at 29. *)
let[@def] limit_29 (far : int) (i : int) : Bigint.t = Bigint.mul (pow (Bigint.of_int far) (29 - i)) (pow 25Z i)

(* [d] is in class [c]: below the limit before it and at or above its own. Class 1 has no limit above. *)
let[@def] in_class (far : int) (d : int) (c : int) =
  if c = 1 then far <= d
  else 2 <= c && c <= 30 && limit_29 far (c - 1) <= pow (Bigint.of_int d) 29 && pow (Bigint.of_int d) 29 < limit_29 far (c - 2)

(* Every limit is the same fraction of the one before, 25 / N in the power 29 times over, and the
   ends are N and 25. So the limits are the ones of the rule, and no other. *)
let (limits_are_even @ total) (far : int) (i : {i : int | 0 <= i && i < 29}) :
    {u : unit | Bigint.mul (limit_29 far (i + 1)) (Bigint.of_int far) = Bigint.mul (limit_29 far i) 25Z
      && limit_29 far 0 = pow (Bigint.of_int far) 29 && limit_29 far 29 = pow 25Z 29} =
  ghost_ (limit_29_def far i; limit_29_def far (i + 1); limit_29_def far 0; limit_29_def far 29; pow_def (Bigint.of_int far) 0; pow_def 25Z 0;
    let n = Bigint.of_int far in
    power_is_pow n (29 - i); power_is_pow n (28 - i); power_is_pow 25Z i; power_is_pow 25Z (i + 1);
    power_def n (29 - i); power_def 25Z (i + 1);
    let a = power n (28 - i) in
    let b = power 25Z i in
    let _ : {u : unit | Bigint.mul (Bigint.mul a (Bigint.mul 25Z b)) n = Bigint.mul (Bigint.mul (Bigint.mul n a) b) 25Z} = () in
    ())

let rec (limits_fall @ total) (far : {far : int | 25 <= far}) (i : {i : int | 0 <= i && i <= 29}) (j : {j : int | i <= j && j <= 29}) :
    {u : unit | 0Z <= limit_29 far j && limit_29 far j <= limit_29 far i} =
  ghost_ (
    if i = j then begin
      limit_29_def far i; power_is_pow (Bigint.of_int far) (29 - i); power_is_pow 25Z i;
      Classes.power_grows 0Z (Bigint.of_int far) (29 - i); Classes.power_grows 0Z 25Z i;
      let a = power (Bigint.of_int far) (29 - i) in
      let b = power 25Z i in
      let _ : {u : unit | 0Z <= a && 0Z <= b && 0Z <= Bigint.mul a b} = () in
      ()
    end else begin
      limits_fall far i (j - 1); limits_are_even far (j - 1);
      let a = limit_29 far j in
      let b = limit_29 far (j - 1) in
      let n = Bigint.of_int far in
      let _ : {u : unit | Bigint.mul a n = Bigint.mul b 25Z && 25Z <= n && 0Z <= b} = () in
      if a < 0Z then begin let _ : {u : unit | Bigint.mul a n < 0Z} = () in () end
      else begin let _ : {u : unit | Bigint.mul a 25Z <= Bigint.mul a n} = () in () end
    end)
[@@decreases let j : int = j in let i : int = i in j - i]

let rec (power_rises @ total) (x : {x : Bigint.t | 0Z < x}) (y : {y : Bigint.t | x < y}) (e : {e : int | 1 <= e}) :
    {u : unit | 0Z < power x e && power x e < power y e} =
  ghost_ (power_def x e; power_def y e;
    if e = 1 then begin power_def x 0; power_def y 0 end else begin
      power_rises x y (e - 1);
      let p = power x (e - 1) in
      let q = power y (e - 1) in
      let _ : {u : unit | 0Z < Bigint.mul x p && Bigint.mul x p < Bigint.mul x q && Bigint.mul x q < Bigint.mul y q} = () in
      ()
    end)
[@@decreases let e : int = e in e]

let (reaches_is @ total) (far : int) (i : {i : int | 0 <= i && i <= 29}) (d : int) :
    {u : unit | reaches far i d = (limit_29 far i <= pow (Bigint.of_int d) 29)} =
  ghost_ (reaches_def far i d; limit_29_def far i; power_is_pow (Bigint.of_int d) 29; power_is_pow (Bigint.of_int far) (29 - i); power_is_pow 25Z i)

(* The class of the definition is the one between whose limits the distance lies. *)
let (class_says @ total) (far : {far : int | 25 <= far}) (d : {d : int | 25 <= d}) (c : cls) : {u : unit | (class_of far d = c) = in_class far d c} =
  ghost_ (class_of_def far d; in_class_def far d c; Classes.class_range far d;
    let k = class_of far d in
    limits_are_even far 0;
    power_is_pow (Bigint.of_int d) 29; power_is_pow (Bigint.of_int far) 29;
    (if c = 1 then () else begin reaches_is far (c - 1) d; limits_fall far 0 (c - 2) end);
    if far <= d then Classes.power_grows (Bigint.of_int far) (Bigint.of_int d) 29
    else begin
      power_rises (Bigint.of_int d) (Bigint.of_int far) 29;
      Classes.class_is_first far d (if 2 <= c && c < k then c - 1 else if 3 <= k then k - 2 else 29);
      reaches_is far (k - 1) d; reaches_is far (k - 2) d;
      if k < c then limits_fall far (k - 1) (c - 2) else ()
    end)

(* {1 The inputs} *)

(* What section 2 says of a state and its distance, and of a pixel. *)
let[@def] year_says (state : int) (d : int) =
  -1 <= state && state <= 1 && (state <> 0 || d = 0) && (state <> 1 || (25 <= d && d <= 100_000))

let[@def] pixel_says (m : maps) (i : int) =
  0 <= item m.inside i && item m.inside i <= 1
  && (item m.inside i = 0
      || (0 <= item m.division i && item m.division i < 1_000
          && year_says (item m.s1 i) (item m.d1 i) && year_says (item m.s2 i) (item m.d2 i) && year_says (item m.s3 i) (item m.d3 i)))

(* The limits that are not of one pixel. The last year is at most 100 after the first. *)
let[@def] frame_says (m : maps) =
  let n = Iarray.length m.inside in
  0 < n && n <= 4_096 * 4_096
  && m.year1 < m.year2 && m.year2 < m.year3 && m.year3 <= Bigint.add m.year1 100Z
  && (m.gap = 0 || m.gap = 1 || m.gap = 2) && 0 < m.ahead && m.ahead < 101

let (one_pixel_says @ total) (m : maps) (i : int) : {u : unit | pixel_fits m i (item m.inside i) = pixel_says m i} =
  ghost_ (pixel_fits_def m i (item m.inside i); pixel_says_def m i;
    year_fits_def (item m.s1 i) (item m.d1 i); year_fits_def (item m.s2 i) (item m.d2 i); year_fits_def (item m.s3 i) (item m.d3 i);
    year_says_def (item m.s1 i) (item m.d1 i); year_says_def (item m.s2 i) (item m.d2 i); year_says_def (item m.s3 i) (item m.d3 i))

(* The type [input] asks for eight columns of one length, and for nothing else. So every pixel has
   its own entry in each column, and no entry is left over. *)
let[@def] one_length (n : int) (m : maps) =
  let same (c : column) = Iarray.length c = n in
  same m.inside && same m.division && same m.s1 && same m.s2 && same m.s3 && same m.d1 && same m.d2 && same m.d3

let (input_says @ total) (m : input) : {u : unit | one_length (Iarray.length m.inside) m} = ghost_ (one_length_def (Iarray.length m.inside) m)

let (input_when @ total) (n : int) (m : {m : maps | one_length n m}) : {i : input | (let t : maps = i in t === m)} = ghost_ (one_length_def n m); m

(* An input that is not refused is within section 2, at every pixel ... *)
let (valid_says @ total) (m : {m : maps | valid m}) (i : {i : int | 0 <= i && i < size m}) : {u : unit | frame_says m && pixel_says m i} =
  ghost_ (valid_def m; years_fit_def m.year1 m.year2 m.year3; frame_says_def m; Threshold.fits m i; one_pixel_says m i)

(* ... and one that is within it is not refused. [each] shows it for every pixel. *)
let (valid_when @ total) (m : {m : maps | frame_says m}) (each : ((i : {i : int | 0 <= i && i < size m}) -> {u : unit | pixel_says m i}) @ total) :
    {u : unit | valid m} =
  ghost_ (valid_def m; years_fit_def m.year1 m.year2 m.year3; frame_says_def m;
    Fill.every_from (pixel_fits m) m.inside 0 (size m) (fun i ->
      each i; one_pixel_says m i; Vox_iarray.at_get m.inside i; item_def m.inside i))

(* A refused input has a limit that is not met, or a pixel that is wrong: this one. *)
let rec (wrong_from @ total) (m : maps) (i : {i : int | 0 <= i && i <= size m && not (Fill.every (pixel_fits m) m.inside i (size m))}) :
    {j : int | i <= j && j < size m && not (pixel_says m j)} =
  ghost_ (Fill.every_def (pixel_fits m) m.inside i (size m));
  ghost_ (one_pixel_says m i; Vox_iarray.at_outside m.inside i);
  let v = get m.inside i in
  ghost_ (if i < size m then begin Vox_iarray.at_get m.inside i; item_def m.inside i end else ());
  if Threshold.pixel_ok m i v then wrong_from m (i + 1) else i
[@@decreases let i : int = i in size m - i]

let (refused_input @ total) (m : {m : maps | frame_says m && not (valid m)}) : {j : int | 0 <= j && j < size m && not (pixel_says m j)} =
  ghost_ (valid_def m; years_fit_def m.year1 m.year2 m.year3; frame_says_def m);
  wrong_from m 0

(* {1 Losses, the three statuses and the amounts} *)

(* Forest in the first year and none in the third; forest in the second and none in the third. *)
let[@def] gone_13 : maps @ immutable total -> (int -> bool) @ total stateless = fun m i -> item m.inside i = 1 && item m.s1 i = 1 && item m.s3 i = 0
let[@def] gone_23 : maps @ immutable total -> (int -> bool) @ total stateless = fun m i -> item m.inside i = 1 && item m.s2 i = 1 && item m.s3 i = 0

let rec (losses_13 @ total) (m : maps) (n : {n : int | 0 <= n}) : {u : unit | losses m.inside m.s1 m.s3 n = how_many (gone_13 m) n} =
  ghost_ (losses_def m.inside m.s1 m.s3 n; how_many_def (gone_13 m) n;
    if n = 0 then () else begin
      lost_def m.inside m.s1 m.s3 (n - 1); counted_def m.inside m.s1 m.s3 (n - 1); gone_13_def m (n - 1); losses_13 m (n - 1) end)
[@@decreases let n : int = n in n]

let rec (losses_23 @ total) (m : maps) (n : {n : int | 0 <= n}) : {u : unit | losses m.inside m.s2 m.s3 n = how_many (gone_23 m) n} =
  ghost_ (losses_def m.inside m.s2 m.s3 n; how_many_def (gone_23 m) n;
    if n = 0 then () else begin
      lost_def m.inside m.s2 m.s3 (n - 1); counted_def m.inside m.s2 m.s3 (n - 1); gone_23_def m (n - 1); losses_23 m (n - 1) end)
[@@decreases let n : int = n in n]

(* Which status there is, in both directions. [valid_says] and [valid_when] say what [valid] is. *)
let (status_says @ total) (m : maps) (r : {r : result | is_result m r}) :
    {u : unit | match r with
      | Bad_input -> not (valid m)
      | No_loss -> valid m && how_many (gone_13 m) (size m) = 0
      | Risk _ -> valid m && 1 <= how_many (gone_13 m) (size m)} =
  ghost_ (is_result_def m r; losses_13 m (size m); number_range (gone_13 m) (size m))

(* 25 m are 25,000 mm. *)
let[@def] amounts_say_that (m : maps) (w : whole) =
    Bigint.of_int w.test.total = Bigint.mul (Bigint.mul 25_000Z 25_000Z) (Bigint.of_int (how_many (gone_23 m) (size m)))
      && (let years = Bigint.sub m.year3 m.year1 in
        let all = Bigint.mul (Bigint.mul (Bigint.mul 25_000Z 25_000Z) (Bigint.of_int m.ahead)) (Bigint.of_int (how_many (gone_13 m) (size m))) in
        let t = Bigint.of_int w.application.total in
        Bigint.mul t years <= all && all < Bigint.mul (Bigint.add t 1Z) years)

let (amounts_say @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) :
    {u : unit | amounts_say_that m w} =
  ghost_ (amounts_say_that_def m w; is_result_def m (Risk w); valid_def m; years_fit_def m.year1 m.year2 m.year3; losses_13 m (size m); losses_23 m (size m);
    number_range (gone_23 m) (size m); number_range (gone_13 m) (size m); is_seen_def m w.test.total; is_expected_def m w.application.total;
    let years = Bigint.sub m.year3 m.year1 in
    let all = Bigint.mul (Bigint.mul 625_000_000Z (Bigint.of_int m.ahead)) (Bigint.of_int (how_many (gone_13 m) (size m))) in
    let t = Bigint.of_int w.application.total in
    let _ : {u : unit | 0Z < years} = () in
    let _ : {u : unit | t = Bigint.div all years} = () in
    let _ : {u : unit | Bigint.mul t years <= all && all < Bigint.add (Bigint.mul t years) years} = () in
    ())

(* {1 The threshold} *)

(* Lost from the first year to the third, at less than [x] metres. *)
let[@def] gone_nearer : maps @ immutable total -> (int -> (int -> bool) @ total stateless) @ total stateless = fun m x i ->
  item m.inside i = 1 && item m.s1 i = 1 && item m.s3 i = 0 && item m.d1 i < x

let rec (bins_are_nearer @ total) (m : {m : maps | valid m}) (low : {low : int | low = least m (size m) && 25 <= low && low <= 100_000}) (k : {k : int | 0 <= k && k <= 4_000})
    (n : {n : int | 0 <= n && n <= size m}) :
    {u : unit | By_key.with_key ((bin m) low) By_key.one k n = how_many ((gone_nearer m) (low + 25 * k)) n} =
  ghost_ (By_key.with_key_def ((bin m) low) By_key.one k n; how_many_def ((gone_nearer m) (low + 25 * k)) n;
    if n = 0 then () else begin
      let i = n - 1 in
      By_key.one_def i; gone_nearer_def m (low + 25 * k) i; bin_def m low i; lost_in_all_def m i;
      lost_def m.inside m.s1 m.s3 i; counted_def m.inside m.s1 m.s3 i;
      (if lost_in_all m i then begin Threshold.least_below m (size m) i; Threshold.lost_distance m i end else ());
      bins_are_nearer m low k i
    end)
[@@decreases let n : int = n in n]

(* N in the words of the figures: it is 12 m and a whole number of bins of 25 m above [low]; at most
   one loss in 200 is at 13 m or more beyond it; and more than that would be when the last bin of
   25 m were left out. *)
let[@def] threshold_says_that (m : maps) (w : whole) =
    (let t = w.threshold in
      let all = how_many (gone_13 m) (size m) in
      t.far = t.low + 25 * t.k + 12 && 0 <= t.k && t.k < 4_000
      && 200 * (all - how_many ((gone_nearer m) (t.far + 13)) (size m)) <= all
      && (t.k = 0 || 200 * (all - how_many ((gone_nearer m) (t.far - 12)) (size m)) > all))

let (threshold_says @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) :
    {u : unit | threshold_says_that m w} =
  ghost_ (threshold_says_that_def m w; is_result_def m (Risk w); valid_def m; let t = w.threshold in
    is_threshold_def m t; losses_13 m (size m); number_range (gone_13 m) (size m); Laws.threshold_range m t;
    Threshold.least_range m (size m);
    number_range ((gone_nearer m) (t.far + 13)) (size m); number_range ((gone_nearer m) (t.far - 12)) (size m);
    enough_def m t.low t.k; up_to_def m t.low t.k; By_key.kept ((bin m) t.low) By_key.one (t.k + 1) (size m); bins_are_nearer m t.low (t.k + 1) (size m);
    if t.k = 0 then () else begin
      none_before_def m t.low t.k; enough_def m t.low (t.k - 1); up_to_def m t.low (t.k - 1);
      By_key.kept ((bin m) t.low) By_key.one t.k (size m); bins_are_nearer m t.low t.k (size m)
    end)

(* [low] is the distance of a lost pixel, and no lost pixel is nearer. *)
let (low_says @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (j : {j : int | 0 <= j && j < size m && (gone_13 m) j}) :
    {i : int | 0 <= i && i < size m && (gone_13 m) i && item m.d1 i = w.threshold.low && w.threshold.low <= item m.d1 j} =
  ghost_ (is_result_def m (Risk w); is_threshold_def m w.threshold; gone_13_def m j; lost_in_all_def m j; lost_def m.inside m.s1 m.s3 j; counted_def m.inside m.s1 m.s3 j;
    Threshold.least_below m (size m) j);
  let i = Meaning.least_place m (Iarray.length m.inside) in
  ghost_ (gone_13_def m i; lost_in_all_def m i; lost_def m.inside m.s1 m.s3 i; counted_def m.inside m.s1 m.s3 i);
  i

(* {1 The counts of the two stages}

   The figures of a stage are [all_of], [lost_of] and [pixels_of] for a region, and [class_all] and
   [class_lost] for a class. Here each is the number of pixels that the rule asks for, with the
   columns of the input written out: year 1 to 2 for the test, 1 to 3 for the application. *)

(* test *)
let[@def] test_counted : maps @ immutable total -> (int -> (int -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless) @ total stateless = fun m far c g i ->
  item m.inside i = 1 && item m.s1 i = 1 && 0 <= item m.s2 i && item m.division i = g && in_class far (item m.d1 i) c
let[@def] test_counted_class : maps @ immutable total -> (int -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless = fun m far c i ->
  item m.inside i = 1 && item m.s1 i = 1 && 0 <= item m.s2 i && in_class far (item m.d1 i) c
let[@def] test_lost : maps @ immutable total -> (int -> (int -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless) @ total stateless = fun m far c g i ->
  item m.inside i = 1 && item m.s1 i = 1 && item m.s2 i = 0 && item m.division i = g && in_class far (item m.d1 i) c
let[@def] test_lost_class : maps @ immutable total -> (int -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless = fun m far c i ->
  item m.inside i = 1 && item m.s1 i = 1 && item m.s2 i = 0 && in_class far (item m.d1 i) c
let[@def] test_forest : maps @ immutable total -> (int -> (int -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless) @ total stateless = fun m far c g i ->
  item m.inside i = 1 && item m.s2 i = 1 && item m.division i = g && in_class far (item m.d2 i) c

(* application *)
let[@def] application_counted : maps @ immutable total -> (int -> (int -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless) @ total stateless = fun m far c g i ->
  item m.inside i = 1 && item m.s1 i = 1 && 0 <= item m.s3 i && item m.division i = g && in_class far (item m.d1 i) c
let[@def] application_counted_class : maps @ immutable total -> (int -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless = fun m far c i ->
  item m.inside i = 1 && item m.s1 i = 1 && 0 <= item m.s3 i && in_class far (item m.d1 i) c
let[@def] application_lost : maps @ immutable total -> (int -> (int -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless) @ total stateless = fun m far c g i ->
  item m.inside i = 1 && item m.s1 i = 1 && item m.s3 i = 0 && item m.division i = g && in_class far (item m.d1 i) c
let[@def] application_lost_class : maps @ immutable total -> (int -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless = fun m far c i ->
  item m.inside i = 1 && item m.s1 i = 1 && item m.s3 i = 0 && in_class far (item m.d1 i) c
let[@def] application_forest : maps @ immutable total -> (int -> (int -> (int -> (int -> bool) @ total stateless) @ total stateless) @ total stateless) @ total stateless = fun m far c g i ->
  item m.inside i = 1 && item m.s3 i = 1 && item m.division i = g && in_class far (item m.d3 i) c

let rec (class_span @ total) (s : stage) (c : cls) (g : {g : int | 0 <= g && g <= 1000}) :
    {u : unit | (let n = Iarray.length s.within in let from = 1000 * (c - 1) in
      class_all s c g = By_key.all_keys (learnt s) By_key.one (from + g) n - By_key.all_keys (learnt s) By_key.one from n
      && class_lost s c g = By_key.all_keys (learnt s) (loss s) (from + g) n - By_key.all_keys (learnt s) (loss s) from n)} =
  ghost_ (let n = Iarray.length s.within in let from = 1000 * (c - 1) in
    class_all_def s c g; class_lost_def s c g;
    if g = 0 then () else begin
      By_key.all_keys_def (learnt s) By_key.one (from + g) n; By_key.all_keys_def (learnt s) (loss s) (from + g) n;
      number_def c (g - 1); all_of_def s (number c (g - 1)); lost_of_def s (number c (g - 1)); By_key.count_def (learnt s) (number c (g - 1)) n;
      class_span s c (g - 1)
    end)
[@@decreases let g : int = g in g]

let rec (span_is_number @ total) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless) (low : int) (high : {h : int | low <= h}) (f : (int -> bool) @ total stateless) (n : {n : int | 0 <= n})
    (same : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | (if 0 <= key i && low <= key i && key i < high then value i else 0) = (if f i then 1 else 0)}) @ total) :
    {u : unit | By_key.with_key key value high n - By_key.with_key key value low n = how_many f n} =
  ghost_ (how_many_def f n; By_key.with_key_def key value high n; By_key.with_key_def key value low n;
    if n = 0 then () else begin same (n - 1); span_is_number key value low high f (n - 1) (fun i -> same i) end)
[@@decreases let n : int = n in n]

type distance_n = {far : int | 25 <= far && far <= 200_000}

(* Which region a pixel counts for, and that it is class [c] exactly when the distance is. *)
let (test_pixel @ total) (m : {m : maps | valid m}) (far : distance_n) (t : int) (c : cls) (g : {g : int | 0 <= g && g <= 999}) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | (let s = test_stage m far t in
      (learnt s i = number c g) = ((((test_counted m) far) c) g) i
      && (loss s i = 1) = (counted m.inside m.s1 m.s2 i && item m.s2 i = 0) && 0 <= loss s i && loss s i <= 1
      && ((((test_lost m) far) c) g) i = (((((test_counted m) far) c) g) i && loss s i = 1)
      && ((((test_forest m) far) c) g) i = (place s i = number c g)
      && (((test_counted_class m) far) c) i = (1000 * (c - 1) <= learnt s i && learnt s i < 1000 * c && 0 <= learnt s i)
      && (((test_lost_class m) far) c) i = ((((test_counted_class m) far) c) i && loss s i = 1))} =
  ghost_ (let s = test_stage m far t in
    test_stage_def m far t; Risk.clean_pixel m i; valid_says m i; pixel_says_def m i; year_says_def (item m.s2 i) (item m.d2 i);
    learnt_def s i; loss_def s i; place_def s i; lost_def m.inside m.s1 m.s2 i; counted_def m.inside m.s1 m.s2 i;
    test_counted_def m far c g i; test_lost_def m far c g i; test_forest_def m far c g i; test_counted_class_def m far c i; test_lost_class_def m far c i;
    let a = item m.d1 i in
    let b = item m.d2 i in
    Classes.class_range far a; Classes.class_range far b;
    number_def c g; number_def (class_of far a) (item m.division i); number_def (class_of far b) (item m.division i);
    (if 25 <= a then class_says far a c else ()); (if 25 <= b then class_says far b c else ()))

let (test_figures @ total) (m : {m : maps | valid m}) (far : distance_n) (t : int) (c : cls) (g : {g : int | 0 <= g && g <= 999}) :
    {u : unit | (let s = test_stage m far t in let r = number c g in let n = size m in
      all_of s r = how_many ((((test_counted m) far) c) g) n
      && lost_of s r = how_many ((((test_lost m) far) c) g) n
      && pixels_of s r = how_many ((((test_forest m) far) c) g) n
      && class_all s c 1000 = how_many (((test_counted_class m) far) c) n
      && class_lost s c 1000 = how_many (((test_lost_class m) far) c) n)} =
  ghost_ (let s = test_stage m far t in let r = number c g in let n = size m in
    test_stage_def m far t;
    all_of_def s r; lost_of_def s r; pixels_of_def s r; By_key.count_def (learnt s) r n; By_key.count_def (place s) r n;
    sum_is_number (learnt s) By_key.one r ((((test_counted m) far) c) g) n (fun i -> By_key.one_def i; test_pixel m far t c g i);
    sum_is_number (learnt s) (loss s) r ((((test_lost m) far) c) g) n (fun i -> test_pixel m far t c g i);
    sum_is_number (place s) By_key.one r ((((test_forest m) far) c) g) n (fun i -> By_key.one_def i; test_pixel m far t c g i);
    let low = 1000 * (c - 1) in
    let high = 1000 * c in
    class_span s c 1000;
    By_key.kept (learnt s) By_key.one high n; By_key.kept (learnt s) By_key.one low n; By_key.kept (learnt s) (loss s) high n; By_key.kept (learnt s) (loss s) low n;
    span_is_number (learnt s) By_key.one low high (((test_counted_class m) far) c) n (fun i -> By_key.one_def i; test_pixel m far t c g i);
    span_is_number (learnt s) (loss s) low high (((test_lost_class m) far) c) n (fun i -> test_pixel m far t c g i))

(* Which region a pixel counts for, and that it is class [c] exactly when the distance is. *)
let (application_pixel @ total) (m : {m : maps | valid m}) (far : distance_n) (t : int) (c : cls) (g : {g : int | 0 <= g && g <= 999}) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | (let s = application_stage m far t in
      (learnt s i = number c g) = ((((application_counted m) far) c) g) i
      && (loss s i = 1) = (counted m.inside m.s1 m.s3 i && item m.s3 i = 0) && 0 <= loss s i && loss s i <= 1
      && ((((application_lost m) far) c) g) i = (((((application_counted m) far) c) g) i && loss s i = 1)
      && ((((application_forest m) far) c) g) i = (place s i = number c g)
      && (((application_counted_class m) far) c) i = (1000 * (c - 1) <= learnt s i && learnt s i < 1000 * c && 0 <= learnt s i)
      && (((application_lost_class m) far) c) i = ((((application_counted_class m) far) c) i && loss s i = 1))} =
  ghost_ (let s = application_stage m far t in
    application_stage_def m far t; Risk.clean_pixel m i; valid_says m i; pixel_says_def m i; year_says_def (item m.s3 i) (item m.d3 i);
    learnt_def s i; loss_def s i; place_def s i; lost_def m.inside m.s1 m.s3 i; counted_def m.inside m.s1 m.s3 i;
    application_counted_def m far c g i; application_lost_def m far c g i; application_forest_def m far c g i; application_counted_class_def m far c i; application_lost_class_def m far c i;
    let a = item m.d1 i in
    let b = item m.d3 i in
    Classes.class_range far a; Classes.class_range far b;
    number_def c g; number_def (class_of far a) (item m.division i); number_def (class_of far b) (item m.division i);
    (if 25 <= a then class_says far a c else ()); (if 25 <= b then class_says far b c else ()))

let (application_figures @ total) (m : {m : maps | valid m}) (far : distance_n) (t : int) (c : cls) (g : {g : int | 0 <= g && g <= 999}) :
    {u : unit | (let s = application_stage m far t in let r = number c g in let n = size m in
      all_of s r = how_many ((((application_counted m) far) c) g) n
      && lost_of s r = how_many ((((application_lost m) far) c) g) n
      && pixels_of s r = how_many ((((application_forest m) far) c) g) n
      && class_all s c 1000 = how_many (((application_counted_class m) far) c) n
      && class_lost s c 1000 = how_many (((application_lost_class m) far) c) n)} =
  ghost_ (let s = application_stage m far t in let r = number c g in let n = size m in
    application_stage_def m far t;
    all_of_def s r; lost_of_def s r; pixels_of_def s r; By_key.count_def (learnt s) r n; By_key.count_def (place s) r n;
    sum_is_number (learnt s) By_key.one r ((((application_counted m) far) c) g) n (fun i -> By_key.one_def i; application_pixel m far t c g i);
    sum_is_number (learnt s) (loss s) r ((((application_lost m) far) c) g) n (fun i -> application_pixel m far t c g i);
    sum_is_number (place s) By_key.one r ((((application_forest m) far) c) g) n (fun i -> By_key.one_def i; application_pixel m far t c g i);
    let low = 1000 * (c - 1) in
    let high = 1000 * c in
    class_span s c 1000;
    By_key.kept (learnt s) By_key.one high n; By_key.kept (learnt s) By_key.one low n; By_key.kept (learnt s) (loss s) high n; By_key.kept (learnt s) (loss s) low n;
    span_is_number (learnt s) By_key.one low high (((application_counted_class m) far) c) n (fun i -> By_key.one_def i; application_pixel m far t c g i);
    span_is_number (learnt s) (loss s) low high (((application_lost_class m) far) c) n (fun i -> application_pixel m far t c g i))

