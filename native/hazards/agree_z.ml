(* Step 1 in the words of plain.ml: the sums over years, the spread as pairs, and z against every fraction. *)
open Spec
open Questions
open Plain

let rec (same_value @ total) (l : int list) (t : {t : int | 1 <= t}) : {u : unit | value l t = year l t} =
  gone_is (); value_def l t; year_def l t; match l with [] -> () | _ :: later -> if t = 1 then () else same_value later (t - 1)

(* {1 Sums} *)

type few = {n : int | 0 <= n && n <= 61}

let rec (value_good @ total) (low : int) (high : int) (l : {l : int list | within low high l}) (t : int) : {u : unit | value l t = -1_000_000_000_000 || (low <= value l t && value l t <= high)} =
  gone_is (); value_def l t; within_def low high l; match l with [] -> () | _ :: later -> value_good low high later (t - 1)

let rec (no_value @ total) (l : int list) (n : {n : few | has_length l n}) (t : {t : int | n < t}) : {u : unit | value l t = -1_000_000_000_000} =
  value_def l t; has_length_def l n; match l with [] -> () | _ :: later -> no_value later (n - 1) (t - 1)

let rec (nothing @ total) (l : int list) (t : int) (a : int) (b : {b : int | b < a}) : {u : unit | count_in l t a b = 0 && sum_in l t a b = 0 && squares_in l t a b = 0Z} =
  gone_is (); count_in_def l t a b; sum_in_def l t a b; squares_in_def l t a b; match l with [] -> () | _ :: later -> nothing later (t + 1) a b

(* Without the last year. *)
let rec (last_year @ total) (l : int list) (n : {n : few | has_length l n && within 0 10_000_000 l}) (t : {t : int | 1 <= t && t <= 1000 - n}) (a : {a : int | 1 <= a}) (b : {b : int | a <= b && b <= 1000}) :
    {u : unit | let x = if t <= b then value l (b - t + 1) else -1_000_000_000_000 in
      count_in l t a b = count_in l t a (b - 1) + (if missing x then 0 else 1) && sum_in l t a b = sum_in l t a (b - 1) + (if missing x then 0 else x)
      && squares_in l t a b = Bigint.add (squares_in l t a (b - 1)) (if missing x then 0Z else Bigint.mul (Bigint.of_int x) (Bigint.of_int x))
      && 0 <= count_in l t a b && count_in l t a b <= n && 0 <= sum_in l t a b && sum_in l t a b <= 10_000_000 * n
      && 0 <= count_in l t a (b - 1) && count_in l t a (b - 1) <= n && 0 <= sum_in l t a (b - 1) && sum_in l t a (b - 1) <= 10_000_000 * n} =
  gone_is (); count_in_def l t a b; sum_in_def l t a b; squares_in_def l t a b; count_in_def l t a (b - 1); sum_in_def l t a (b - 1); squares_in_def l t a (b - 1);
  has_length_def l n; within_def 0 10_000_000 l; value_def l (b - t + 1);
  match l with [] -> () | _ :: later -> last_year later (n - 1) (t + 1) a b

let[@def] rec squared (l : int list) : Bigint.t = match l with [] -> 0Z | x :: later -> Bigint.add (Bigint.mul (Bigint.of_int x) (Bigint.of_int x)) (squared later)

let rec (moments @ total) (l : int list) (n : {n : few | has_length l n && within 0 10_000_000 l}) (a : {a : int | 1 <= a}) (b : {b : int | b <= 100}) :
    {u : unit | let k = known l a b in Bigint.of_int (count_in l 1 a b) = number k && Bigint.of_int (sum_in l 1 a b) = added k && squares_in l 1 a b = squared k} =
  let k = known l a b in
  known_def l a b; number_def k; added_def k; squared_def k;
  if b < a then nothing l 1 a b else begin last_year l n 1 a b; moments l n a (b - 1) end
[@@decreases let a : int = a in let b : int = b in if a <= b then b - a + 1 else 0]

(* 1 for [Hit], 2 for [Usual], 3 for [Between] and 0 for [Nothing_known]. *)
let[@def] same_kind (k : int) (y : year) = match y with Nothing_known -> k = 0 | Hit -> k = 1 | Usual -> k = 2 | Between -> k = 3

type good = {p : pixel | fault p = 0 && has_length p.index p.years}
type rain = {p : good | p.way = 0}   (* and fire *)

let (good_index @ total) (p : rain) :
    {u : unit | within 0 10_000_000 p.index && 1 <= p.years && p.years <= 60 && 1 <= p.start && p.start <= p.stop && p.stop <= p.years && (p.spread = 0 || p.spread = 1) && 1 <= p.edge && p.edge <= 10_000} =
  fault_def p; index_good_def p.way p.index; flag_def p.spread; edge_good_def p.way p.edge

open Bigint
let rec (far_is @ total) (x : int) (l : int list) :
    {u : unit | let v = of_int x in far x l = number l * (v * v) - 2Z * (v * added l) + squared l} = ghost_ (
  far_def x l; number_def l; added_def l; squared_def l;
  match l with
  | [] -> ()
  | y :: later ->
    far_is x later;
    let v = of_int x in let w = of_int y in let n = number later in let s = added later in
    let _ : {u : unit | (v - w) * (v - w) = v * v - 2Z * (v * w) + w * w} = () in
    let _ : {u : unit | (1Z + n) * (v * v) = v * v + n * (v * v)} = () in
    let _ : {u : unit | v * (w + s) = v * w + v * s} = () in ())

let rec (pairs_are @ total) (l : int list) : {u : unit | pairs l = number l * squared l - added l * added l} = ghost_ (
  pairs_def l; number_def l; added_def l; squared_def l;
  match l with
  | [] -> ()
  | x :: later ->
    pairs_are later; far_is x later;
    let v = of_int x in let n = number later in let s = added later in let q = squared later in
    let _ : {u : unit | (1Z + n) * (v * v + q) = v * v + q + n * (v * v) + n * q} = () in
    let _ : {u : unit | (v + s) * (v + s) = v * v + 2Z * (v * s) + s * s} = () in ())

let rec (pairs_positive @ total) (l : int list) : {u : unit | Bigint.( <= ) 0Z (pairs l) && Bigint.( <= ) 0Z (number l) && (match l with [] | [_] -> pairs l = 0Z | _ -> Bigint.( <= ) 2Z (number l)) && (match l with [] -> true | _ -> Bigint.( <= ) 1Z (number l))} =
  let rec (far_positive @ total) (x : int) (l : int list) : {u : unit | Bigint.( <= ) 0Z (far x l)} =
    far_def x l; match l with [] -> () | y :: later -> Zscore.not_negative (Bigint.sub (Bigint.of_int x) (Bigint.of_int y)); far_positive x later in
  pairs_def l; number_def l;
  match l with [] -> () | x :: later -> pairs_positive later; far_positive x later; far_def x later; number_def later; pairs_def later

(* {1 The scale} *)

let[@def] same_scale (p : pixel) (z : Zscore.scale) =
  let l = known p.index p.start p.stop in
  z.n = number l && z.s = added l && (if pairs l = 0Z then not (Zscore.is_scale z) else Zscore.is_scale z && z.top = narrow p.spread l && z.bottom = wide p.spread l && 1Z <= z.top && z.top <= z.bottom)

let (scale_is @ total) (p : rain) : {u : unit | same_scale p (scale p)} = ghost_ (
  good_index p;
  let l = known p.index p.start p.stop in
  moments p.index p.years p.start p.stop; pairs_are l; pairs_positive l; scale_def p; Zscore.is_scale_def (scale p); same_scale_def p (scale p);
  narrow_def p.spread l; wide_def p.spread l;
  let n = number l in let d = pairs l in
  number_def l; pairs_def l;
  if 1Z <= d then begin Zscore.larger n 1Z d; Zscore.larger d 1Z n; () end else ())

(* The distance of a value is within the numbers that [Zscore.thousandths] takes. *)
let rec (added_small @ total) (l : int list) (a : {a : int | Stdlib.( <= ) 1 a}) (b : {b : int | Stdlib.( <= ) b 60 && within 0 10_000_000 l}) :
    {u : unit | let k = known l a b in 0Z <= number k && 0Z <= added k && added k <= 10_000_000Z * number k && (if Stdlib.( < ) b a then number k = 0Z else number k <= of_int b - of_int a + 1Z)} =
  let k = known l a b in
  known_def l a b; number_def k; added_def k; value_good 0 10_000_000 l b;
  if Stdlib.( < ) b a then () else added_small l a (Stdlib.( - ) b 1)
[@@decreases let a : int = a in let b : int = b in if Stdlib.( <= ) a b then Stdlib.( + ) (Stdlib.( - ) b a) 1 else 0]

let (apart_small @ total) (p : rain) (x : {x : int | Stdlib.( <= ) 0 x && Stdlib.( <= ) x 10_000_000}) :
    {u : unit | let d = apart (known p.index p.start p.stop) x in -900_000_000Z <= d && d <= 900_000_000Z} = ghost_ (
  good_index p; let l = known p.index p.start p.stop in added_small p.index p.start p.stop; apart_def l x;
  Zscore.larger (number l) 0Z (of_int x); Zscore.larger (number l) (of_int x) 10_000_000Z)

(* {1 Fractions}  From a a p < b b q and u u q <= v v p: a u < b v. *)

let (product_squares @ total) (a : t) (u : t) (p : t) : {u' : unit | a * u * (a * u) * p = a * a * (u * u * p) && a * u * (a * u) * p = u * u * (a * a * p)} =
  let _ : {w : unit | a * u * (a * u) = a * a * (u * u)} = () in ()

type whole = Zscore.whole

let (across @ total) (a : whole) (p : {p : t | 0Z < p}) (b : whole) (q : {q : t | 0Z < q && a * a * p <= b * b * q}) (u : whole) (v : {v : t | 0Z < v && u * u * q <= v * v * p}) :
    {w : unit | a * u <= b * v && (a * a * p = b * b * q || a * u < b * v)} = ghost_ (
  let _ : {w : unit | 0Z <= a * u && 0Z <= b * v} = Zscore.larger a 0Z u; Zscore.larger b 0Z v in
  Zscore.not_negative a; Zscore.not_negative v;
  Zscore.larger (a * a) (u * u * q) (v * v * p); Zscore.larger (v * v) (a * a * p) (b * b * q);
  product_squares a u q; product_squares a v p; product_squares b v q;
  let left = a * u * (a * u) in let right = b * v * (b * v) in
  let _ : {w : unit | left * q <= right * q} = () in
  (if a * a * p = b * b * q then () else Zscore.squares_grow 0Z v; if a * a * p < b * b * q then Zscore.strictly (v * v) (a * a * p) (b * b * q) else ());
  if b * v < a * u then begin Zscore.squares_grow (b * v) (a * u); Zscore.strictly q right left end
  else if b * v = a * u then () else ())

(* {1 The kind of a year and its z} *)

let (scale_kind @ total) (p : rain) (x : {x : int | Stdlib.( <= ) 0 x && Stdlib.( <= ) x 10_000_000}) : {u : unit | same_kind (kind p (scale p) x) (year_is p x)} = ghost_ (
  gone_is (); good_index p; scale_is p; same_scale_def p (scale p); kind_def p (scale p) x; year_is_def p x; same_kind_def (kind p (scale p) x) (year_is p x);
  let l = known p.index p.start p.stop in let z = scale p in let d = apart l x in let e = of_int p.edge in
  apart_def l x; Zscore.away_def z x; Zscore.above_def z x p.edge; Zscore.between_def z x p.edge; Zscore.signed_def (1000Z * d);
  let _ : {u : unit | 1000Z * d * (1000Z * d) = 1_000_000Z * (d * d)} = () in
  if pairs l = 0Z then () else begin
    Zscore.not_negative d; Zscore.larger z.top 0Z (d * d); Zscore.not_negative e; Zscore.larger z.bottom 1Z (e * e); ()
  end)

(* The root of [bottom] / [top] is at least or at most [u] / [v]. *)
let (against_below @ total) (z : Zscore.scale) (x : int) (d : {d : t | d = Zscore.away z x}) (k : {k : int | Zscore.is_scale z && Zscore.rounds_to z x k}) (u : whole)
    (v : {v : t | 0Z < v && u * u * z.top <= v * v * z.bottom}) :
    {w : unit | (of_int k < 1Z || (2Z * of_int k - 1Z) * u <= 2000Z * d * v) && (-1Z < of_int k || (~- (2Z * of_int k) - 1Z) * u < ~- (2000Z * d) * v)} = ghost_ (
  Zscore.is_scale_def z; Zscore.rounds_to_def z x k;
  let i = of_int k in let low = 2Z * i - 1Z in let high = 2Z * i + 1Z in
  Zscore.signed_def (2000Z * d); Zscore.signed_def low; Zscore.signed_def high;
  if 1Z <= i then begin
    Zscore.not_negative low; Zscore.squares 1Z low; Zscore.larger z.bottom 1Z (low * low);
    if d < 0Z then begin Zscore.not_negative (2000Z * d); Zscore.larger z.top 0Z (2000Z * d * (2000Z * d)) end else across low z.bottom (2000Z * d) z.top u v
  end
  else if i <= -1Z then begin
    let far = ~- high in let e = ~- (2000Z * d) in
    let _ : {w : unit | high * high = far * far && 2000Z * d * (2000Z * d) = e * e} = () in
    Zscore.not_negative far; Zscore.larger z.bottom 0Z (far * far);
    if d < 0Z then across far z.bottom e z.top u v else begin Zscore.not_negative (2000Z * d); Zscore.larger z.top 0Z (2000Z * d * (2000Z * d)) end
  end
  else ())

let (against_above @ total) (z : Zscore.scale) (x : int) (d : {d : t | d = Zscore.away z x}) (k : {k : int | Zscore.is_scale z && Zscore.rounds_to z x k}) (u : whole)
    (v : {v : t | 0Z < v && v * v * z.bottom <= u * u * z.top}) :
    {w : unit | (of_int k < 0Z || 2000Z * d * v < (2Z * of_int k + 1Z) * u) && (0Z < of_int k || ~- (2000Z * d) * v <= (1Z - 2Z * of_int k) * u)} = ghost_ (
  Zscore.is_scale_def z; Zscore.rounds_to_def z x k;
  let i = of_int k in let low = 2Z * i - 1Z in let high = 2Z * i + 1Z in
  Zscore.signed_def (2000Z * d); Zscore.signed_def low; Zscore.signed_def high;
  Zscore.squares 1Z v; Zscore.larger z.bottom 1Z (v * v);
  let _ : {w : unit | 0Z < u} = if u = 0Z then () else () in
  (if 0Z <= d then () else Zscore.larger v (2000Z * d) 0Z);
  (if 0Z <= i then begin
    Zscore.strictly u 0Z high;
    if 0Z <= d then across (2000Z * d) z.top high z.bottom v u else ()
  end else ());
  if i <= 0Z then begin
    let far = ~- low in let e = ~- (2000Z * d) in
    let _ : {w : unit | low * low = far * far && 2000Z * d * (2000Z * d) = e * e} = () in
    Zscore.larger u 0Z far; Zscore.larger v 0Z (2000Z * d + (if d < 0Z then e else 0Z));
    if d < 0Z then across e z.top far z.bottom v u else Zscore.larger v 0Z (2000Z * d)
  end else ())

(* No z is the number for a missing value. *)
let (z_present @ total) (z : Zscore.scale) (x : int) (d : {d : t | d = Zscore.away z x && -900_000_000Z <= d && d <= 900_000_000Z}) (k : {k : int | Zscore.is_scale z && z.top <= z.bottom && Zscore.rounds_to z x k}) :
    {w : unit | not (missing k)} = ghost_ (
  if missing k then begin
    Zscore.is_scale_def z; Zscore.rounds_to_def z x k; Zscore.signed_def (2000Z * d); Zscore.signed_def (2Z * of_int k + 1Z);
    let e = if d < 0Z then ~- (2000Z * d) else 2000Z * d in
    let _ : {w : unit | 2000Z * d * (2000Z * d) = e * e} = () in
    Zscore.squares e 1_800_000_000_000Z; Zscore.not_negative e; Zscore.larger (e * e) z.top z.bottom; Zscore.larger z.bottom (e * e) (1_800_000_000_000Z * 1_800_000_000_000Z); Zscore.larger z.top 0Z (e * e)
  end else ())

let (z_law @ total) (p : good) (x : {x : int | Stdlib.( = ) x (-1_000_000_000_000) || Stdlib.( <> ) p.way 0 || (Stdlib.( <= ) 0 x && Stdlib.( <= ) x 10_000_000)}) (u : t) (v : t) :
    {w : unit | z_says p x (z_of (scale p) x) u v} = ghost_ (
  gone_is (); let z = scale p in let l = known p.index p.start p.stop in let d = apart l x in
  let k = z_of z x in
  z_of_def z x; z_says_def p x k u v; Zscore.is_scale_def z; scale_def p;
  if Stdlib.( <> ) p.way 0 then ()
  else begin
    scale_is p; same_scale_def p z;
    if missing x || pairs l = 0Z then ()
    else begin
      apart_def l x; Zscore.away_def z x; apart_small p x; Zscore.sane_def z x;
      z_near_def p d k u v; at_most_sd_def p u v; at_least_sd_def p u v;
      let k = Zscore.thousandths z x in z_present z x d k;
      (if at_most_sd p u v then against_below z x d k u v else ());
      if at_least_sd p u v then against_above z x d k u v else ()
    end
  end)
