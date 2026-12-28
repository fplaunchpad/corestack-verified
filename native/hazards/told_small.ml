(* The two short rules a second time, and what is refused, with limits as numbers. *)
open Spec
open Small_spec
open Questions
open Plain
open Plain_years
open Agree_z
open Agree_scores

(* {1 Refusals}  Reason [why] holds for a question; [t] is a year or month for the reasons that have one. *)

(* The list has [n] values, and value [t] is none of [low] to [high] and not missing. *)
let[@def] bad_value (l : int list) (n : int) (low : int) (high : int) (t : int) = 1 <= t && t <= n && not (missing (value l t)) && (value l t < low || high < value l t)

let[@def] pixel_wrong (p : pixel) (why : int) (t : int) =
  match why with
  | 3 -> p.years <= 0 || 61 <= p.years
  | 4 -> p.n_tree < p.years || p.years < p.n_tree
  | 5 -> p.n_green < p.years + 1 || p.years + 1 < p.n_green
  | 6 -> (match p.way with 0 | 1 | 2 | 3 -> false | _ -> true)
  | 7 -> (match p.way with
      | 0 -> p.edge <= 0 || 10_001 <= p.edge
      | 1 | 2 -> p.edge <= -100_000_001 || 100_000_001 <= p.edge
      | _ -> p.edge <= 0 || 100_000_001 <= p.edge)
  | 8 -> (match p.spread with 0 | 1 -> false | _ -> true)
  | 9 -> p.start <= 0 || p.stop < p.start || p.years < p.stop
  | 10 -> p.last <= 0 || p.years < p.last
  | 11 -> p.reach <= -1 || 11 <= p.reach
  | 12 -> (match p.fill with 0 | 1 -> false | _ -> true)
  | 13 -> (match p.latest with 0 | 1 -> false | _ -> true)
  | 14 -> (match p.always with 0 | 1 -> false | _ -> true)
  | 15 -> p.least <= 0 || 61 <= p.least
  | 16 -> (match p.way with 0 -> bad_value p.index p.years 0 10_000_000 t | _ -> bad_value p.index p.years (-100_000_000) 100_000_000 t)
  | 17 -> bad_value p.tree p.years 0 1 t
  | 18 -> bad_value p.green (p.years + 1) 0 1_000_000 t
  | _ -> false

let[@def] water_wrong (w : water) (why : int) (t : int) =
  match why with
  | 30 -> w.n_years <= 0 || 61 <= w.n_years
  | 31 -> w.n_rain - 6 <> 12 * w.n_years
  | 32 -> w.n_pet - 6 <> 12 * w.n_years
  | 33 -> bad_value w.rain w.n_rain 0 10_000_000 t
  | 34 -> bad_value w.pet w.n_pet 0 10_000_000 t
  | _ -> false

let[@def] fires_wrong (f : fires) (why : int) (t : int) =
  match why with
  | 40 -> f.n_power <= 0 || 61 <= f.n_power
  | 41 -> f.n_days < f.n_power || f.n_power < f.n_days
  | 42 -> (match f.blank with 0 | 1 -> false | _ -> true)
  | 43 -> bad_value f.power f.n_power 0 10_000_000 t
  | 44 -> bad_value f.days f.n_days 0 366 t
  | _ -> false

type long = {n : int | 0 <= n && n <= 1_000}

(* A list with a value outside the range has the place of one. *)
let rec (bad_place @ total) (low : int) (high : int) (l : {l : int list | not (within low high l)}) (n : {n : long | has_length l n}) : {t : int | bad_value l n low high t} =
  ghost_ (gone_is (); within_def low high l; has_length_def l n);
  match l with
  | [] -> 1
  | v :: later ->
    if v <> gone && (v < low || high < v) then begin ghost_ (value_def l 1; bad_value_def l n low high 1); 1 end
    else begin
      let t = bad_place low high later (n - 1) in
      ghost_ (bad_value_def later (n - 1) low high t; value_def l (t + 1); bad_value_def l n low high (t + 1)); t + 1
    end

let (none_bad @ total) (low : int) (high : int) (l : {l : int list | within low high l}) (n : int) (t : int) : {u : unit | not (bad_value l n low high t)} =
  bad_value_def l n low high t; value_good low high l t

let[@def] pixel_sizes (p : pixel) = has_length p.index p.years && has_length p.tree p.n_tree && has_length p.green p.n_green

(* The reason that is given holds, *)
let (pixel_reason @ total) (p : {p : pixel | fault p <> 0 && pixel_sizes p}) : {t : int | pixel_wrong p (fault p) t} =
  let why = fault p in
  ghost_ (fault_def p; pixel_sizes_def p; edge_good_def p.way p.edge; flag_def p.spread; flag_def p.fill; flag_def p.latest; flag_def p.always; index_good_def p.way p.index);
  let t = (if why = 16 then (if p.way = 0 then bad_place 0 10_000_000 p.index p.years else bad_place (-100_000_000) 100_000_000 p.index p.years)
    else if why = 17 then bad_place 0 1 p.tree p.years else if why = 18 then bad_place 0 1_000_000 p.green (p.years + 1) else 1) in
  ghost_ (pixel_wrong_def p why t); t

(* and none that stands before it. For an accepted pixel no reason holds at all. *)
let (pixel_first @ total) (p : pixel) (why : {w : int | fault p = 0 || w < fault p}) (t : int) : {u : unit | not (pixel_wrong p why t)} =
  fault_def p; pixel_wrong_def p why t; edge_good_def p.way p.edge; flag_def p.spread; flag_def p.fill; flag_def p.latest; flag_def p.always; index_good_def p.way p.index;
  if why = 16 then begin if p.way = 0 then none_bad 0 10_000_000 p.index p.years t else none_bad (-100_000_000) 100_000_000 p.index p.years t end
  else if why = 17 then none_bad 0 1 p.tree p.years t
  else if why = 18 then none_bad 0 1_000_000 p.green (p.years + 1) t
  else ()

(* The numbers that a pixel can be refused with. *)
let (fault_range @ total) (p : pixel) : {u : unit | fault p = 0 || (3 <= fault p && fault p <= 18)} = fault_def p

let[@def] water_sizes (w : water) = has_length w.rain w.n_rain && has_length w.pet w.n_pet
let (water_reason @ total) (w : {w : water | water_fault w <> 0 && water_sizes w}) : {t : int | water_wrong w (water_fault w) t} =
  let why = water_fault w in
  ghost_ (water_fault_def w; water_sizes_def w);
  let t = (if why = 33 then bad_place 0 10_000_000 w.rain w.n_rain else if why = 34 then bad_place 0 10_000_000 w.pet w.n_pet else 1) in
  ghost_ (water_wrong_def w why t); t
let (water_first @ total) (w : water) (why : {y : int | water_fault w = 0 || y < water_fault w}) (t : int) : {u : unit | not (water_wrong w why t)} =
  water_fault_def w; water_wrong_def w why t; if why = 33 then none_bad 0 10_000_000 w.rain w.n_rain t else if why = 34 then none_bad 0 10_000_000 w.pet w.n_pet t else ()

let[@def] fires_sizes (f : fires) = has_length f.power f.n_power && has_length f.days f.n_days
let (fires_reason @ total) (f : {f : fires | fires_fault f <> 0 && fires_sizes f}) : {t : int | fires_wrong f (fires_fault f) t} =
  let why = fires_fault f in
  ghost_ (fires_fault_def f; fires_sizes_def f; flag_def f.blank);
  let t = (if why = 43 then bad_place 0 10_000_000 f.power f.n_power else if why = 44 then bad_place 0 366 f.days f.n_days else 1) in
  ghost_ (fires_wrong_def f why t); t
let (fires_first @ total) (f : fires) (why : {y : int | fires_fault f = 0 || y < fires_fault f}) (t : int) : {u : unit | not (fires_wrong f why t)} =
  fires_fault_def f; fires_wrong_def f why t; flag_def f.blank; if why = 43 then none_bad 0 10_000_000 f.power f.n_power t else if why = 44 then none_bad 0 366 f.days f.n_days t else ()

(* {1 Rain minus evapotranspiration} *)

(* Month [m] of the list, from January of the first year on. *)
let[@def] month_says (rain : int) (pet : int) (v : int) = if missing rain || missing pet then missing v else v + pet = rain

let rec (balance_is @ total) (rain : int list) (pet : int list) (n : {n : long | has_length rain n && has_length pet n && within 0 10_000_000 rain && within 0 10_000_000 pet}) (m : {m : int | 1 <= m && m <= n}) :
    {u : unit | has_length (balance rain pet) n && month_says (value rain m) (value pet m) (value (balance rain pet) m)} = ghost_ (
  gone_is (); let l = balance rain pet in
  has_length_def rain n; has_length_def pet n; within_def 0 10_000_000 rain; within_def 0 10_000_000 pet; balance_def rain pet; has_length_def l n; value_def rain m; value_def pet m; value_def l m;
  month_says_def (value rain m) (value pet m) (value l m);
  match rain, pet with
  | _ :: rain, _ :: pet -> has_length_def rain 0; has_length_def pet 0; balance_def rain pet; has_length_def (balance rain pet) 0; if n = 1 then () else balance_is rain pet (n - 1) (if m = 1 then 1 else m - 1)
  | _ -> ())

(* {1 The fire figures} *)

let rec (all_in @ total) (l : int list) (n : {n : few | has_length l n}) (t : {t : int | 1 <= t && t <= 1000 - n}) (b : {b : int | t + n - 1 <= b}) : {u : unit | count_in l t 1 b = present l && sum_in l t 1 b = total l} = ghost_ (
  gone_is (); has_length_def l n; count_in_def l t 1 b; sum_in_def l t 1 b; present_def l; total_def l; match l with [] -> () | _ :: later -> all_in later (n - 1) (t + 1) b)

let rec (wider @ total) (low : int) (high : int) (more : {m : int | high <= m}) (l : {l : int list | within low high l}) : {u : unit | within low more l} =
  within_def low high l; within_def low more l; match l with [] -> () | _ :: later -> wider low high more later

let rec (figures_small @ total) (l : {l : int list | within 0 10_000_000 l}) (n : {n : few | has_length l n}) : {u : unit | 0 <= present l && present l <= n && 0 <= total l && total l <= 10_000_000 * n} =
  gone_is (); within_def 0 10_000_000 l; has_length_def l n; present_def l; total_def l; match l with [] -> () | _ :: later -> figures_small later (n - 1)

(* The mean over [n] years, or over those that are present, of the present values times [by]. *)
let[@def] mean_says (blank : int) (n : int) (by : Bigint.t) (l : int list) (mean : int) =
  let there = known l 1 n in
  match there with [] -> missing mean | _ -> Exact.nearest (Bigint.mul by (added there)) (match blank with 1 -> Bigint.of_int n | _ -> number there) (Bigint.of_int mean)

let[@def] rec has_value (l : int list) (v : int) = match l with [] -> false | x :: later -> x = v || has_value later v

let rec (number_positive @ total) (l : int list) : {u : unit | Bigint.( <= ) 0Z (number l) && (match l with [] -> true | _ -> Bigint.( <= ) 1Z (number l))} =
  number_def l; match l with [] -> () | _ :: later -> number_positive later

let[@def] rec one_is (l : int list) (n : int) (v : int) = 1 <= n && (value l n = v || one_is l (n - 1) v)
[@@decreases let n : int = n in if 1 <= n then n else 0]

(* A year has it, and no year [t] more. *)
let[@def] largest_says (l : int list) (n : int) (v : int) (t : int) =
  if missing v then t < 1 || n < t || missing (value l t) else one_is l n v && (t < 1 || n < t || missing (value l t) || value l t <= v)

let (mean_is @ total) (blank : {b : int | b = 0 || b = 1}) (n : {n : few | 1 <= n}) (by : {b : int | b = 100 || b = 1000}) (l : {l : int list | within 0 10_000_000 l && has_length l n}) :
    {u : unit | mean_says blank n (Bigint.of_int by) l (mean blank n by l)} = ghost_ (
  gone_is (); let there = known l 1 n in
  mean_def blank n by l; mean_says_def blank n (Bigint.of_int by) l (mean blank n by l); all_in l n 1 n; moments l n 1 n; figures_small l n; number_def there; number_positive there;
  if present l = 0 then () else if by = 100 then near_is (100 * total l) (if blank = 1 then n else present l) else near_is (1000 * total l) (if blank = 1 then n else present l))

let rec (largest_from @ total) (l : int list) (n : {n : few | has_length l n && within 0 10_000_000 l}) (t : int) :
    {u : unit | let m = largest l in (missing m || (0 <= m && has_value l m)) && (t < 1 || n < t || missing (value l t) || (not (missing m) && value l t <= m))} = ghost_ (
  gone_is (); within_def 0 10_000_000 l; has_length_def l n; largest_def l; value_def l t; has_value_def l (largest l);
  match l with [] -> () | _ :: later -> largest_from later (n - 1) (t - 1))

let rec (value_place @ total) (l : int list) (v : int) (n : {n : few | has_length l n && has_value l v}) : {t : int | 1 <= t && t <= n && value l t = v} =
  ghost_ (has_length_def l n; has_value_def l v; value_def l 1);
  match l with [] -> 1 | x :: later -> if x = v then 1 else begin let t = value_place later v (n - 1) in ghost_ (value_def l (t + 1)); t + 1 end

let rec (one_at @ total) (l : int list) (n : {n : few | true}) (v : int) (t : {t : int | 1 <= t && t <= n && value l t = v}) : {u : unit | one_is l n v} =
  one_is_def l n v; if n = t then () else one_at l (n - 1) v t
[@@decreases let n : int = n in n]

let (largest_is @ total) (l : int list) (n : {n : few | has_length l n && within 0 10_000_000 l}) (t : int) : {u : unit | largest_says l n (largest l) t} = ghost_ (
  largest_from l n t; largest_says_def l n (largest l) t; if missing (largest l) then () else one_at l n (largest l) (value_place l (largest l) n))
