(* Program B a second time, on the numbers of the file as [Bytes_laws.Says] reads them. *)
open Bytes_spec
open Bytes_laws
open Lists
open Classes_spec
open Classes
open Classes_program

(* {1 The numbers} *)

(* The risk and the use of pixel [i], when there are [n]: the numbers at bytes 32 + 4 i and 32 + 4 n + 4 i. *)
let[@def] risk_at (b : bytes) (i : int) = Says.word b (32 + 4 * i)
let[@def] use_at (b : bytes) (n : int) (i : int) = Says.word b (32 + 4 * n + 4 * i)
(* Pixel [i] has a known risk and use 1. *)
let[@def] in_use (b : bytes) (n : int) (i : int) = use_at b n i = 1 && risk_at b i > -1

let (head_is @ total) (b : {b : bytes | 32 <= Iarray.length b}) (k : {k : int | 0 <= k && k <= 3}) : {u : unit | Bigint.of_int (number b k) = held (Says.first b k)} = number_def b k; Bytes_laws.first_is b k
type laid = {b : bytes | 32 <= Iarray.length b && 1 <= risks b && risks b <= 1_000_000_000 && Iarray.length b = 32 + 8 * risks b}
let (pixel_is @ total) (b : laid) (i : {i : int | 0 <= i && i < risks b}) : {u : unit | risk b i = risk_at b i && use b i = use_at b (risks b) i && counts b i = in_use b (risks b) i} =
  risk_def b i; use_def b i; risk_at_def b i; use_at_def b (risks b) i; word_is b (32 + 4 * i); word_is b (32 + 4 * risks b + 4 * i); counts_def b i; in_use_def b (risks b) i
let (sides_told @ total) (b : accepted) :
    {u : unit | Says.first b 0 = Bigint.of_int (risks b) && Says.first b 1 = Bigint.of_int (risks b) && Says.first b 2 = Bigint.of_int (classes b) && Says.first b 3 = Bigint.of_int (top b)
      && 1 <= risks b && risks b <= 1_000_000_000 && 1 <= classes b && classes b <= 60 && 0 <= top b && top b <= 1_000_000_000} =
  accepted b; head_is b 0; head_is b 1; head_is b 2; head_is b 3; risks_def b; uses_def b; classes_def b; top_def b;
  held_def (Says.first b 0); held_def (Says.first b 1); held_def (Says.first b 2); held_def (Says.first b 3)

(* {1 The answer} *)

let[@def] made_from (b : bytes) (m : made) : bool @ ghost = ghost_ (is_ready b m)
let (opened @ total) (b : bytes) (m : {m : made | made_from b m}) : {u : unit | is_ready b m && refused b === None && m.pixels = risks b && m.upper_ = upper b} = ghost_ (made_from_def b m; ready_is b m)

(* The top is the one of the file when that is not 0. *)
let (given_top @ total) (b : bytes) (m : {m : made | made_from b m}) (i : {i : int | 0 <= i && i < m.pixels && in_use b m.pixels i}) :
    {u : unit | risk_at b i <= m.upper_ && 1 <= m.upper_ && (Says.first b 3 = 0Z || Bigint.of_int m.upper_ = Says.first b 3) && Says.first b 0 = Bigint.of_int m.pixels} = ghost_ (
  opened b m; accepted b; sides_told b; pixel_is b i; in_scale b i; is_scale_def { v = upper b; n = classes b }; upper_def b; none_larger b (risks b) i; counts_def b i)
let rec (largest_place @ total) (b : bytes) (n : {n : int | largest b n <> -1}) : {i : int | 0 <= i && i < n && counts b i && risk b i = largest b n} =
  largest_def b n; if n <= 0 then 0 else if counts b (n - 1) && largest b (n - 1) < risk b (n - 1) then n - 1 else largest_place b (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]
(* Without one it is a risk in use, and with [given_top] the largest. *)
let (own_top @ total) (b : bytes) (m : {m : made | made_from b m && Says.first b 3 = 0Z && m.upper_ <> 0}) : {i : int | 0 <= i && i < m.pixels && in_use b m.pixels i && risk_at b i = m.upper_} @ ghost = ghost_ (
  opened b m; accepted b; sides_told b; upper_def b; let i = largest_place b (risks b) in pixel_is b i; i)
(* It is 0 when no risk is in use, also with a top in the file. *)
let (no_top @ total) (b : bytes) (m : {m : made | made_from b m && m.upper_ = 0}) (i : {i : int | 0 <= i && i < m.pixels}) : {u : unit | not (in_use b m.pixels i)} = ghost_ (
  opened b m; accepted b; pixel_is b i; if in_use b m.pixels i then given_top b m i else ())
let (some_top @ total) (b : bytes) (m : {m : made | made_from b m && m.upper_ <> 0}) : {i : int | 0 <= i && i < m.pixels && in_use b m.pixels i} @ ghost = ghost_ (
  opened b m; accepted b; upper_def b; let i = largest_place b (risks b) in pixel_is b i; i)

(* {1 The classes} *)

module Scale = struct
  open Bigint
  (* The product of [k] times the same number, from the other end than [Classes_spec.power]. *)
  let[@def] rec times (k : int) (x : t) : t = if Stdlib.( = ) k 0 then 1Z else if Stdlib.( < ) k 0 then 1Z else times (Stdlib.( - ) k 1) x * x
  [@@decreases let k : int = k in if Stdlib.( < ) 0 k then k else 0]
  (* Class [c] of [n] goes from 3 - 2^((n + 1 - c) / n) to below 3 - 2^((n - c) / n), and [x] of [v] stands for 1 + x / v. So 2 v - x is at most
     v 2^((n + 1 - c) / n) and more than v 2^((n - c) / n). Here are the two with the power n on both sides. Class n has no upper end. *)
  let[@def] from_below (v : t) (n : int) (x : t) (c : int) = times n (2Z * v - x) <= times (Stdlib.( - ) (Stdlib.( + ) n 1) c) 2Z * times n v
  let[@def] to_above (v : t) (n : int) (x : t) (c : int) = Stdlib.( || ) (Stdlib.( = ) c n) (times (Stdlib.( - ) n c) 2Z * times n v < times n (2Z * v - x))
  let[@def] holds (v : t) (n : int) (x : t) (c : int) = Stdlib.( && ) (from_below v n x c) (to_above v n x c)

  let rec (times_is @ total) (k : int) (x : t) : {u : unit | times k x = power x k} = times_def k x; power_def x k; if Stdlib.( < ) 0 k then times_is (Stdlib.( - ) k 1) x else ()
  [@@decreases let k : int = k in if Stdlib.( < ) 0 k then k else 0]
end

let (holds_is @ total) (s : right_scale) (x : {x : int | 0 <= x && x <= s.v}) (c : {c : int | 1 <= c && c <= s.n}) :
    {u : unit | Scale.holds (Bigint.of_int s.v) s.n (Bigint.of_int x) c = (reaches s x (s.n + 1 - c) && (c = s.n || not (reaches s x (s.n - c))))} =
  is_scale_def s; let v = Bigint.of_int s.v in let y = Bigint.of_int x in Scale.holds_def v s.n y c; Scale.from_below_def v s.n y c; Scale.to_above_def v s.n y c;
  reaches_def s x (s.n + 1 - c); reaches_def s x (s.n - c); let w = Bigint.of_int (2 * s.v - x) in
  Scale.times_is s.n w; Scale.times_is s.n v; Scale.times_is (s.n + 1 - c) 2Z; Scale.times_is (s.n - c) 2Z

(* (2 v)^n is more than 2^(n - 1) v^n, so a risk of 0 is in no class but the first. *)
let (zero_first @ total) (s : right_scale) (c : {c : int | 1 <= c && c <= s.n && (c = s.n || not (reaches s 0 (s.n - c))) && reaches s 0 (s.n + 1 - c)}) : {u : unit | c = 1} =
  is_scale_def s; if c = 1 then () else begin
    let v = Bigint.of_int s.v in reached_later s 0 (s.n + 1 - c) (s.n - 1); reaches_def s 0 (s.n - 1); Powers.split v s.n; Powers.positive v s.n; Powers.one_more (s.n - 1) (power v s.n); Powers.positive 2Z (s.n - 1);
    let p = ghost_ (power 2Z (s.n - 1)) in let q = ghost_ (power v s.n) in let _ : {u : unit | Bigint.( < ) 0Z (Bigint.( * ) p q)} = () in () end

(* The number of pixel [i] in OUT: 0 without use, -1 for a risk that is not known, and else the one class that holds the risk. *)
let[@def] class_at (b : bytes) (i : int) = result b i
let (result_told @ total) (b : bytes) (m : {m : made | made_from b m}) (i : {i : int | 0 <= i && i < m.pixels}) :
    {u : unit | let c = class_at b i in let n = classes b in Says.first b 2 = Bigint.of_int n && -1 <= c && c <= 60
      && (if use_at b m.pixels i = 0 then c = 0 else use_at b m.pixels i = 1 && (if risk_at b i = -1 then c = -1 else in_use b m.pixels i && 1 <= c && c <= n && Scale.holds (Bigint.of_int m.upper_) n (Bigint.of_int (risk_at b i)) c))} = ghost_ (
  opened b m; accepted b; sides_told b; pixel_is b i; result_def b i; class_at_def b i; each_risk b (risks b) i; each_use b (risks b) i; counts_def b i; in_use_def b (risks b) i;
  if counts b i then begin
    in_scale b i; let s = { v = upper b; n = classes b } in is_scale_def s; let x = risk b i in class_of_def s x; let r = first_reached s x 1 in first_told s x 1 (r - 1); last_reached s x;
    (if x = s.v then begin reached_later s x 1 1; end else ()); holds_is s x (class_of s x) end else ())
(* No other class holds it. *)
let (only_class @ total) (b : bytes) (m : {m : made | made_from b m}) (i : {i : int | 0 <= i && i < m.pixels && in_use b m.pixels i})
    (c : {c : int | 1 <= c && c <= classes b && Scale.holds (Bigint.of_int m.upper_) (classes b) (Bigint.of_int (risk_at b i)) c}) : {u : unit | c = class_at b i} = ghost_ (
  opened b m; accepted b; pixel_is b i; result_def b i; class_at_def b i; counts_def b i; in_scale b i; let s = { v = upper b; n = classes b } in is_scale_def s; holds_is s (risk b i) c; class_is s (risk b i) c)
(* A larger risk has the same class or a higher one, a risk of 0 has class 1 and the top has class n. *)
let (class_grows @ total) (b : bytes) (m : {m : made | made_from b m}) (i : {i : int | 0 <= i && i < m.pixels && in_use b m.pixels i}) (k : {k : int | 0 <= k && k < m.pixels && in_use b m.pixels k && risk_at b i <= risk_at b k}) :
    {u : unit | class_at b i <= class_at b k && (risk_at b i <> 0 || class_at b i = 1) && (risk_at b i <> m.upper_ || class_at b i = classes b)} = ghost_ (
  opened b m; accepted b; result_told b m i; result_told b m k; pixel_is b i; pixel_is b k; in_scale b i; in_scale b k; in_use_def b m.pixels i; in_use_def b m.pixels k; class_at_def b i; result_def b i;
  let s = { v = upper b; n = classes b } in is_scale_def s; let x = risk b i in let y = risk b k in let c = class_at b i in let d = class_at b k in
  holds_is s x c; holds_is s y d; class_of_def s x;
  (if d < c then begin reached_above s x y (s.n + 1 - c); reached_later s y (s.n + 1 - c) (s.n - d) end else ());
  (if x = 0 then zero_first s c else ()))
