(* Sections 5, 11 and 12: the second statement says what the definition says, and what the gradient and the lowest terms are. *)
open Bigint
open Basic_spec
open Small_spec
open Plain
open Plain_laws
open Plain_small

(* {1 Sections 5 and 11} *)

let (pixel_told @ total) (a : t) (b : t) (d : t) (e : t) : {u : unit | pixel_said a b d e === [ pixel_answer a b d e ]} =
  pixel_said_def a b d e; pixel_answer_def a b d e; turned_area_def a b d e; flat_area_def a b d e; rounded_is (flat_area a b d e) 100_000_000_000_000Z
let (pixel_refused @ total) (a : t) (b : t) (d : t) (e : t) : {u : unit | first_reason (pixel_reasons a b d e) === Question_spec.pixel_refusal a b d e} =
  pixel_reasons_def a b d e; Question_spec.pixel_refusal_def a b d e; reasons_end (); let r = { given_out = [ 51Z ]; holds_ = a * e = b * d } in first_reason_def [ r ]; first_reason_def (pixel_reasons a b d e); flat_area_def a b d e;
  let low = -1_000_000_000_000_000Z in let high = 1_000_000_000_000_000Z in far_out_def a; far_out_def b; far_out_def d; far_out_def e; out_is low a high; out_is low b high; out_is low d high; out_is low e high;
  all_from_to_def low high [ a; b; d; e ]; all_from_to_def low high [ b; d; e ]; all_from_to_def low high [ d; e ]; all_from_to_def low high [ e ]; all_from_to_def low high []
let[@def transparent] dry_of (c : t option) : t option = match c with None -> None | Some c -> Some (dry_number c)
let (dry_told @ total) (c : {c : t option | maybe_from_to 0Z c 10_000Z}) : {u : unit | dry_said c === maybe_written (dry_of c) []} =
  dry_said_def c; maybe_from_to_def 0Z c 10_000Z; (match c with None -> () | Some c -> from_to_def 0Z c 10_000Z; dry_number_def c; rounded_is (7_500Z * c) (17_500Z - c)); maybe_said_def (dry_of c); maybe_written_def (dry_of c) []
let (dry_refused @ total) (c : t option) : {u : unit | first_reason (dry_reasons c) === Question_spec.dry_refusal c} =
  dry_reasons_def c; Question_spec.dry_refusal_def c; reasons_end (); first_reason_def (dry_reasons c); maybe_out_is 0Z c 10_000Z

(* {1 Divisors} *)

let (is_times @ total) (k : {k : t | 0Z < k}) (q : t) (v : {v : t | v = k * q}) : {u : unit | v mod k = 0Z && v / k = q} =
  let r = ghost_ (v mod k) in let _ : {u : unit | v = k * (v / k) + r && 0Z <= r && r < k} = () in let d = q - v / k in let _ : {u : unit | k * d = r} = () in
  if 1Z <= d then (let _ : {u : unit | k <= k * d} = () in ()) else if d <= -1Z then (let _ : {u : unit | k * d <= 0Z - k} = () in ()) else ()
let (of_rest @ total) (k : {k : t | 0Z < k}) (a : {a : t | a mod k = 0Z}) (b : {b : t | b mod k = 0Z && 0Z < b}) : {u : unit | (a mod b) mod k = 0Z} =
  let p = a / k in let q = b / k in let _ : {u : unit | a = k * p && b = k * q && a = b * (a / b) + a mod b} = () in is_times k (p - q * (a / b)) (a mod b)
let (of_sum @ total) (k : {k : t | 0Z < k}) (a : t) (b : {b : t | b mod k = 0Z && 0Z < b && (a mod b) mod k = 0Z}) : {u : unit | a mod k = 0Z} =
  let p = (a mod b) / k in let q = b / k in let _ : {u : unit | a mod b = k * p && b = k * q && a = b * (a / b) + a mod b} = () in is_times k (p + q * (a / b)) a
let rec (divisor_told @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b && (0Z < a || 0Z < b)}) : {u : unit | let g = divisor a b in 0Z < g && a mod g = 0Z && b mod g = 0Z} =
  divisor_def a b; if 0Z < b then begin let r = a mod b in divisor_told b r; of_sum (divisor b r) a b end else begin is_times a 1Z a; is_times a 0Z 0Z end
[@@decreases b]
let rec (divisor_most @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b && (0Z < a || 0Z < b)}) (k : {k : t | 0Z < k && a mod k = 0Z && b mod k = 0Z}) : {u : unit | (divisor a b) mod k = 0Z} =
  divisor_def a b; if 0Z < b then begin of_rest k a b; divisor_most b (a mod b) k end else ()
[@@decreases b]
let (quotient_not_above @ total) (g : {g : t | 0Z < g}) (k : {k : t | 0Z < k && g mod k = 0Z}) : {u : unit | k <= g} =
  let q = g / k in let _ : {u : unit | g = k * q} = () in if q <= 0Z then (let _ : {u : unit | k * q <= 0Z} = () in ()) else (let _ : {u : unit | k <= k * q} = () in ())
let rec (largest_is @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z < b}) (k : {k : t | divisor a b <= k}) : {u : unit | largest_common a b k = divisor a b} =
  let g = divisor a b in divisor_told a b; largest_common_def a b k; divides_both_def k a b; if k <= 1Z then () else begin (if divides_both k a b then begin divisor_most a b k; quotient_not_above g k end else ()); if k = g then () else if divides_both k a b then () else largest_is a b (k - 1Z) end
[@@decreases if k <= 1Z then 0Z else k]

(* {1 The gradient}  is the whole number d >= 0 with (2 d - 1)^2 <= 4 10^12 T < (2 d + 1)^2, where for d = 0 only the second half is asked. *)

let[@def] is_gradient (x : tangent) (d : t) : bool =
  0Z <= d && (d = 0Z || (2Z * d - 1Z) * (2Z * d - 1Z) * x.under <= 4_000_000_000_000Z * x.over_) && 4_000_000_000_000Z * x.over_ < (2Z * d + 1Z) * (2Z * d + 1Z) * x.under
let (squares_grow @ total) (a : {a : t | 0Z <= a}) (b : {b : t | a <= b}) (n : {n : t | 0Z < n}) : {u : unit | a * a * n <= b * b * n} =
  let _ : {u : unit | b * b - a * a = (b - a) * (b + a)} = () in Point_laws.product (b - a) (b + a); Point_laws.product (b * b - a * a) n; let _ : {u : unit | (b * b - a * a) * n = b * b * n - a * a * n} = () in ()
let (reached_down @ total) (x : {x : tangent | 0Z < x.under}) (d : {d : t | 1Z <= d}) (e : {e : t | d <= e && is_reached x e}) : {u : unit | is_reached x d} = is_reached_def x d; is_reached_def x e; squares_grow (2Z * d - 1Z) (2Z * e - 1Z) x.under
let rec (slope_between @ total) (x : {x : tangent | 0Z < x.under}) (low : {a : t | 0Z <= a && (a = 0Z || is_reached x a)}) (high : {b : t | low < b && not (is_reached x b)}) :
    {u : unit | let d = gradient_between x low high in 0Z <= d && (d = 0Z || is_reached x d) && not (is_reached x (d + 1Z))} =
  gradient_between_def x low high; if high - low <= 1Z then () else let middle = (low + high) / 2Z in if is_reached x middle then slope_between x middle high else slope_between x low middle
[@@decreases high - low]
let (top_not_reached @ total) (x : {x : tangent | 0Z < x.under && x.over_ <= 242_000_000Z * x.under}) (d : {d : t | 15_600_000_000Z <= d}) : {u : unit | not (is_reached x d)} =
  is_reached_def x d; squares_grow 31_199_999_999Z (2Z * d - 1Z) x.under
let (gradient_is @ total) (x : {x : tangent | 0Z < x.under && x.over_ <= 242_000_000Z * x.under}) : {u : unit | is_gradient x (gradient x)} =
  gradient_def x; top_not_reached x 16_000_000_000Z; slope_between x 0Z 16_000_000_000Z; let d = gradient x in is_gradient_def x d; is_reached_def x d; is_reached_def x (d + 1Z)
(* There is only one. *)
let (gradient_only @ total) (x : {x : tangent | 0Z < x.under}) (d : {d : t | is_gradient x d}) (e : {e : t | is_gradient x e}) : {u : unit | d = e} =
  is_gradient_def x d; is_gradient_def x e; if d < e then squares_grow (2Z * d + 1Z) (2Z * e - 1Z) x.under else if e < d then squares_grow (2Z * e + 1Z) (2Z * d - 1Z) x.under else ()

let[@def] rec is_power (p : t) : bool = p = 1Z || (0Z < p && p mod 2Z = 0Z && is_power (p / 2Z))
[@@decreases if p <= 0Z then 0Z else p]
let rec (put_told @ total) (x : {x : tangent | 0Z < x.under}) (power : {p : t | is_power p}) (d : {d : t | 0Z <= d && (d = 0Z || is_reached x d) && not (is_reached x (d + 2Z * power))}) :
    {u : unit | let e = put_together x power d in 0Z <= e && (e = 0Z || is_reached x e) && not (is_reached x (e + 1Z))} =
  put_together_def x power d; is_power_def power; small_enough_def x (d + power); is_reached_def x (d + power); let next = if small_enough x (d + power) then d + power else d in
  if power = 1Z then put_together_def x 0Z next else put_told x (power / 2Z) next
[@@decreases if power <= 0Z then 0Z else power]
let rec (power_ok @ total) (p : {p : t | is_power p}) : {u : unit | is_power (2Z * p)} = is_power_def (2Z * p); is_power_def p; if p = 1Z then () else power_ok (p / 2Z)
[@@decreases if p <= 0Z then 0Z else p]
let (power_33 @ total) (u : unit) : {u : unit | is_power 8_589_934_592Z} =
  is_power_def 1Z;
  power_ok 1Z; power_ok 2Z; power_ok 4Z; power_ok 8Z; power_ok 16Z; power_ok 32Z; power_ok 64Z; power_ok 128Z; power_ok 256Z; power_ok 512Z; power_ok 1_024Z; power_ok 2_048Z; power_ok 4_096Z; power_ok 8_192Z; power_ok 16_384Z; power_ok 32_768Z; power_ok 65_536Z;
  power_ok 131_072Z; power_ok 262_144Z; power_ok 524_288Z; power_ok 1_048_576Z; power_ok 2_097_152Z; power_ok 4_194_304Z; power_ok 8_388_608Z; power_ok 16_777_216Z; power_ok 33_554_432Z; power_ok 67_108_864Z; power_ok 134_217_728Z; power_ok 268_435_456Z;
  power_ok 536_870_912Z; power_ok 1_073_741_824Z; power_ok 2_147_483_648Z; power_ok 4_294_967_296Z
let[@def transparent] slope_of (x : tangent option) : t option = match x with None -> None | Some x -> Some (gradient x)
let (slope_told @ total) (x : {x : tangent option | match x with None -> true | Some x -> 0Z < x.under && slope_right x}) : {u : unit | slope_said x === maybe_written (slope_of x) []} =
  slope_said_def x; maybe_said_def (slope_of x); maybe_written_def (slope_of x) [];
  match x with None -> () | Some x ->
    slope_right_def x; power_33 (); top_not_reached x 17_179_869_184Z; put_told x 8_589_934_592Z 0Z; gradient_is x; let e = put_together x 8_589_934_592Z 0Z in
    is_gradient_def x e; is_reached_def x e; is_reached_def x (e + 1Z); gradient_only x e (gradient x)
let (slope_refused @ total) (x : {x : tangent option | match x with None -> true | Some x -> 0Z < x.under}) : {u : unit | first_reason (slope_reasons x) === Question_spec.slope_refusal x} =
  slope_reasons_def x; Question_spec.slope_refusal_def x; reasons_end (); first_reason_def (slope_reasons x);
  match x with None -> () | Some x -> slope_out_def x; slope_right_def x; lowest_under_def x; if 0Z <= x.over_ then begin let g = divisor x.over_ x.under in divisor_told x.over_ x.under; quotient_not_above x.under g; largest_is x.over_ x.under x.under end else ()
