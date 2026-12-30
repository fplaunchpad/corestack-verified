(* A fraction in lowest terms has the value that it had, and no whole number above 1 divides both of its numbers. *)
open Bigint

let (over_exact @ total) (g : {g : t | 0Z < g}) (k : t) : {u : unit | (g * k) / g = k && (g * k) mod g = 0Z} =
  let v = g * k in let q = v / g in let _ : {u : unit | q * g <= v && v < q * g + g && v mod g = v - q * g} = () in
  let _ : {u : unit | v = k * g} = () in
  if q < k then (let _ : {u : unit | k * g = q * g + (k - q) * g && g <= (k - q) * g} = () in ()) else if k < q then (let _ : {u : unit | q * g = k * g + (q - k) * g && g <= (q - k) * g} = () in ()) else ()
(* The divisor divides both numbers. *)
type shares = { of_a : t; of_b : t }
let rec (divides @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b && (0Z < a || 0Z < b)}) : {r : shares | let g = Area_spec.divisor a b in 0Z < g && a = g * r.of_a && b = g * r.of_b && 0Z <= r.of_a && 0Z <= r.of_b} =
  ghost_ (Area_spec.divisor_def a b);
  if 0Z < b then begin
    let m = a mod b in let q = a / b in ghost_ (let _ : {u : unit | a = q * b + m && 0Z <= m && m < b && 0Z <= q} = () in ());
    let r = divides b m in let s = { of_a = q * r.of_a + r.of_b; of_b = r.of_a } in
    ghost_ (let g = Area_spec.divisor b m in let _ : {u : unit | g * (q * r.of_a + r.of_b) = q * (g * r.of_a) + g * r.of_b && 0Z <= q * r.of_a} = () in ()); s end
  else { of_a = 1Z; of_b = 0Z }
[@@decreases b]
(* The divisor of two numbers taken [g] times is that of the two, taken [g] times. *)
let rec (scaled_divisor @ total) (g : {g : t | 0Z < g}) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | Area_spec.divisor (g * a) (g * b) = g * Area_spec.divisor a b} =
  Area_spec.divisor_def a b; Area_spec.divisor_def (g * a) (g * b); let _ : {u : unit | (0Z < g * b) === (0Z < b)} = () in
  if 0Z < b then begin
    let m = a mod b in let q = a / b in let _ : {u : unit | a = q * b + m && 0Z <= m && m < b} = () in
    let _ : {u : unit | g * a = q * (g * b) + g * m && 0Z <= g * m && g * m < g * b} = () in Quick_area.one_quotient (g * a) (g * b) q; scaled_divisor g b m end else ()
[@@decreases b]
let (reduced_told @ total) (f : {f : Area_spec.fraction | 0Z < f.Area_spec.d}) : {u : unit | let r = Area_spec.reduced f in 0Z < r.Area_spec.d && r.Area_spec.n * f.Area_spec.d = f.Area_spec.n * r.Area_spec.d && Area_spec.divisor (if r.Area_spec.n < 0Z then 0Z - r.Area_spec.n else r.Area_spec.n) r.Area_spec.d = 1Z} =
  Area_spec.reduced_def f; let a = if f.Area_spec.n < 0Z then 0Z - f.Area_spec.n else f.Area_spec.n in let g = Area_spec.divisor a f.Area_spec.d in let s = divides a f.Area_spec.d in let i = s.of_a in let j = s.of_b in
  let _ : {u : unit | 0Z < j} = () in scaled_divisor g i j; let _ : {u : unit | Area_spec.divisor i j = 1Z} = () in
  let v = if f.Area_spec.n < 0Z then 0Z - i else i in let _ : {u : unit | f.Area_spec.n = g * v} = () in over_exact g v; over_exact g j;
  let _ : {u : unit | v * (g * j) = (g * v) * j} = () in ()
