(* The code for the numbers of the sphere. A division of a number without a bound takes some microseconds, and each term of a series needs one. So the
   quotient is worked out in numbers of the machine first, from the digits, and then tested by a multiplication. When the test fails it is divided. *)
open Bigint
open Sphere_spec

let (products @ total) (a : t) (b : {b : t | a <= b}) (d : {d : t | 0Z <= d}) : {u : unit | a * d <= b * d} = ()
let (quotient_is @ total) (p : t) (d : {d : t | 0Z < d}) (q : {q : t | q * d <= p && p < q * d + d}) : {u : unit | p / d = q} =
  let r = p / d in let _ : {u : unit | r * d <= p && p < r * d + d} = () in
  if r < q then products (r + 1Z) q d else if q < r then products (q + 1Z) r d else ()

(* A number from 0 up to less than 10^37 with its digits, nine in each of a0 to a3 and the others in a4. The digits are a help and nothing is known of
   them. *)
type long = { v : t; a4 : int; a3 : int; a2 : int; a1 : int; a0 : int }
module I = Stdlib
let cut (u : unit) : int = 1_000_000_000
let (whole @ total) (a4 : int) (a3 : int) (a2 : int) (a1 : int) (a0 : int) : t =
  let b = 1_000_000_000 in let up = of_int (I.( + ) (I.( * ) a3 b) a2) * 1_000_000_000_000_000_000Z + of_int (I.( + ) (I.( * ) a1 b) a0) in
  if I.( = ) a4 0 then up else of_int a4 * one () + up
let (digits_of @ total) (v : t) : {l : long | l.v = v} =
  let b = 1_000_000_000Z in let small (x : t) : int = (match to_int_opt x with Some n -> n | None -> 0) in
  let q0 = v / b in let q1 = q0 / b in let q2 = q1 / b in let q3 = q2 / b in
  { v; a4 = small q3; a3 = small (q2 - q3 * b); a2 = small (q1 - q2 * b); a1 = small (q0 - q1 * b); a0 = small (v - q0 * b) }
let (unit_ @ total) (u : unit) : {l : long | l.v = one ()} = { v = one (); a4 = 1; a3 = 0; a2 = 0; a1 = 0; a0 = 0 }

(* 1 - x y / k. *)
let[@inline never] (bracket_of @ total) (k : {k : int | I.( <= ) 1 k && I.( <= ) k 3_000}) (kk : {n : t | n = of_int k}) (x : long) (y : long) : {r : long | r.v = bracket kk x.v y.v} =
  let open_ = 1_000_000_000 in
  let q0, q1, q2, q3, q4 =
    (let ( + ) = I.( + ) in let ( * ) = I.( * ) in let ( / ) (a : int) (b : {b : int | I.( < ) 0 b}) = Int.Refined.div a b in
     let c = x.a0 * y.a0 / open_ + x.a0 * y.a1 + x.a1 * y.a0 in
     let c = c / open_ + x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 in
     let c = c / open_ + x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0 in
     let c4 = c / open_ + x.a0 * y.a4 + x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1 + x.a4 * y.a0 in
     let c5 = c4 / open_ + x.a1 * y.a4 + x.a2 * y.a3 + x.a3 * y.a2 + x.a4 * y.a1 in
     let c6 = c5 / open_ + x.a2 * y.a4 + x.a3 * y.a3 + x.a4 * y.a2 in
     let c7 = c6 / open_ + x.a3 * y.a4 + x.a4 * y.a3 in
     let c8 = c7 / open_ + x.a4 * y.a4 in
     let rem (a : int) (b : {b : int | I.( < ) 0 b}) = Int.Refined.rem a b in
     let q4 = c8 / k in let r = rem c8 k * open_ + rem c7 open_ in let q3 = r / k in let r = rem r k * open_ + rem c6 open_ in let q2 = r / k in
     let r = rem r k * open_ + rem c5 open_ in let q1 = r / k in let r = rem r k * open_ + rem c4 open_ in (r / k, q1, q2, q3, q4)) in
  let p = x.v * y.v in let d = kk * one () in let guess = whole q4 q3 q2 q1 q0 in let low = guess * d in
  ghost_ (bracket_def kk x.v y.v; one_def ());
  let q = if low <= p && p < low + d then begin ghost_ (quotient_is p d guess); guess end else p / d in
  let v = one () - q in
  (* The digits of 1 - q, when q is from 0 to 1. *)
  let ( - ) = I.( - ) in let ( + ) = I.( + ) in let owes (s : int) : int = if I.( < ) s 0 then 1 else 0 in let up (s : int) : int = if I.( < ) s 0 then s + 1_000_000_000 else s in
  let s0 = 0 - q0 in let s1 = 0 - q1 - owes s0 in let s2 = 0 - q2 - owes s1 in let s3 = 0 - q3 - owes s2 in
  { v; a4 = 1 - q4 - owes s3; a3 = up s3; a2 = up s2; a1 = up s1; a0 = up s0 }

let (cosine_from @ total) (v : t) (x : {l : long | l.v = v * v / one ()}) : {c : t | c = cosine v} =
  ghost_ (cosine_def v; cosine_end_def x.v);
  let y23 = bracket_of 2070 2070Z x (unit_ ()) in
  let y22 = bracket_of 1892 1892Z x y23 in
  let y21 = bracket_of 1722 1722Z x y22 in
  let y20 = bracket_of 1560 1560Z x y21 in
  let y19 = bracket_of 1406 1406Z x y20 in
  let y18 = bracket_of 1260 1260Z x y19 in
  let y17 = bracket_of 1122 1122Z x y18 in
  let y16 = bracket_of 992 992Z x y17 in
  let y15 = bracket_of 870 870Z x y16 in
  let y14 = bracket_of 756 756Z x y15 in
  let y13 = bracket_of 650 650Z x y14 in
  let y12 = bracket_of 552 552Z x y13 in
  let y11 = bracket_of 462 462Z x y12 in
  let y10 = bracket_of 380 380Z x y11 in
  let y9 = bracket_of 306 306Z x y10 in
  let y8 = bracket_of 240 240Z x y9 in
  let y7 = bracket_of 182 182Z x y8 in
  let y6 = bracket_of 132 132Z x y7 in
  let y5 = bracket_of 90 90Z x y6 in
  let y4 = bracket_of 56 56Z x y5 in
  let y3 = bracket_of 30 30Z x y4 in
  let y2 = bracket_of 12 12Z x y3 in
  let y1 = bracket_of 2 2Z x y2 in
  y1.v
let (sine_from @ total) (v : t) (x : {l : long | l.v = v * v / one ()}) : {c : t | c = sine v} =
  ghost_ (sine_def v; sine_end_def x.v);
  let y23 = bracket_of 2162 2162Z x (unit_ ()) in
  let y22 = bracket_of 1980 1980Z x y23 in
  let y21 = bracket_of 1806 1806Z x y22 in
  let y20 = bracket_of 1640 1640Z x y21 in
  let y19 = bracket_of 1482 1482Z x y20 in
  let y18 = bracket_of 1332 1332Z x y19 in
  let y17 = bracket_of 1190 1190Z x y18 in
  let y16 = bracket_of 1056 1056Z x y17 in
  let y15 = bracket_of 930 930Z x y16 in
  let y14 = bracket_of 812 812Z x y15 in
  let y13 = bracket_of 702 702Z x y14 in
  let y12 = bracket_of 600 600Z x y13 in
  let y11 = bracket_of 506 506Z x y12 in
  let y10 = bracket_of 420 420Z x y11 in
  let y9 = bracket_of 342 342Z x y10 in
  let y8 = bracket_of 272 272Z x y9 in
  let y7 = bracket_of 210 210Z x y8 in
  let y6 = bracket_of 156 156Z x y7 in
  let y5 = bracket_of 110 110Z x y6 in
  let y4 = bracket_of 72 72Z x y5 in
  let y3 = bracket_of 42 42Z x y4 in
  let y2 = bracket_of 20 20Z x y3 in
  let y1 = bracket_of 6 6Z x y2 in
  v * y1.v / one ()

(* {1 A position} *)

type spot3 = { across_ : t; along_ : t; up_ : t }
let (square_of @ total) (v : t) : {l : long | l.v = v * v / one ()} = digits_of (v * v / one ())
let (spot_of @ total) (x : t) (y : t) : {s : spot3 | s.across_ = across x y && s.along_ = along x y && s.up_ = up y} =
  ghost_ (across_def x y; along_def x y; up_def y);
  let v = angle y in let vv = square_of v in let w = angle x in let ww = square_of w in let c = cosine_from v vv in
  { across_ = c * cosine_from w ww / one (); along_ = c * sine_from w ww / one (); up_ = sine_from v vv }
