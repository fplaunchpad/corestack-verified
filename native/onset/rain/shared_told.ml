(* The words that the definition and the second statement both use. Each is fixed here by a law, so that no other function can stand in its place. The other
   shared words have their laws elsewhere: a byte, a number and how many there are in numbers_told.ml, the end of the lists in older_faults_told.ml, and the
   area in lean/Zone.lean. *)
open Sums
open Common_spec

(* The sum has the last number once and all before it, and without any number it is 0. The definition begins with the first. *)
let rec (sum_told @ total) : (f : (int -> int)) @ total -> (a : {a : int | 0 <= a}) -> (b : int) -> {u : unit | sum f a b = (if a < b then sum f a (b - 1) + f (b - 1) else 0)} =
  fun f a b -> sum_def f a b; if a < b then begin sum_def f a (b - 1); sum_told f (a + 1) b end else ()
[@@decreases let a : int = a in let b : int = b in if a < b then b - a else 0]

(* The larger of two numbers is one of them, and neither is above it. *)
let (larger_told @ total) (a : int) (b : int) : {u : unit | let m = larger a b in (m = a || m = b) && a <= m && b <= m} = larger_def a b
