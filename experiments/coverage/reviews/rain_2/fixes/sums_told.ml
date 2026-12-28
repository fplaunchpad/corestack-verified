(* The sum a second time: from the last number to the first. *)
open Sums
let rec (sum_told @ total) : (f : (int -> int)) @ total -> (a : {a : int | 0 <= a}) -> (b : int) -> {u : unit | sum f a b = (if a < b then sum f a (b - 1) + f (b - 1) else 0)} =
  fun f a b -> sum_def f a b; if a < b then begin sum_def f a (b - 1); sum_told f (a + 1) b end else ()
[@@decreases let a : int = a in let b : int = b in if a < b then b - a else 0]
