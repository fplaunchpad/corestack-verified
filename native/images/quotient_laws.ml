(* A whole number that is nearest to one fraction is nearest to every fraction of the same worth. *)
open Bigint
open Plain

let (times_more @ total) (x : t) (y : {y : t | x < y}) (z : {z : t | 0Z < z}) : {u : unit | x * z < y * z} = let _ : {u : unit | y * z = x * z + (y - x) * z && 0Z < (y - x) * z} = () in ()
let (order_kept @ total) (x : t) (y : t) (z : {z : t | 0Z < z}) : {u : unit | (x < y) === (x * z < y * z) && (x <= y) === (x * z <= y * z)} = if x < y then times_more x y z else if y < x then times_more y x z else ()
let (product_up @ total) (x : {x : t | 0Z < x}) (y : {y : t | 0Z < y}) : {u : unit | 0Z < x * y} = times_more 0Z x y
let (same_worth @ total) (p : t) (q : {q : t | 0Z < q}) (p' : t) (q' : {q' : t | 0Z < q' && p * q' = p' * q}) (r : t) : {u : unit | is_nearest p q r === is_nearest p' q' r} =
  is_nearest_def p q r; is_nearest_def p' q' r; let low = 2Z * p - q in let mid = 2Z * (r * q) in let high = 2Z * p + q in let low' = 2Z * p' - q' in let mid' = 2Z * (r * q') in let high' = 2Z * p' + q' in
  let _ : {u : unit | low * q' = low' * q && high * q' = high' * q && mid * q' = mid' * q} = () in
  order_kept low mid q'; order_kept low' mid' q; order_kept mid high q'; order_kept mid' high' q
