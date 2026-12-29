(* Products in another order and with brackets. Each law has at most four unknowns and one equation, so that the solver answers at once wherever it runs. The laws of the line,
   of the polynomial and of the units use them one after the other. *)
open Bigint

let (times_same @ total) (x : t) (y : {y : t | x = y}) (k : t) : {u : unit | x * k = y * k} = ()
let (times_none @ total) (x : t) (y : {y : t | y = 0Z}) : {u : unit | x * y = 0Z} = ()
let (times_sum @ total) (x : t) (y : t) (k : t) : {u : unit | (x + y) * k = x * k + y * k} = ()
let (times_less @ total) (x : t) (y : t) (k : t) : {u : unit | (x - y) * k = x * k - y * k} = ()
let (brackets @ total) (x : t) (y : t) (z : t) : {u : unit | x * (y * z) = x * y * z} = ()
let (last_two @ total) (x : t) (y : t) (z : t) : {u : unit | x * y * z = x * z * y} = ()
let (put_first @ total) (x : t) (y : t) (z : t) : {u : unit | x * (y * z) = y * (x * z)} = ()
let (pairs_cross @ total) (x : t) (y : t) (z : t) (v : t) : {u : unit | (x * y) * (z * v) = (x * z) * (y * v)} = ()
let (both_same @ total) (x : t) (y : {y : t | x = y}) (z : t) (v : {v : t | z = v}) : {u : unit | x * z = y * v} = ()
let (less_less @ total) (p : t) (a : t) (q : t) (b : t) : {u : unit | (p - a) * (q - b) = p * q - p * b - a * q + a * b} = times_less p a (q - b); times_less q b p; times_less q b a
