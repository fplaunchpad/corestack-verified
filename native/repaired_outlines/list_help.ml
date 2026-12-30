(* Lists of numbers. *)
open Bigint
let[@def] rec reversed (l : t list) (more : t list) : t list = match l with [] -> more | i :: rest -> reversed rest (i :: more)
let[@def] rec append (k : t list) (l : t list) : t list = match k with [] -> l | i :: rest -> i :: append rest l
let[@def] rec long (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + long rest
