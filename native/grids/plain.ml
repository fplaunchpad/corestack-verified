(* The second statement of the rule: words that several sections use. Nothing here uses a function of the definition. *)
open Bigint

let[@def] rec amount (l : 'a list) : t = match l with [] -> 0Z | _ :: rest -> amount rest + 1Z
let[@def] rec follow (a : t list) (b : t list) : t list = match a with [] -> b | v :: rest -> v :: follow rest b
let[@def] counted (l : t list) : t list = amount l :: l
let[@def] maybe_said (v : t option) : t list = match v with None -> [ 0Z ] | Some v -> [ 1Z; v ]
let[@def] rec maybes_said (l : t option list) : t list = match l with [] -> [] | v :: rest -> follow (maybe_said v) (maybes_said rest)
let[@def] yes (b : bool) : t = if b then 1Z else 0Z
(* a / b, for b above 0: the whole number below it, or the next one when what is left over is half of b or more. *)
let[@def] rounded (a : t) (b : t) : t = let q = a / b in if b <= 2Z * (a - q * b) then q + 1Z else q
let[@def] rec one_of (v : t) (l : t list) : bool = match l with [] -> false | w :: rest -> one_of v rest || v = w

(* {1 Out of range} *)

let[@def] out (low : t) (v : t) (high : t) : bool = v < low || high < v
let[@def] rec some_out (low : t) (high : t) (l : t list) : bool = match l with [] -> false | v :: rest -> out low v high || some_out low high rest
(* What is missing is not out of range. *)
let[@def] maybe_out (low : t) (v : t option) (high : t) : bool = match v with None -> false | Some v -> out low v high
let[@def] rec one_out (low : t) (high : t) (l : t option list) : bool = match l with [] -> false | v :: rest -> maybe_out low v high || one_out low high rest
let[@def] rec one_row_out (low : t) (high : t) (l : t option list list) : bool = match l with [] -> false | r :: rest -> one_out low high r || one_row_out low high rest
let[@def] rec amount_all (l : t option list list) : t = match l with [] -> 0Z | r :: rest -> amount_all rest + amount r

(* {1 The first reason that holds}  A reason is what is given out for it, and whether it holds. *)

type reason = { given_out : t list; holds_ : bool }
let[@def] rec first_reason (l : reason list) : t list = match l with [] -> [] | r :: rest -> if r.holds_ then r.given_out else first_reason rest
