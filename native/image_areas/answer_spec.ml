(* What is written: each figure on a line of its own. Definition. A text is a list of characters, each as its number. *)
open Pixel_spec

(* {1 Writing}  A whole number in the usual decimal form, before [rest]. *)

let[@def] last_digit (v : Bigint.t) : int = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0)
let[@def] rec digits (v : Bigint.t) (rest : int list) : int list = if Bigint.( < ) v 10Z then last_digit v :: rest else digits (Bigint.div v 10Z) (last_digit v :: rest)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let[@def] written (v : Bigint.t) (rest : int list) : int list = if Bigint.( < ) v 0Z then 45 :: digits (Bigint.neg v) rest else digits v rest
let[@def] rec append (a : int list) (rest : int list) : int list = match a with [] -> rest | c :: later -> c :: append later rest
(* One line for each field. A minus alone is for nothing. *)
let[@def] field_text (f : field) (rest : int list) : int list =
  match f with
  | Number v -> written v (10 :: rest)
  | Nothing -> 45 :: 10 :: rest
  | Word w -> append w (10 :: rest)
  | Pair (v, w) -> written v (32 :: written w (10 :: rest))
let[@def] rec lines (l : field list) : int list = match l with [] -> [] | f :: later -> field_text f (lines later)

(* {1 The answer to a file} *)

let[@def] output (b : Number_spec.bytes) : int list = lines (Made_spec.fields (File_spec.Stored b))
