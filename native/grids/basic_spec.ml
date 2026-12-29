(* Section 1 of the rule: whole numbers, what is missing, texts, and how they are written in an answer. Definition. Numbers are whole and have no bound.
   A value that is missing is [None]. *)
open Bigint

(* A text is a list of characters, each as its number in Unicode. *)
type letters = t list

(* The largest whole number that is at most a / b + 1/2, for b above 0. *)
let[@def] nearest (a : t) (b : t) : t = (2Z * a + b) / (2Z * b)
let[@def] one_if (b : bool) : t = if b then 1Z else 0Z
let[@def] rec long_ (l : 'a list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + long_ rest
let[@def] rec is_in (v : t) (l : t list) : bool = match l with [] -> false | w :: rest -> v = w || is_in v rest

let[@def] from_to (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] rec all_from_to (low : t) (high : t) (l : t list) : bool = match l with [] -> true | v :: rest -> from_to low v high && all_from_to low high rest
(* A value that is missing is in every range. *)
let[@def] maybe_from_to (low : t) (v : t option) (high : t) : bool = match v with None -> true | Some v -> from_to low v high
let[@def] rec known_from_to (low : t) (high : t) (l : t option list) : bool = match l with [] -> true | v :: rest -> maybe_from_to low v high && known_from_to low high rest
let[@def] rec rows_from_to (low : t) (high : t) (l : t option list list) : bool = match l with [] -> true | r :: rest -> known_from_to low high r && rows_from_to low high rest
let[@def] rec all_long (l : t option list list) : t = match l with [] -> 0Z | r :: rest -> long_ r + all_long rest

let[@def] rec same_text (a : letters) (b : letters) : bool = match a, b with [], [] -> true | c :: a, d :: b -> c = d && same_text a b | _ -> false

(* {1 Writing}  A list is its length and then its members. A number that can be missing is 1 and the number, or 0. A text is its length and its characters,
   and a missing one is -1. [more] is what follows. *)

let[@def] rec join (a : t list) (b : t list) : t list = match a with [] -> b | v :: rest -> v :: join rest b
let[@def] maybe_written (v : t option) (more : t list) : t list = match v with None -> 0Z :: more | Some v -> 1Z :: v :: more
let[@def] rec maybes_written (l : t option list) (more : t list) : t list = match l with [] -> more | v :: rest -> maybe_written v (maybes_written rest more)
let[@def] list_written (l : t list) (more : t list) : t list = long_ l :: join l more
let[@def] name_written (n : letters option) (more : t list) : t list = match n with None -> -1Z :: more | Some n -> list_written n more
let[@def] rec texts_written (l : letters list) (more : t list) : t list = match l with [] -> more | n :: rest -> list_written n (texts_written rest more)
let[@def] rec names_written (l : letters option list) (more : t list) : t list = match l with [] -> more | n :: rest -> name_written n (names_written rest more)
