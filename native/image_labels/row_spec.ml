(* Lists in a line whose length stands in front of them, and the ranges that rule_4.md names. Definition. Most of it is also the code. *)
open Bigint
open Word_spec
open Window_spec

(* {1 Lists of words}  [n] words are numbers, or numbers and marks; what they are; and the words behind them. *)

let[@def] rec are_numbers (n : t) (l : word list) : bool = n <= 0Z || (match l with Word (Some _) :: rest -> are_numbers (n - 1Z) rest | _ -> false)
let[@def] rec numbers_of (n : t) (l : word list) : t list = if n <= 0Z then [] else match l with Word (Some v) :: rest -> v :: numbers_of (n - 1Z) rest | _ -> []
let[@def] rec are_figures (n : t) (l : word list) : bool = n <= 0Z || (match l with Word _ :: rest -> are_figures (n - 1Z) rest | _ -> false)
let[@def] rec figures_of (n : t) (l : word list) : t option list = if n <= 0Z then [] else match l with Word v :: rest -> v :: figures_of (n - 1Z) rest | _ -> []
let[@def] rec past (n : t) (l : word list) : word list = if n <= 0Z then l else match l with [] -> [] | _ :: rest -> past (n - 1Z) rest

(* {1 Ranges}  M is in every one. *)

let[@def] is_between (low : t) (high : t) (v : t option) : bool = match v with Some v -> from_to low v high | None -> true
let[@def] rec all_between (low : t) (high : t) (l : t option list) : bool = match l with [] -> true | v :: rest -> is_between low high v && all_between low high rest
let[@def] rec all_from_to (low : t) (high : t) (l : t list) : bool = match l with [] -> true | v :: rest -> from_to low v high && all_from_to low high rest
let[@def] is_measure (v : t) : bool = from_to (-1_000_000_000_000Z) v 1_000_000_000_000Z
let[@def] is_allowed (v : t option) : bool = is_between (-1_000_000_000_000Z) 1_000_000_000_000Z v
let[@def] is_label (v : t) : bool = from_to 0Z v 255Z
let[@def] is_class (v : t option) : bool = is_between 0Z 255Z v
