(* The text of an answer a second time: it is read from its front, field by field, and each field is held against what is read. *)
open Pixel_spec

let[@def] is_digit (c : int) : bool = 48 <= c && c <= 57
(* The digits at the front of [o] are read behind [sofar]. What is left behind the last of them, when the number is [v]. *)
let[@def] rec eats (v : Bigint.t) (sofar : Bigint.t) (o : int list) : int list option =
  match o with
  | [] -> if Bigint.equal sofar v then Some o else None
  | c :: later -> if is_digit c then eats v (Bigint.add (Bigint.mul 10Z sofar) (Bigint.of_int (c - 48))) later else if Bigint.equal sofar v then Some o else None
(* A number without a sign. Only 0 itself begins with a 0. *)
let[@def] unsigned (v : Bigint.t) (o : int list) : int list option =
  match o with
  | [] -> None
  | c :: later -> if not (is_digit c) then None else if c = 48 then (if Bigint.equal v 0Z then Some later else None) else eats v (Bigint.of_int (c - 48)) later
let[@def] signed (v : Bigint.t) (o : int list) : int list option =
  match o with [] -> None | c :: later -> if c = 45 then (if Bigint.( < ) v 0Z then unsigned (Bigint.neg v) later else None) else if Bigint.( < ) v 0Z then None else unsigned v o
(* Behind the character [c]. *)
let[@def] behind (c : int) (o : int list option) : int list option = match o with None -> None | Some o -> (match o with [] -> None | x :: later -> if x = c then Some later else None)
let[@def] rec spelled (w : int list) (o : int list) : int list option = match w with [] -> Some o | c :: w -> (match o with [] -> None | x :: later -> if x = c then spelled w later else None)

(* [o] begins with the line of this field, and what is left behind its line feed, 10. *)
let[@def] line_of (f : field) (o : int list) : int list option =
  behind 10 (match f with
    | Nothing -> behind 45 (Some o)
    | Number v -> signed v o
    | Word w -> spelled w o
    | Pair (v, w) -> (match behind 32 (signed v o) with None -> None | Some o -> signed w o))
let[@def] rec shows (a : field list) (o : int list) : bool =
  match a with [] -> (match o with [] -> true | _ -> false) | f :: a -> (match line_of f o with None -> false | Some later -> shows a later)
