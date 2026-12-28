(* Texts of a question. Definition. A text is a list of characters, each as its number in Unicode, or missing. *)
open Bigint

type letters = t list
type words = Gone | Text of letters

let[@def] rec length (l : letters) : t = match l with [] -> 0Z | _ :: rest -> 1Z + length rest
let[@def] rec same (a : letters) (b : letters) : bool =
  match a, b with [], [] -> true | c :: a, d :: b -> c = d && same a b | _ -> false
let[@def] letters_of (w : words) : letters = match w with Gone -> [] | Text l -> l
(* The blank is U+0020 and nothing else. *)
let[@def] is_blank (c : t) : bool = c = 32Z
(* A text has at most 10,000 characters. *)
let[@def] is_short (w : words) : bool = length (letters_of w) <= 10_000Z
