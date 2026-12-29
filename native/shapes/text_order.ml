(* Texts: their order, and the forms in which names and numbers are given out in section 5. A text is a list of characters, each as its number in Unicode. *)
open Bigint

type letters = t list
let[@def] rec join (a : t list) (b : t list) : t list = match a with [] -> b | c :: rest -> c :: join rest b
(* The first difference decides, and a text comes before a longer one that begins with it. *)
let[@def] rec earlier (a : letters) (b : letters) : bool =
  match a, b with _, [] -> false | [], _ -> true | c :: a_rest, d :: b_rest -> if c = d then earlier a_rest b_rest else c < d
let[@def] rec same_text (a : letters) (b : letters) : bool = match a, b with [], [] -> true | c :: a_rest, d :: b_rest -> c = d && same_text a_rest b_rest | _ -> false
(* [name] put in its place, once. *)
let[@def] rec put (name : letters) (l : letters list) : letters list =
  match l with [] -> [ name ] | n :: rest -> if earlier name n then name :: l else if same_text name n then l else n :: put name rest
let[@def] rec in_order (l : letters option list) : letters list = match l with [] -> [] | None :: rest -> in_order rest | Some n :: rest -> put n (in_order rest)

(* {1 Forms} *)

let[@def] rec decimal (v : t) (rest : letters) : letters = if v < 10Z then (48Z + v) :: rest else decimal (v / 10Z) ((48Z + v mod 10Z) :: rest)
[@@decreases if v < 0Z then 0Z else v]
(* A comma and a blank between two names. *)
let[@def] rec with_commas (l : letters list) : letters = match l with [] -> [] | n :: rest -> (match rest with [] -> n | _ -> join n (44Z :: 32Z :: with_commas rest))
let[@def] hex (v : t) : t = if v < 10Z then 48Z + v else 87Z + v
let[@def] quoted_one (c : t) (rest : letters) : letters =
  if c = 34Z then 92Z :: 34Z :: rest else if c = 92Z then 92Z :: 92Z :: rest
  else if c = 8Z then 92Z :: 98Z :: rest else if c = 9Z then 92Z :: 116Z :: rest else if c = 10Z then 92Z :: 110Z :: rest
  else if c = 12Z then 92Z :: 102Z :: rest else if c = 13Z then 92Z :: 114Z :: rest
  else if c < 32Z then 92Z :: 117Z :: 48Z :: 48Z :: hex (c / 16Z) :: hex (c mod 16Z) :: rest
  else c :: rest
let[@def] rec quoted_chars (n : letters) (rest : letters) : letters = match n with [] -> rest | c :: later -> quoted_one c (quoted_chars later rest)
let[@def] quoted (n : letters) (rest : letters) : letters = 34Z :: quoted_chars n (34Z :: rest)
let[@def] rec quoted_all (l : letters list) : letters = match l with [] -> [ 93Z ] | n :: rest -> quoted n (match rest with [] -> [ 93Z ] | _ -> 44Z :: quoted_all rest)
let[@def] as_list (l : letters list) : letters = 91Z :: quoted_all l
