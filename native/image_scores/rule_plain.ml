(* What is right for a line: 2 alone when no question is written like this, and else what is right for its question. *)
open Bigint
open Word_spec
open Asked_spec

let[@def] says (n : question) (a : t option list) : bool = match n with Rain r -> Plain_rain.says_rain r a | Green g -> Plain_green.says_green g a | Cells q -> Plain_cells.says_cells q a
let[@def] right_for (n : question) (a : t option list) : bool = Common_plain.ends_right true (Plain_range.checks_of n) (says n a) a
let[@def] right (l : word list) (a : t option list) : bool = match reading l with None -> Plain.alone a 2Z | Some n -> right_for n a
