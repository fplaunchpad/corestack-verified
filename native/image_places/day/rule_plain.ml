(* What is right for a line: 2 alone when no question is written like this, and else what is right for its question. *)
open Bigint
open Word_spec
open Day_asked

let[@def] right_for (c : day) (a : t option list) : bool = Common_plain.ends_right true (Day_plain.day_checks c) (Day_plain.day_right c a) a
let[@def] right (l : word list) (a : t option list) : bool = match day_in l with None -> Plain.alone a 2Z | Some c -> right_for c a
