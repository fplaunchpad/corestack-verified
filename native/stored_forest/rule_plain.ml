(* What is right for a line: 2 alone when no question is written like this, and else what is right for its question. *)
open Bigint
open Word_spec
open Asked_spec

let[@def] right_for (q : question) (a : t option list) : bool = Common_plain.ends_right true (Plain_range.checks_of q) (Plain_forest.says_question q a) a
let[@def] right (l : word list) (a : t option list) : bool = match Sheet_spec.reading l with None -> Plain.alone a 2Z | Some s -> right_for (Sheet_spec.question_of s) a
