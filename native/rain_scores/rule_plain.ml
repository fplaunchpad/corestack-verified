(* What is right for a line: 2 alone when no question is written like this, and else what is right for its question. *)
open Bigint
open Word_spec
open Asking_spec

let[@def] says (n : ask) (a : t option list) : bool = match n with Score r -> Plain_gamma.says_score r a | Area q -> Plain_area.says_area q a
let[@def] right_for (n : ask) (a : t option list) : bool = Common_plain.ends_right true (Plain_limits.checks_for n) (says n a) a
let[@def] right (l : word list) (a : t option list) : bool = match asked_in l with None -> Plain.alone a 2Z | Some n -> right_for n a
