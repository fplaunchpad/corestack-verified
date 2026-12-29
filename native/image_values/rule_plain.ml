(* What is right for a line: 2 alone when no question is written like this, and else what is right for its question. *)
open Bigint
open Word_spec
open Asked_spec

let[@def] right (l : word list) (a : t option list) : bool = match reading l with None -> Plain.alone a 2Z | Some n -> Plain_values.right_for n a
