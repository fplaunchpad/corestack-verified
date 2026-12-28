(* What is written for a line, as the numbers of its characters. Definition. *)
open Common_spec

(* The numbers with a blank between two of them, and a line feed at the end. *)
let[@def] rec joined (l : Bigint.t list) : Digits.text =
  match l with [] -> [10] | v :: later -> (match later with [] -> Digits.written v [10] | _ -> Digits.written v (32 :: joined later))
(* A refusal is the word "refused" and the reason, and a line without an answer is a minus. *)
let[@def] text (l : line) : Digits.text =
  match l with Numbers l -> joined l | Refused why -> 114 :: 101 :: 102 :: 117 :: 115 :: 101 :: 100 :: 32 :: joined [Bigint.of_int why] | Nothing -> [45; 10]
