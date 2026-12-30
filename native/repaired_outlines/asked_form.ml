(* The question of this folder and how a line says it. Definition, and shared by both statements: [asked] is the format, and reading.ml says that a line has a
   question exactly when it is written like this for it. *)
open Bigint
open Word_spec
open Land_spec

(* [fill] is 0 for odd, 1 for round and 2 for side. An outline that is not there is None. *)
type question = { fill : t; lands : outline option list }
(* What a line says: a question, or none. *)
type said = Nothing | Question of question

let[@def] rec put_lands (n : outline option list) (l : word list) : word list = match n with [] -> l | o :: r -> put_land o (put_lands r l)
(* The words of a question. The first is the section of the rule. *)
let[@def] asked (q : question) : word list = Word (Some 6Z) :: Word (Some q.fill) :: Word (Some (many q.lands)) :: put_lands q.lands []
