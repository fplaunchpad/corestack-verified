(* Where the values of an outline stand in an answer. *)
open Bigint
open Land_spec
open Rule_plain

(* The outline number [i] of the question, from 1 on; None when there are not so many, and Some None for M. *)
let[@def] rec outline_at (l : outline option list) (i : t) : outline option option = match l with [] -> None | o :: r -> if i = 1Z then Some o else outline_at r (i - 1Z)
(* The place of its reason in the answer, when the first outline has place [p]. *)
let[@def] rec place_from (fill : t) (p : t) (l : outline option list) (i : t) : t = match l with [] -> p | o :: r -> if i = 1Z then p else place_from fill (p + how_wide fill o) r (i - 1Z)
let[@def] place_of (q : Asked_form.question) (i : t) : t = place_from q.Asked_form.fill 1Z q.Asked_form.lands i
