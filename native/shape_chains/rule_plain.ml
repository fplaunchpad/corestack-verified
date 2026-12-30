(* What is right for a line: 2 alone when no question is written like this, a reason alone when the question is refused, and else a 0 and what is right for its section. *)
open Bigint
open Word_spec
open Land_spec
open Asked_form
open Plain

(* 11 Argument, 12 Size and 13 Range. The first that holds is given. *)
let[@def] refused_as (argument : bool) (size : bool) (range : bool) : t = if argument then 11Z else if size then 12Z else if range then 13Z else 0Z
let[@def] why_refused (q : question) : t =
  match q with
  | Areas s -> refused_as (Areas_plain.bad_words s) (Areas_plain.too_many s) (Areas_plain.out_of_range s)
  | Villages v -> refused_as (Villages_plain.no_words v) (Villages_plain.much v) (Villages_plain.out_of_reach v)
let[@def] figures_right (q : question) (a : t option list) : bool = match q with Areas s -> Areas_plain.areas_told s a | Villages v -> Villages_plain.villages_told v a
let[@def] right_for (q : question) (a : t option list) : bool =
  let why = why_refused q in
  if 0Z < why then alone a why else match a with [] -> false | z :: a -> (match z with None -> false | Some z -> z = 0Z) && figures_right q a
let[@def] right (l : word list) (a : t option list) : bool = match Reading.question_in l with Nothing -> alone a 2Z | Question q -> right_for q a
