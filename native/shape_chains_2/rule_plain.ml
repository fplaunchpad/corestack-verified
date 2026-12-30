(* What is right for a line: 2 alone when no question is written like this, a reason alone when the question is refused, and else a 0 and what is right for its section. *)
open Bigint
open Word_spec
open Asked_form
open Plain

(* 11 Argument, 12 Size, 13 Range and 14 Centre. The first that holds is given. *)
let[@def] refused_as (argument : bool) (size : bool) (range : bool) (centre : bool) : t = if argument then 11Z else if size then 12Z else if range then 13Z else if centre then 14Z else 0Z
let[@def] why_refused (q : question) : t =
  match q with
  | Works s -> refused_as (Works_plain.bad_words s) (Works_plain.too_much s) (Works_plain.out_of_range s) false
  | Body p -> refused_as (Body_plain.body_words_bad p) (Body_plain.body_too_much p) (Body_plain.body_out_of_range p) (Body_plain.no_centre p)
  | Rivers b -> refused_as false (Rivers_plain.basin_too_much b) (Rivers_plain.basin_out_of_range b) (Rivers_plain.without_scales b)
let[@def] figures_right (q : question) (a : t option list) : bool = match q with Works s -> Works_plain.works_told s a | Body p -> Body_plain.body_told p a | Rivers b -> Rivers_plain.basin_told b a
let[@def] right_for (q : question) (a : t option list) : bool =
  let why = why_refused q in
  if 0Z < why then alone a why else match a with [] -> false | z :: a -> (match z with None -> false | Some z -> z = 0Z) && figures_right q a
let[@def] right (l : word list) (a : t option list) : bool = match Reading.question_in l with Nothing -> alone a 2Z | Question q -> right_for q a
