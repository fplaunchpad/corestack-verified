(* What is right for a line: 2 alone when no question is written like this, a reason alone when the question is refused, and else a 0 and what is right for its section. *)
open Bigint
open Word_spec
open Asked_form
open Plain

(* 11 Argument, 12 Size, 13 Range and 14 Centre. The first that holds is given. *)
let[@def] refused_as (argument : bool) (size : bool) (range : bool) (centre : bool) : t = if argument then 11Z else if size then 12Z else if range then 13Z else if centre then 14Z else 0Z
let[@def] why_refused (q : question) : t =
  match q with
  | Towns s -> refused_as (Towns_plain.towns_words_bad s) (Towns_plain.towns_too_much s) (Towns_plain.towns_out_of_range s) false
  | Round b -> refused_as (Round_plain.basin_words_bad b) (Round_plain.basin_too_much b) (Round_plain.basin_out_of_range b) (Round_plain.without_scales b)
  | Named n -> refused_as (Named_plain.named_words_bad n) (Named_plain.named_too_much n) (Named_plain.named_out_of_range n) false
let[@def] figures_right (q : question) (a : t option list) : bool = match q with Towns s -> Towns_plain.towns_told s a | Round b -> Round_plain.basin_told b a | Named n -> Named_plain.named_told n a
let[@def] right_for (q : question) (a : t option list) : bool =
  let why = why_refused q in
  if 0Z < why then alone a why else match a with [] -> false | z :: a -> (match z with None -> false | Some z -> z = 0Z) && figures_right q a
let[@def] right (l : word list) (a : t option list) : bool = match Reading.question_in l with Nothing -> alone a 2Z | Question q -> right_for q a
