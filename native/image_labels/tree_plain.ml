(* Section 8 of rule_4.md a second time: trees of a year by the votes of three products.

   Places: 1 y, 2 glc0, 3 glc1, 4 sat, 5 last, 6 from_world, 7 from_sat, 8 to 10 needs, 11 bands, 12 gap, 13 world. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Row_plain
open Vote_plain

(* The vote for a class from [low] to [high], or for the class [other]. *)
let[@def] votes_for_trees (v : t option) (low : t) (high : t) (other : t) : t option = match v with None -> None | Some v -> Some (flag (v = other || not (outside low v high)))
(* The votes of GLC for the years that it has. *)
let[@def] glc_there (l : word list) : t option list =
  let one = votes_for_trees (value_at l 2Z) 51Z 92Z 51Z in let two = votes_for_trees (value_at l 3Z) 51Z 92Z 51Z in
  if number_at l 5Z < number_at l 1Z then [] else if number_at l 5Z = number_at l 1Z then [ one ] else [ one; two ]
(* The products that are in, of three votes in which 2 stands for one that is out. *)
let[@def] rec taking_part (votes : t option list) : t option list = match votes with [] -> [] | v :: rest -> if is_value v 2Z then taking_part rest else v :: taking_part rest
let[@def] trees_say (l : word list) (world : t option) (r : t option list) : bool =
  match r with
  | glc :: two :: three :: more ->
    (match glc_there l with [] -> is_value glc 2Z | _ :: _ -> verdict (number_at l 11Z) (glc_there l) 1Z glc)
    && is_same two (if number_at l 1Z < number_at l 6Z then Some 2Z else votes_for_trees world 1Z 1Z 1Z)
    && is_same three (if number_at l 1Z < number_at l 7Z then Some 2Z else votes_for_trees (value_at l 4Z) 6Z 6Z 13Z)
    && (let votes = taking_part [ glc; two; three ] in counted_say (number_at l 12Z) votes (number_at l (7Z + turnout (number_at l 12Z) votes)) more)
  | _ -> false
let[@def] trees_words (l : word list) : bool =
  is_number l 1Z && all_words l 2Z 3Z && all_numbers l 5Z 8Z && not (outside 0Z (number_at l 11Z) 3Z) && not (outside 0Z (number_at l 12Z) 3Z)
let[@def] some_year (l : word list) : bool = outside 2_000Z (number_at l 1Z) 2_199Z || some_wrong l 5Z 3Z 2_000Z 2_200Z
let[@def] trees_question (l : word list) : bool = amount l = 14Z && trees_words l && is_word l 13Z
let[@def] trees_checks (l : word list) : check list =
  [ { code = 30Z; holds_ = some_year l }; { code = 18Z; holds_ = some_wrong l 2Z 3Z 0Z 255Z || wrong_at l 13Z 0Z 255Z }; { code = 25Z; holds_ = some_wrong l 8Z 3Z 1Z 3Z } ]
let[@def] trees_right (l : word list) (a : t option list) : bool = ends_right (trees_question l) (trees_checks l) (match a with [] -> false | _ :: r -> trees_say l (value_at l 13Z) r) a
