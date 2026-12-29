(* Section 7 of rule_4.md a second time: water of a year from votes. Places: 1 gap, 2 dry, 3 the wet index, and from place 4 on the votes of the months from July. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Row_plain
open Vote_plain

(* The four steps as the words of a line: the labels with their number in front, and then figure, test, limit, to and gap. *)
let[@def] water_words (dry : t) : word list =
  let n (v : t) = Word (Some v) in
  [ n 1Z; n 0Z; n 1Z; n 4Z; n 1Z; n 2Z; n dry; n 2Z; n 0Z; n 2Z; n 2Z; n 4Z; n 1Z; n 3Z; n 0Z; n 3Z; n 0Z; n 2Z; n 3Z; n 3Z; n 4Z; n 1Z; n 4Z; n 0Z; n 3Z; n 2Z; n 3Z; n 4Z; n 4Z; n 0Z; n 150_000Z; n 0Z; n 0Z ]
(* The three seasons stand in front: three of the four months of kharif have to say yes, and two of those of the others. *)
let[@def] water_say (gap : t) (dry : t) (index : t option) (first : t option list) (second : t option list) (third : t option list) (r : t option list) : bool =
  match r with
  | kharif :: rabi :: zaid :: more ->
    verdict gap first 3Z kharif && verdict gap second 2Z rabi && verdict gap third 2Z zaid && Step_plain.course_say (water_words dry) 0Z 4Z [ kharif; rabi; zaid; index ] (Some 0Z) more
  | _ -> false
let[@def] water_question (l : word list) : bool =
  amount l = 16Z && is_number l 1Z && is_number l 2Z && is_word l 3Z && all_words l 4Z 12Z && not (outside 0Z (number_at l 1Z) 3Z) && not (outside 0Z (number_at l 2Z) 1Z)
let[@def] water_checks (l : word list) : check list =
  [ { code = 26Z; holds_ = some_wrong l 4Z 12Z 0Z 1Z }; { code = 28Z; holds_ = wrong_at l 3Z (-1_000_000_000_000Z) 1_000_000_000_000Z } ]
let[@def] water_right (l : word list) (a : t option list) : bool =
  ends_right (water_question l) (water_checks l)
    (match a with [] -> false | _ :: r -> water_say (number_at l 1Z) (number_at l 2Z) (value_at l 3Z) (values_at l 4Z 4Z) (values_at l 8Z 4Z) (values_at l 12Z 4Z) r) a
