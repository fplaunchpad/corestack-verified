(* Section 7 of rule_4.md: water of a year from votes. Definition. A question is [5 gap dry index], the 4 votes of the radar and the 8 votes of Dynamic World. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Vote_spec
open Step_spec

(* [dry] is 0 for stay and 1 for drop. The figures of the steps are kharif, rabi, zaid and the wet index. *)
let[@def] water_steps (dry : t) : step list =
  [ { among = [ 0Z ]; figure = 1Z; test = 4Z; limit = 1Z; to_ = 2Z; drop = dry = 1Z }; { among = [ 0Z; 2Z ]; figure = 2Z; test = 4Z; limit = 1Z; to_ = 3Z; drop = false };
    { among = [ 0Z; 2Z; 3Z ]; figure = 3Z; test = 4Z; limit = 1Z; to_ = 4Z; drop = false }; { among = [ 2Z; 3Z; 4Z ]; figure = 4Z; test = 0Z; limit = 150_000Z; to_ = 0Z; drop = false } ]
let[@def] season (gap : t) (need : t) (votes : t option list) : t option = (counted gap [ need; need; need; need ] votes).vote
(* The three seasons, and then the answer of the steps. [first] are the votes of July to October, [second] of November to February and [third] of March to June. *)
let[@def] water_answer (gap : t) (dry : t) (index : t option) (first : t option list) (second : t option list) (third : t option list) : t option list =
  let kharif = season gap 3Z first in let rabi = season gap 2Z second in let zaid = season gap 2Z third in
  kharif :: rabi :: zaid :: steps_answer (Some 0Z) [ kharif; rabi; zaid; index ] (water_steps dry)
(* Reasons: 26 Vote, 28 Figure. *)
let[@def] water_reply (l : word list) : t option list =
  match l with
  | _ :: Word (Some gap) :: Word (Some dry) :: Word index :: rest ->
    if not (from_to 0Z gap 3Z && from_to 0Z dry 1Z && are_figures 12Z rest && words rest = 12Z) then refuse 2Z
    else
      let first = figures_of 4Z rest in let second = figures_of 4Z (past 4Z rest) in let third = figures_of 4Z (past 8Z rest) in
      if not (all_votes first && all_votes second && all_votes third) then refuse 26Z else if not (is_allowed index) then refuse 28Z else Some 0Z :: water_answer gap dry index first second third
  | _ -> refuse 2Z
