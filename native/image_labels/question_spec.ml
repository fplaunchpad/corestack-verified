(* The answer to a line: the first word says which question it is. Definition. README.md has the formats as tables. *)
open Bigint
open Word_spec

let[@def] reply (l : word list) : t option list =
  match l with
  | Word (Some k) :: _ ->
    if k = 1Z then Vote_spec.vote_reply l
    else if k = 2Z then Vote_spec.counted_reply l
    else if k = 3Z then Step_spec.steps_reply l
    else if k = 4Z then Centre_spec.nearest_reply l
    else if k = 5Z then Water_spec.water_reply l
    else if k = 6Z then Tree_spec.trees_reply l
    else if k = 7Z then Year_spec.label_reply l
    else if k = 8Z then Year_spec.water_images_reply l
    else if k = 9Z then Year_spec.trees_images_reply l
    else Cell_spec.refuse 2Z
  | _ -> Cell_spec.refuse 2Z
