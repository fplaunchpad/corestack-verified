(* The answer to a line: which section it asks. Definition. README.md has the formats as tables. *)
open Bigint
open Word_spec

let[@def] ask (l : word list) : t option list =
  match l with
  | Word (Some k) :: _ ->
    if k = 3Z then Group_spec.group_reply l
    else if k = 4Z then Circle_spec.circle_reply l
    else if k = 5Z then Side_spec.side_reply l
    else if k = 6Z then Largest_spec.largest_reply l
    else if k = 7Z then Mix_spec.mix_reply l
    else if k = 8Z then Parts_spec.parts_reply l
    else if k = 9Z then Drought_spec.drought_reply l
    else if k = 10Z then Water_spec.water_reply l
    else if k = 11Z then Latest_spec.latest_reply l
    else if k = 12Z then Pattern_spec.pattern_reply l
    else if k = 15Z then Rows_spec.rows_reply l
    else if k = 16Z then Names_spec.names_reply l
    else if k = 17Z then Entry_spec.entry_reply l
    else Cell_spec.refuse 2Z
  | _ -> Cell_spec.refuse 2Z
(* The values of the line that is given out for a line of the input. *)
let[@def] reply (l : word list) : t option list = ask (Pattern_spec.with_published l)
