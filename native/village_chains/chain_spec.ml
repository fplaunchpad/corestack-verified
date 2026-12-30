(* The answer to a line: the section of the rule and the entry that it asks. Definition. *)
open Bigint
open Question_spec

let[@def] chain_reply (l : word list) : t list =
  match l with
  | Some section :: Some entry :: _ ->
    if section = 5Z && entry = 324Z then Works_spec.works_reply l
    else if section = 6Z && entry = 322Z then Reach_spec.reach_reply l
    else if section = 7Z && entry = 326Z then Homes_spec.homes_reply l
    else if section = 8Z && entry = 319Z then Marked_spec.marked_reply l
    else [ 2Z ]
  | _ -> [ 2Z ]
