(* The answer to a line without a search of a whole table for each group, watershed or village. It is that of chain_spec.ml. *)
open Bigint
open Question_spec

let (quick_chain @ total) (l : word list) : {r : t list | r === Chain_spec.chain_reply l} =
  ghost_ (Chain_spec.chain_reply_def l);
  match l with
  | Some section :: Some entry :: _ -> if section = 7Z && entry = 326Z then Quick_homes.homes_quick l else if section = 8Z && entry = 319Z then Quick_marked.marked_quick l else Chain_spec.chain_reply l
  | _ -> [ 2Z ]
