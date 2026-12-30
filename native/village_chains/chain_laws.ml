(* The answer of chain_spec.ml is right for every line. *)
open Bigint
open Question_spec
open Plain
open Ask_plain
open Chain_plain
open Place_laws

let (first_words @ total) (l : word list) : {u : unit | match l with Some i :: Some k :: _ -> not (odd_at l 0Z) && number_at l 0Z = i && not (odd_at l 1Z) && number_at l 1Z = k | [] -> true | [ _ ] -> number_at l 1Z = 0Z | _ -> odd_at l 0Z || odd_at l 1Z} =
  number_at_def l 0Z; odd_at_def l 0Z; number_at_def l 1Z; odd_at_def l 1Z; match l with [] -> () | _ :: r -> number_at_def r 0Z; odd_at_def r 0Z
let (reply_is_right @ total) (l : word list) : {u : unit | right l (Chain_spec.chain_reply l)} =
  let a = Chain_spec.chain_reply l in Chain_spec.chain_reply_def l; right_def l a; first_words l; let i = number_at l 0Z in let k = number_at l 1Z in right_in_def i k l a;
  alone_def [ 2Z ] 2Z; size_def [ 2Z ]; size_def []; out_def [ 2Z ] 0Z; number_at_def l 0Z;
  match l with
  | Some _ :: Some _ :: _ -> if i = 5Z && k = 324Z then Works_laws.works_told l else if i = 6Z && k = 322Z then Reach_laws.reach_told l else if i = 7Z && k = 326Z then Homes_laws.homes_told l else if i = 8Z && k = 319Z then Marked_laws.marked_told l else ()
  | _ -> ()
let (reply_there @ total) (l : word list) : {u : unit | match Chain_spec.chain_reply l with [] -> false | _ :: _ -> true} =
  Chain_spec.chain_reply_def l; Works_spec.works_reply_def l; Reach_spec.reach_reply_def l; Homes_spec.homes_reply_def l; Marked_spec.marked_reply_def l
