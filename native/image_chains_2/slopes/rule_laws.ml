(* The answer of question_spec.ml is right for every line, and no other list of values is. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Rule_plain
open Common_laws

let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} =
  Question_spec.reply_def l; right_def l (Question_spec.reply l); word_told l 0Z; word_at_def l 0Z; alone_told 2Z;
  let k = number_at l 0Z in if k = 1Z then Slope_laws.steep_reply_told l else if k = 2Z then Slope_laws.label_reply_told l else ()
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  right_def l a; right_def l b;
  let k = number_at l 0Z in if k = 1Z then Slope_laws.steep_reply_one l a b else if k = 2Z then Slope_laws.label_reply_one l a b else alone_one 2Z a b
(* A right answer has a value at least. An empty one cannot begin with a reason or a 0. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  right_def l a;
  match a with
  | _ :: _ -> ()
  | [] ->
    let k = number_at l 0Z in alone_def a 2Z; size_def a;
    if k = 1Z then begin
      Plain_slope.steep_right_def l a; Slope_laws.steep_says_all_def l a; ends_some (amount l = 12Z && Plain_slope.steep_question l) (Plain_slope.steep_checks l) (Slope_laws.steep_says_all l a) a end
    else if k = 2Z then begin Plain_slope.label_right_def l a; ends_some (Plain_slope.label_question l) (Plain_slope.label_checks l) (Plain_slope.label_say l a) a end
    else ()
