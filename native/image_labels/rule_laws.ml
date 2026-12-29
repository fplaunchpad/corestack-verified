(* The answer of question_spec.ml is right for every line, and no other list of values is. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Rule_plain
open Common_laws

let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} =
  Question_spec.reply_def l; right_def l (Question_spec.reply l); word_told l 0Z; word_at_def l 0Z; alone_told 2Z;
  let k = number_at l 0Z in
  if k = 1Z then Vote_laws.vote_told l else if k = 2Z then Vote_laws.counted_reply_told l else if k = 3Z then Step_laws.steps_reply_told l else if k = 4Z then Centre_laws.nearest_reply_told l else if k = 5Z then Water_laws.water_reply_told l
  else if k = 6Z then Tree_laws.trees_reply_told l else if k = 7Z then Year_laws.label_told l else if k = 8Z then Year_laws.water_images_told l else if k = 9Z then Year_laws.trees_images_told l else ()
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  right_def l a; right_def l b;
  let k = number_at l 0Z in
  if k = 1Z then Vote_laws.vote_one l a b else if k = 2Z then Vote_laws.counted_reply_one l a b else if k = 3Z then Step_laws.steps_reply_one l a b else if k = 4Z then Centre_laws.nearest_reply_one l a b
  else if k = 5Z then Water_laws.water_reply_one l a b else if k = 6Z then Tree_laws.trees_reply_one l a b else if k = 7Z then Year_laws.label_one l a b else if k = 8Z then Year_laws.water_images_one l a b
  else if k = 9Z then Year_laws.trees_images_one l a b else alone_one 2Z a b
(* A right answer has a value at least. An empty one cannot begin with a reason or a 0. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  right_def l a;
  match a with
  | _ :: _ -> ()
  | [] ->
    let k = number_at l 0Z in alone_def a 2Z; size_def a;
    let no (question : bool) (reasons : check list) (says : bool) : {u : unit | not (ends_right question reasons says [])} = if ends_right question reasons says [] then ends_some question reasons says [] else () in
    if k = 1Z then begin Vote_plain.vote_right_def l a; no (Vote_plain.vote_question l) (Vote_plain.vote_checks l) (Vote_plain.vote_say l a) end
    else if k = 2Z then begin Vote_plain.counted_right_def l a; no (Vote_plain.counted_question l) (Vote_plain.counted_checks l) false end
    else if k = 3Z then begin Step_plain.steps_right_def l a; no (Step_plain.steps_question l) (Step_plain.steps_checks l) false end
    else if k = 4Z then begin Centre_plain.nearest_right_def l a; no (Centre_plain.nearest_question l) (Centre_plain.nearest_checks l) (Centre_plain.nearest_say l a) end
    else if k = 5Z then begin Water_plain.water_right_def l a; no (Water_plain.water_question l) (Water_plain.water_checks l) false end
    else if k = 6Z then begin Tree_plain.trees_right_def l a; no (Tree_plain.trees_question l) (Tree_plain.trees_checks l) false end
    else if k = 7Z then begin Year_plain.label_right_def l a; no (Year_plain.label_question l) (Year_plain.label_checks l) (Year_plain.label_say l a) end
    else if k = 8Z then begin
      Year_plain.water_images_right_def l a; no (Year_plain.water_images_question l) (Image_plain.images_checks l (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) 9Z (number_at l 6Z) (number_at l 7Z) (number_at l 8Z)) (Year_plain.water_images_say l a) end
    else if k = 9Z then begin Year_plain.trees_images_right_def l a; no (Year_plain.trees_images_question l) (Year_plain.trees_images_checks l) (Year_plain.trees_images_say l a) end
    else ()
