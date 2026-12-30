(* native/watershed_texts asks this name for the answer to a line. *)
open Bigint
open Word_spec
open Asked_form

let (quick_reply @ total) (l : word list) : {r : t option list | r === Question_spec.reply l} =
  ghost_ (Question_spec.reply_def l);
  match Reading.question_in l with
  | Nothing -> Cell_spec.refuse 2Z
  | Question q ->
    ghost_ (Question_spec.answered_def q; Question_spec.answer_def q);
    let why = Question_spec.refusal q in
    if why <> 0Z then Cell_spec.refuse why else Some 0Z :: (match q with Works s -> Works_code.quick_works s | Body p -> Body_code.quick_body p | Rivers b -> Rivers_code.quick_basin b)
