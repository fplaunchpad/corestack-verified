(* What is given for a question of section 6 that is written as the format asks: its answer behind a 0, or the reason of its refusal alone. flow_laws.ml and river_laws.ml both begin with it. *)
open Bigint
open Rivers_spec

let (basin_reply @ total) (q : {q : basin | Asked_form.is_said (Asked_form.Rivers q)}) :
    {u : unit | let r = Question_spec.reply (Asked_form.asked (Asked_form.Rivers q)) in if basin_refusal q = 0Z then r === Some 0Z :: basin_answer q else r === [ Some (basin_refusal q) ]} =
  let a = Asked_form.Rivers q in Reading.question_back a; Question_spec.reply_def (Asked_form.asked a); Question_spec.answered_def a; Question_spec.answer_def a; Question_spec.refusal_def a; Cell_spec.refuse_def (basin_refusal q)
