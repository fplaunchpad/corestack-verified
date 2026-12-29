(* The answer of question_spec.ml is right for every line, and no other list of values is. The names are those that native/watershed_texts asks for. *)
open Bigint
open Word_spec
open Asked_spec
open Rule_plain

(* What both statements say of a line that is the question [n], and of one that is none. *)
let (with_question @ total) (l : word list) (n : {n : question | reading l === Some n}) (a : t option list) : {u : unit | Question_spec.reply l === Pixel_spec.answer n && right l a === Plain_values.right_for n a} =
  Question_spec.reply_def l; right_def l a
let (without_question @ total) (l : {l : word list | reading l === None}) (a : t option list) : {u : unit | Question_spec.reply l === Cell_spec.refuse 2Z && right l a === Plain.alone a 2Z} =
  Question_spec.reply_def l; right_def l a

let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} =
  let a = Question_spec.reply l in match reading l with None -> without_question l a; Common_laws.alone_told 2Z | Some n -> with_question l n a; Answer_laws.answer_right n
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  match reading l with
  | None -> without_question l a; without_question l b; Common_laws.alone_one 2Z a b
  | Some n -> with_question l n a; with_question l n b; Answer_laws.answer_one n a b
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  match reading l with
  | None -> without_question l a; Plain.alone_def a 2Z; Plain.size_def a
  | Some n -> with_question l n a; Plain_values.right_for_def n a; Common_laws.ends_some true (Plain_values.checks_of n) (Plain_values.says n a) a
