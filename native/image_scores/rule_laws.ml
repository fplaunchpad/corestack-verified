(* The answer of question_spec.ml is right for every line, and no other list of values is. The last three names are those that native/watershed_texts asks for. *)
open Bigint
open Word_spec
open Asked_spec
open Question_spec
open Rule_plain
open Range_laws

let (answer_right @ total) (n : question) : {u : unit | right_for n (answer n)} =
  let a = answer n in answer_def n; refused_is n; is_sound_def n; right_for_def n a; let bad = Plain_range.checks_of n in Common_plain.ends_right_def true bad (says n a) a; let why = Range_spec.refusal_of n in
  if why <> 0Z then Common_laws.alone_told why
  else begin says_def n a; figures_def n; Common_laws.begins_told (figures n); match n with Rain r -> Rain_laws.rain_right r | Green g -> Green_laws.green_right g | Cells q -> Cells_laws.cells_right q end
let (answer_one @ total) (n : question) (a : {a : t option list | right_for n a}) (b : {b : t option list | right_for n b}) : {u : unit | a === b} =
  right_for_def n a; right_for_def n b; refused_is n; is_sound_def n;
  Common_laws.ends_one true (Plain_range.checks_of n) a b (says n a) (says n b) (fun _ -> says_def n a; says_def n b; match n with Rain r -> Rain_laws.rain_one r a b | Green g -> Green_laws.green_one g a b | Cells q -> Cells_laws.cells_one q a b)

(* What both statements say of a line that is the question [n], and of one that is none. *)
let (with_question @ total) (l : word list) (n : {n : question | reading l === Some n}) (a : t option list) : {u : unit | reply l === answer n && right l a === right_for n a} = reply_def l; right_def l a
let (without_question @ total) (l : {l : word list | reading l === None}) (a : t option list) : {u : unit | reply l === Cell_spec.refuse 2Z && right l a === Plain.alone a 2Z} = reply_def l; right_def l a

let (reply_is_right @ total) (l : word list) : {u : unit | right l (reply l)} =
  let a = reply l in match reading l with None -> without_question l a; Common_laws.alone_told 2Z | Some n -> with_question l n a; answer_right n
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  match reading l with
  | None -> without_question l a; without_question l b; Common_laws.alone_one 2Z a b
  | Some n -> with_question l n a; with_question l n b; answer_one n a b
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  match reading l with
  | None -> without_question l a; Plain.alone_def a 2Z; Plain.size_def a
  | Some n -> with_question l n a; right_for_def n a; Common_laws.ends_some true (Plain_range.checks_of n) (says n a) a
