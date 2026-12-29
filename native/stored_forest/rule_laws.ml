(* The answer of question_spec.ml is right for every line, and no other list of values is. The last three names are those that native/watershed_texts asks for. *)
open Bigint
open Word_spec
open Asked_spec
open Sheet_spec
open Question_spec
open Rule_plain
open Range_laws

let (answer_right @ total) (q : {q : question | is_even q}) : {u : unit | right_for q (answer q)} =
  let a = answer q in answer_def q; refused_is q; right_for_def q a; let bad = Plain_range.checks_of q in Common_plain.ends_right_def true bad (Plain_forest.says_question q a) a; let why = Range_spec.refusal_of q in
  if why <> 0Z then Common_laws.alone_told why else begin Common_laws.begins_told (Forest_spec.figures q); Forest_laws.figures_right q end
let (answer_one @ total) (q : {q : question | is_even q}) (a : {a : t option list | right_for q a}) (b : {b : t option list | right_for q b}) : {u : unit | a === b} =
  right_for_def q a; right_for_def q b; refused_is q;
  Common_laws.ends_one true (Plain_range.checks_of q) a b (Plain_forest.says_question q a) (Plain_forest.says_question q b) (fun _ -> Forest_laws.figures_one q a b)

(* What both statements say of a line that is the sheet [s], and of one that is none. *)
let (with_question @ total) (l : word list) (s : {s : sheet | reading l === Some s}) (a : t option list) :
    {u : unit | is_even (question_of s) && reply l === answer (question_of s) && right l a === right_for (question_of s) a} =
  Reading_laws.read_is_written l; reply_def l; right_def l a; is_whole_def s; question_of_def s; is_even_def (question_of s)
let (without_question @ total) (l : {l : word list | reading l === None}) (a : t option list) : {u : unit | reply l === Cell_spec.refuse 2Z && right l a === Plain.alone a 2Z} = reply_def l; right_def l a

let (reply_is_right @ total) (l : word list) : {u : unit | right l (reply l)} =
  let a = reply l in match reading l with None -> without_question l a; Common_laws.alone_told 2Z | Some s -> with_question l s a; answer_right (question_of s)
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  match reading l with
  | None -> without_question l a; without_question l b; Common_laws.alone_one 2Z a b
  | Some s -> with_question l s a; with_question l s b; answer_one (question_of s) a b
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  match reading l with
  | None -> without_question l a; Plain.alone_def a 2Z; Plain.size_def a
  | Some s -> let q = question_of s in with_question l s a; right_for_def q a; Common_laws.ends_some true (Plain_range.checks_of q) (Plain_forest.says_question q a) a
