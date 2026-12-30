(* The answer of question_spec.ml is right for every line. The names [reply_is_right] and [never_empty] are those that native/watershed_texts asks for. *)
open Bigint
open Word_spec
open Asking_spec
open Question_spec
open Rule_plain

let (answer_right @ total) (n : ask) : {u : unit | right_for n (answer n)} =
  let a = answer n in answer_def n; Limits_laws.limits_are n; Limits_laws.is_accepted_def n; right_for_def n a; let bad = Plain_limits.checks_for n in Common_plain.ends_right_def true bad (says n a) a; let why = Limits_spec.refusal_of n in
  if why <> 0Z then Common_laws.alone_told why
  else begin says_def n a; figures_def n; Common_laws.begins_told (figures n); match n with Score r -> Gamma_laws.score_right r | Area q -> Area_laws.area_right q end

(* What both statements say of a line that is the question [n], and of one that is none. *)
let (with_question @ total) (l : word list) (n : {n : ask | asked_in l === Some n}) (a : t option list) : {u : unit | reply l === answer n && right l a === right_for n a} = reply_def l; right_def l a
let (without_question @ total) (l : {l : word list | asked_in l === None}) (a : t option list) : {u : unit | reply l === Cell_spec.refuse 2Z && right l a === Plain.alone a 2Z} = reply_def l; right_def l a

let (reply_is_right @ total) (l : word list) : {u : unit | right l (reply l)} =
  let a = reply l in match asked_in l with None -> without_question l a; Common_laws.alone_told 2Z | Some n -> with_question l n a; answer_right n
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  match asked_in l with
  | None -> without_question l a; Plain.alone_def a 2Z; Plain.size_def a
  | Some n -> with_question l n a; right_for_def n a; Common_laws.ends_some true (Plain_limits.checks_for n) (says n a) a
