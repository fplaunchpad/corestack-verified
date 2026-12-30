(* The answer of question_spec.ml is right for every line, and no other list of values is. The names are those that native/watershed_texts asks for. *)
open Bigint
open Word_spec
open Common_plain
open Day_asked
open Rule_plain

let (answer_right @ total) (c : day) : {u : unit | right_for c (Question_spec.answer c)} =
  let a = Question_spec.answer c in Question_spec.answer_def c; right_for_def c a; Day_laws.refusal_is c; ends_right_def true (Day_plain.day_checks c) (Day_plain.day_right c a) a; let why = Day_spec.refusal c in
  if why <> 0Z then Common_laws.alone_told why
  else begin
    let z = Day_spec.zone_touched (outline_of c.area) c.zones in Day_laws.zone_at_def c c.zones; Day_laws.told_right c z; Day_spec.told_with_def c z; let t = Day_spec.told_for c z in Common_laws.begins_told [ t.Forest_spec.number; Some t.Forest_spec.why; z ] end
let (answer_one @ total) (c : day) (a : {a : t option list | right_for c a}) (b : {b : t option list | right_for c b}) : {u : unit | a === b} =
  right_for_def c a; right_for_def c b; Day_laws.refusal_is c; let r = Day_plain.day_checks c in ends_right_def true r (Day_plain.day_right c a) a; ends_right_def true r (Day_plain.day_right c b) b;
  Common_laws.ends_one true r a b (Day_plain.day_right c a) (Day_plain.day_right c b) (fun _ -> Day_laws.told_one c a b)
let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} =
  let a = Question_spec.reply l in Question_spec.reply_def l; right_def l a; match day_in l with None -> Common_laws.alone_told 2Z | Some c -> answer_right c
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  right_def l a; right_def l b; match day_in l with None -> Common_laws.alone_one 2Z a b | Some c -> answer_one c a b
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  right_def l a;
  match day_in l with
  | None -> Plain.alone_def a 2Z; Plain.size_def a
  | Some c -> right_for_def c a; Common_laws.ends_some true (Day_plain.day_checks c) (Day_plain.day_right c a) a
