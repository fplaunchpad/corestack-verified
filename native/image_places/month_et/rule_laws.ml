(* The answer of question_spec.ml is right for every line, and no other list of values is. The names are those that native/watershed_texts asks for. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Et_asked
open Rule_plain

(* {1 The windows}  The line for native/images is the same in both statements. Its answer is one reason, or a 0, the number of the windows and their days. *)

let[@def] window_reason (c : et) : t =
  let l = asked_windows c in
  if not (Window_plain.windows_question l) then 2Z else if Window_plain.windows_window l then 11Z else if Window_plain.windows_size l then 13Z else 0Z
let (windows_are @ total) (c : et) :
    {u : unit | let w = windows_told c in asked_windows c === Question_spec.window_line c && Window_plain.windows_right (asked_windows c) w
      && (if window_reason c <> 0Z then w === Cell_spec.refuse (window_reason c) else (match w with _ :: _ :: days -> days === days_of c | _ -> false))} =
  let l = asked_windows c in let w = windows_told c in asked_windows_def c; Question_spec.window_line_def c; windows_told_def c; days_of_def c; window_reason_def c; no_zone_def 0Z; Window_laws.windows_told l; Window_plain.windows_right_def l w;
  let r = [ { code = 11Z; holds_ = Window_plain.windows_window l }; { code = 12Z; holds_ = no_zone (number_at l 7Z) }; { code = 13Z; holds_ = Window_plain.windows_size l } ] in
  ends_right_def (Window_plain.windows_question l) r (Window_plain.windows_say l w) w; first_reason_def r; (match r with _ :: s -> first_reason_def s; (match s with _ :: t -> first_reason_def t; first_reason_def [] | [] -> ()) | [] -> ());
  number_at_def l 7Z; word_at_def l 7Z; Common_laws.word_on l 0Z; Common_laws.word_on l 1Z; Common_laws.word_on l 2Z; Common_laws.word_on l 3Z; Common_laws.word_on l 4Z; Common_laws.word_on l 5Z; Common_laws.word_on l 6Z; Common_laws.word_on l 7Z; words_from_def l 0Z;
  let why = window_reason c in
  if why <> 0Z then begin Common_laws.alone_told why; Common_laws.alone_one why w (Cell_spec.refuse why) end
  else begin
    Window_plain.windows_say_def l w; let n = value w 1Z in value_def w 1Z; gives_def w 1Z n; out_def w 1Z; size_def w; match w with [] -> () | _ :: r -> out_def r 0Z; size_def r; (match r with [] -> () | _ :: _ -> ()) end
let (reasons_are @ total) (c : et) :
    {u : unit | not (Window_plain.windows_question (asked_windows c)) || first_reason (checks_of c) = (if window_reason c <> 0Z then window_reason c else Et_spec.refusal c (Sheet_spec.trees_of c.stored))} =
  window_reason_def c; let r = checks_of c in checks_of_def c; Et_laws.refusal_is c (Sheet_spec.trees_of c.stored); Et_plain.et_checks_def c (Sheet_spec.trees_of c.stored); first_reason_def r; match r with _ :: s -> first_reason_def s | [] -> ()

(* {1 One question}  Month takes the question that is handed over, and both statements hand over the same. *)

let (good_is @ total) (c : {c : et | has_place c && Et_spec.refusal c (Sheet_spec.trees_of c.stored) = 0Z}) :
    {u : unit | let m = Et_spec.chain_of c in Means_laws.is_good m (Sheet_spec.trees_of c.stored) && Et_plain.handed c === m && m.Chain_spec.scenes === c.scenes} =
  let f = Sheet_spec.trees_of c.stored in let m = Et_spec.chain_of c in Et_spec.chain_of_def c; Et_laws.has_room c; Et_laws.month_takes c f; Et_laws.handed_is c; Means_laws.good_is m f

let (answer_right @ total) (c : {c : et | has_place c}) : {u : unit | right_for c (Question_spec.answer c)} =
  let a = Question_spec.answer c in Question_spec.answer_def c; right_for_def c a; says_def c a; windows_are c; windows_told_def c; reasons_are c; window_reason_def c;
  ends_right_def (Window_plain.windows_question (asked_windows c)) (checks_of c) (says c a) a; Common_laws.alone_told 2Z;
  if window_reason c <> 0Z then begin Cell_spec.refuse_def (window_reason c); Common_laws.alone_told (window_reason c) end
  else begin
    let why = Et_spec.refusal c (Sheet_spec.trees_of c.stored) in if why <> 0Z then Common_laws.alone_told why
    else begin let f = Sheet_spec.trees_of c.stored in let m = Et_spec.chain_of c in good_is c; Question_spec.figures_def c (days_of c); Means_laws.figures_are m f (days_of c); Common_laws.begins_told (Question_spec.figures c (days_of c)) end end
let (answer_one @ total) (c : {c : et | has_place c}) (a : {a : t option list | right_for c a}) (b : {b : t option list | right_for c b}) : {u : unit | a === b} =
  right_for_def c a; right_for_def c b; says_def c a; says_def c b; reasons_are c; window_reason_def c; let q = Window_plain.windows_question (asked_windows c) in
  Common_laws.ends_one q (checks_of c) a b (says c a) (says c b)
    (fun _ -> let f = Sheet_spec.trees_of c.stored in let m = Et_spec.chain_of c in good_is c; let d = days_of c in Window_laws.first_same a b; (match a, b with _ :: r, _ :: s -> Means_laws.figures_one m f d r; Means_laws.figures_one m f d s | _ -> ()))

(* {1 One line} *)

let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} =
  let a = Question_spec.reply l in Question_spec.reply_def l; right_def l a; Et_format.line_is_written l; match et_in l with None -> Common_laws.alone_told 2Z | Some c -> answer_right c
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  right_def l a; right_def l b; Et_format.line_is_written l; match et_in l with None -> Common_laws.alone_one 2Z a b | Some c -> answer_one c a b
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  right_def l a;
  match et_in l with
  | None -> alone_def a 2Z; size_def a
  | Some c -> right_for_def c a; Common_laws.ends_some (Window_plain.windows_question (asked_windows c)) (checks_of c) (says c a) a
