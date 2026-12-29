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
  if k = 1Z then Window_laws.windows_told l else if k = 2Z then Window_laws.images_told l else if k = 3Z then Figure_laws.figure_told l else if k = 4Z then Class_laws.class_told l else if k = 5Z then Month_laws.month_told l
  else if k = 6Z then Value_laws.difference_told l else if k = 7Z then Value_laws.speed_told l else if k = 8Z then Value_laws.valid_told l else if k = 9Z then Gap_laws.gap_told l else if k = 10Z then Figures_laws.figures_told l else if k = 11Z then Together_laws.months_told l else ()
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  right_def l a; right_def l b;
  let k = number_at l 0Z in
  if k = 1Z then Window_laws.windows_one l a b else if k = 2Z then Window_laws.images_one l a b else if k = 3Z then Figure_laws.figure_one l a b else if k = 4Z then Class_laws.class_one l a b else if k = 5Z then Month_laws.month_one l a b
  else if k = 6Z then Value_laws.difference_one l a b else if k = 7Z then Value_laws.speed_one l a b else if k = 8Z then Value_laws.valid_one l a b else if k = 9Z then Gap_laws.gap_one l a b
  else if k = 10Z then Figures_laws.figures_one l a b else if k = 11Z then Together_laws.months_one l a b else alone_one 2Z a b
(* A right answer has a value at least. An empty one cannot begin with a reason or a 0. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  right_def l a;
  match a with
  | _ :: _ -> ()
  | [] ->
    let k = number_at l 0Z in alone_def a 2Z; size_def a;
    let no (question : bool) (reasons : check list) (says : bool) : {u : unit | not (ends_right question reasons says [])} = if ends_right question reasons says [] then ends_some question reasons says [] else () in
    if k = 1Z then begin Window_plain.windows_right_def l a; no (Window_plain.windows_question l) [ { code = 11Z; holds_ = Window_plain.windows_window l }; { code = 12Z; holds_ = no_zone (number_at l 7Z) }; { code = 13Z; holds_ = Window_plain.windows_size l } ] (Window_plain.windows_say l a) end
    else if k = 2Z then begin Window_plain.images_right_def l a; 
      no (Window_plain.images_question l)
        [ { code = 11Z; holds_ = no_window (number_at l 1Z) (number_at l 2Z) }; { code = 12Z; holds_ = no_zone (number_at l 3Z) }; { code = 13Z; holds_ = 100_001Z <= number_at l 4Z }; { code = 14Z; holds_ = Window_plain.odd_time (words_from l 5Z) } ]
        (Window_plain.images_say l a) end
    else if k = 3Z then begin Figure_plain.figure_right_def l a; no (Figure_plain.figure_question l) (Figure_plain.figure_checks l) (Figure_plain.figure_say l a) end
    else if k = 4Z then begin Class_plain.class_right_def l a; no (Class_plain.class_question l) (Class_plain.class_checks l) (Class_plain.class_say l a) end
    else if k = 5Z then begin Month_plain.month_right_def l a; no (Month_plain.month_question l) (Month_plain.month_checks l) (Month_plain.month_say l a) end
    else if k = 6Z then begin Value_plain.difference_right_def l a; no (Value_plain.difference_question l) [ { code = 15Z; holds_ = Value_plain.too_far l 2Z 1_000_000_000Z || Value_plain.too_far l 3Z 1_000_000_000Z } ] (Value_plain.difference_say l a) end
    else if k = 7Z then begin Value_plain.speed_right_def l a; no (Value_plain.speed_question l) [ { code = 15Z; holds_ = Value_plain.too_far l 1Z 500_000_000Z || Value_plain.too_far l 2Z 500_000_000Z } ] (Value_plain.speed_say l a) end
    else if k = 8Z then begin
      Value_plain.valid_right_def l a; let most = 1_000_000_000Z in
      no (Value_plain.valid_question l) [ { code = 15Z; holds_ = Value_plain.too_far l 1Z most || Value_plain.too_far l 2Z most || number_at l 2Z < number_at l 1Z || Value_plain.too_far l 3Z most } ] (Value_plain.valid_say l a) end
    else if k = 9Z then begin Gap_plain.gap_right_def l a; no (Gap_plain.gap_question l) (Gap_plain.gap_checks l) (Gap_plain.gap_say l a) end
    else if k = 10Z then begin Figures_plain.figures_right_def l a; no (Figures_plain.figures_question l) (Figures_plain.figures_checks l) (Figures_plain.figures_say l a) end
    else if k = 11Z then begin
      Months_plain.months_right_def l a;
      no (Months_plain.months_question l) (Months_plain.months_checks l)
        (Window_plain.windows_right (Months_plain.zoneless_line l) (Figures_plain.windows_part a) && Months_plain.cells_right l (Figures_plain.back_of (Figures_plain.windows_part a) 2Z) (Figures_plain.figures_part a)) end
    else ()
