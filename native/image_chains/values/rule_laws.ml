(* The answer of question_spec.ml is right for every line, and no other list of values is. The names are those that native/watershed_texts asks for. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Chain_spec
open Rule_plain

(* {1 The windows}  The line for native/images is the same in both statements. Its answer is one reason, or a 0, the number of the windows and their days. *)

let[@def] window_reason (c : chain) : t =
  let l = asked_windows c in
  if not (Window_plain.windows_question l) then 2Z else if Window_plain.windows_window l then 11Z else if no_zone c.zone then 12Z else if Window_plain.windows_size l then 13Z else 0Z
let (windows_are @ total) (c : chain) :
    {u : unit | let w = windows_told c in asked_windows c === Question_spec.window_line c && Window_plain.windows_right (asked_windows c) w
      && (if window_reason c <> 0Z then w === Cell_spec.refuse (window_reason c) else (match w with _ :: _ :: days -> days === days_of c | _ -> false))} =
  let l = asked_windows c in let w = windows_told c in asked_windows_def c; Question_spec.window_line_def c; windows_told_def c; days_of_def c; window_reason_def c; Window_laws.windows_told l; Window_plain.windows_right_def l w;
  let r = [ { code = 11Z; holds_ = Window_plain.windows_window l }; { code = 12Z; holds_ = no_zone (number_at l 7Z) }; { code = 13Z; holds_ = Window_plain.windows_size l } ] in
  ends_right_def (Window_plain.windows_question l) r (Window_plain.windows_say l w) w; first_reason_def r; (match r with _ :: s -> first_reason_def s; (match s with _ :: t -> first_reason_def t; first_reason_def [] | [] -> ()) | [] -> ());
  number_at_def l 7Z; word_at_def l 7Z; Common_laws.word_on l 0Z; Common_laws.word_on l 1Z; Common_laws.word_on l 2Z; Common_laws.word_on l 3Z; Common_laws.word_on l 4Z; Common_laws.word_on l 5Z; Common_laws.word_on l 6Z; Common_laws.word_on l 7Z; words_from_def l 0Z;
  let why = window_reason c in
  if why <> 0Z then begin Common_laws.alone_told why; Common_laws.alone_one why w (Cell_spec.refuse why) end
  else begin
    Window_plain.windows_say_def l w; let n = value w 1Z in value_def w 1Z; gives_def w 1Z n; out_def w 1Z; size_def w; match w with [] -> () | _ :: r -> out_def r 0Z; size_def r; (match r with [] -> () | _ :: _ -> ()) end
let (reasons_are @ total) (c : chain) :
    {u : unit | not (Window_plain.windows_question (asked_windows c)) || first_reason (checks_of c) = (if window_reason c <> 0Z then window_reason c else Image_spec.refusal c)} =
  window_reason_def c; let r = checks_of c in checks_of_def c; Range_laws.refusal_is c; first_reason_def r; match r with _ :: s -> first_reason_def s; (match s with _ :: t -> first_reason_def t | [] -> ()) | [] -> ()
let (good_is @ total) (c : {c : chain | Image_spec.refusal c = 0Z}) : {u : unit | Means_laws.good c} =
  Image_spec.refusal_def c; Range_laws.sensors_are c.sensors; Range_laws.scale_is c.scale; Means_laws.good_def c; Plain_values.bad_scale_def c.scale; Plain_values.off_def 1Z c.scale.Asked_spec.a 1_000_000_000Z; Plain_values.off_def 1Z c.scale.Asked_spec.b 1_000_000_000Z

(* {1 One question} *)

let (answer_right @ total) (c : chain) : {u : unit | right_for c (Question_spec.answer c)} =
  let a = Question_spec.answer c in Question_spec.answer_def c; right_for_def c a; says_def c a; Range_laws.even_is c c.shots; windows_are c; windows_told_def c; reasons_are c; window_reason_def c;
  ends_right_def (not (Plain_image.uneven c c.shots) && Window_plain.windows_question (asked_windows c)) (checks_of c) (says c a) a; Common_laws.alone_told 2Z;
  if not (Image_spec.is_even c c.shots) then ()
  else if window_reason c <> 0Z then begin Cell_spec.refuse_def (window_reason c); Common_laws.alone_told (window_reason c) end
  else begin
    let why = Image_spec.refusal c in if why <> 0Z then Common_laws.alone_told why
    else begin good_is c; Means_laws.figures_are c (days_of c); Common_laws.begins_told (Means_spec.figures c (Image_spec.all_seen c c.shots) (days_of c)) end end
let (answer_one @ total) (c : chain) (a : {a : t option list | right_for c a}) (b : {b : t option list | right_for c b}) : {u : unit | a === b} =
  right_for_def c a; right_for_def c b; says_def c a; says_def c b; reasons_are c; window_reason_def c; let q = not (Plain_image.uneven c c.shots) && Window_plain.windows_question (asked_windows c) in
  Common_laws.ends_one q (checks_of c) a b (says c a) (says c b)
    (fun _ -> good_is c; let d = days_of c in Window_laws.first_same a b; (match a, b with _ :: r, _ :: s -> Means_laws.figures_one c d r; Means_laws.figures_one c d s | _ -> ()))

(* {1 One line} *)

let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} =
  let a = Question_spec.reply l in Question_spec.reply_def l; right_def l a; match chain_in l with None -> Common_laws.alone_told 2Z | Some c -> answer_right c
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  right_def l a; right_def l b; match chain_in l with None -> Common_laws.alone_one 2Z a b | Some c -> answer_one c a b
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  right_def l a;
  match chain_in l with
  | None -> alone_def a 2Z; size_def a
  | Some c -> right_for_def c a; Common_laws.ends_some (not (Plain_image.uneven c c.shots) && Window_plain.windows_question (asked_windows c)) (checks_of c) (says c a) a

(* {1 The premises of ../lean}  For a question that is not refused, the numbers that [squared_right] puts into pair_spec.ml meet what the theorems of ../lean ask for: the scale is
   in its range, and each index, so also the two whose squares are in the middle, has a lower number above 0. *)

let rec (square_low @ total) (w : Frac_spec.frac) (l : {l : Frac_spec.frac list | Order_laws.all_up l}) : {u : unit | 0Z < (Plain_means.with_square w l).Frac_spec.low} =
  Plain_means.with_square_def w l; Order_laws.all_up_def l; match l with [] -> () | v :: r -> Order_laws.is_up_def v; Plain_means.unsigned_def v; square_low w r
let (for_lean @ total) (c : {c : chain | Image_spec.refusal c = 0Z}) (from : t) (behind : t) (j : t) :
    {u : unit | let l = Plain_means.values_of c Plain_means.Of_index from behind c.shots in Order_laws.all_up l && 0Z < (Plain_means.place_of_square l j).Frac_spec.low
      && 1Z <= c.scale.Asked_spec.a && c.scale.Asked_spec.a <= 1_000_000_000Z && 1Z <= c.scale.Asked_spec.b && c.scale.Asked_spec.b <= 1_000_000_000Z} =
  good_is c; Means_laws.good_def c; Image_spec.refusal_def c; Range_laws.scale_is c.scale; Plain_values.bad_scale_def c.scale; Plain_values.off_def 1Z c.scale.Asked_spec.a 1_000_000_000Z; Plain_values.off_def 1Z c.scale.Asked_spec.b 1_000_000_000Z; Means_laws.lists_are c from behind c.shots; let l = Plain_means.values_of c Plain_means.Of_index from behind c.shots in Plain_means.place_of_square_def l j; square_low (Plain_middle.at_place (Plain_means.squares l) j (Plain_means.squares l)) l
