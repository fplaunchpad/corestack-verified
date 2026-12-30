(* What is right for a line: 2 alone when no question is written like this, and else what is right for its question. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Pet_asked

(* The windows of the question, as a question of native/images: 1, the way, its four numbers, how the windows end, and the zone, which is 0. *)
let[@def] asked_windows (c : pet) : word list =
  let w (v : t) = Word (Some v) in [ w 1Z; w c.way; w c.w2; w c.w3; w c.w4; w c.w5; w c.how; w 0Z ]
(* The answer of native/images to it: a 0, how many windows, and the days of each. That it is right by the second statement there is said here again, and the laws
   there say that no other list is. *)
let[@def] windows_told (c : pet) : t option list = Window_spec.windows_reply (asked_windows c)
let[@def] days_of (c : pet) : t option list = match windows_told c with _ :: _ :: days -> days | _ -> []
let[@def] checks_of (c : pet) : check list =
  let l = asked_windows c in
  { code = 11Z; holds_ = Window_plain.windows_window l } :: { code = 13Z; holds_ = Window_plain.windows_size l } :: Pet_plain.pet_checks c
let[@def] says (c : pet) (a : t option list) : bool = Window_plain.windows_right (asked_windows c) (windows_told c) && (match a with _ :: r -> Pet_plain.month_right c (days_of c) r | [] -> false)
let[@def] right_for (c : pet) (a : t option list) : bool = ends_right (Window_plain.windows_question (asked_windows c)) (checks_of c) (says c a) a
let[@def] right (l : word list) (a : t option list) : bool = match pet_in l with None -> alone a 2Z | Some c -> right_for c a
