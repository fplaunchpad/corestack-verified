(* What is right for a line: 2 alone when no question is written like this, and else what is right for its question. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Chain_spec

(* The windows of the question, as a question of native/images: 1, the way, its four numbers, how the windows end, and the zone. *)
let[@def] asked_windows (c : chain) : word list =
  let w (v : t) = Word (Some v) in [ w 1Z; w c.way; w c.w2; w c.w3; w c.w4; w c.w5; w c.how; w c.zone ]
(* The answer of native/images to it: a 0, how many windows, and the days of each. That it is right by the second statement there is said here again, and the laws
   there say that no other list is. *)
let[@def] windows_told (c : chain) : t option list = Window_spec.windows_reply (asked_windows c)
let[@def] days_of (c : chain) : t option list = match windows_told c with _ :: _ :: days -> days | _ -> []
let[@def] checks_of (c : chain) : check list =
  let l = asked_windows c in
  { code = 11Z; holds_ = Window_plain.windows_window l } :: { code = 12Z; holds_ = no_zone c.zone } :: { code = 13Z; holds_ = Window_plain.windows_size l } :: Plain_image.image_checks c
let[@def] says (c : chain) (a : t option list) : bool = Window_plain.windows_right (asked_windows c) (windows_told c) && (match a with _ :: r -> Plain_means.each_right c (days_of c) r | [] -> false)
let[@def] right_for (c : chain) (a : t option list) : bool = ends_right (not (Plain_image.uneven c c.shots) && Window_plain.windows_question (asked_windows c)) (checks_of c) (says c a) a
let[@def] right (l : word list) (a : t option list) : bool = match chain_in l with None -> alone a 2Z | Some c -> right_for c a
