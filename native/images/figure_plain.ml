(* Section 3 of rule_1.md a second time: a figure of the images of one window.

   Places: 1 what, 2 p, 3 how the limit is given, 4 twice the limit, 5 the reason of the other question, 6 no_image, 7 no_value, 8 none_kept, 9 a, 10 b, 11 how
   many images, and from place 12 on their values. *)
open Bigint
open Word_spec
open Plain
open Common_plain

(* {1 Which lines are a question, and the refusals} *)

let[@def] rec some_odd (w : word list) : bool = match w with [] -> false | v :: rest -> (match v with Odd -> true | Word _ -> some_odd rest)
let[@def] is_flag (l : word list) (i : t) : bool = is_number l i && (number_at l i = 0Z || number_at l i = 1Z)
let[@def] limit_question (l : word list) : bool =
  let why = number_at l 5Z in is_number l 5Z
  && (if is_mark l 4Z then number_at l 3Z = 2Z && (why = 1Z || why = 2Z || why = 3Z)
      else is_number l 4Z && ((number_at l 3Z = 0Z && number_at l 4Z = 0Z && why = 0Z) || (number_at l 3Z = 1Z && why = 0Z) || (number_at l 3Z = 2Z && not (outside 0Z why 3Z))))
let[@def] figure_question (l : word list) : bool =
  is_number l 1Z && not (outside 0Z (number_at l 1Z) 4Z) && is_number l 2Z && is_number l 3Z && limit_question l && is_flag l 6Z && is_flag l 7Z && is_flag l 8Z
  && is_number l 9Z && is_number l 10Z && is_number l 11Z && amount l = 12Z + number_at l 11Z && not (some_odd (words_from l 12Z))
let[@def] rec some_outside (w : word list) (low : t) (high : t) : bool = match w with [] -> false | v :: rest -> (match v with Word (Some x) -> outside low x high | _ -> false) || some_outside rest low high
let[@def] odd_scale (l : word list) (i : t) : bool = number_at l i <= 0Z || 100_001Z <= number_at l i || number_at l (i + 1Z) <= 0Z || 100_001Z <= number_at l (i + 1Z)
let[@def] figure_checks (l : word list) : check list =
  [ { code = 13Z; holds_ = 10_001Z <= number_at l 11Z };
    { code = 15Z; holds_ = some_outside (words_from l 12Z) (-1_000_000_000Z) 1_000_000_000Z || outside (-2_000_000_000Z) (number_at l 4Z) 2_000_000_000Z };
    { code = 16Z; holds_ = number_at l 1Z = 4Z && outside 0Z (number_at l 2Z) 100Z }; { code = 17Z; holds_ = odd_scale l 9Z } ]

(* {1 Counts}  A value counts when it is above the limit, if there is one. Nothing is put in order here. *)

type bar = { free : bool; twice : t }
let[@def] counts (x : bar) (v : t) : bool = x.free || x.twice < v + v
let[@def] rec there (w : word list) : t = match w with [] -> 0Z | v :: rest -> (match v with Word (Some _) -> there rest + 1Z | _ -> there rest)
let[@def] rec counted (x : bar) (w : word list) : t = match w with [] -> 0Z | v :: rest -> (match v with Word (Some v) -> counted x rest + flag (counts x v) | _ -> counted x rest)
let[@def] rec added (x : bar) (w : word list) : t = match w with [] -> 0Z | v :: rest -> (match v with Word (Some v) -> added x rest + (if counts x v then v else 0Z) | _ -> added x rest)
(* How many of those that count are smaller than [y], and how many are larger. *)
let[@def] rec below (x : bar) (y : t) (w : word list) : t = match w with [] -> 0Z | v :: rest -> (match v with Word (Some v) -> below x y rest + flag (counts x v && v < y) | _ -> below x y rest)
let[@def] rec beyond (x : bar) (y : t) (w : word list) : t = match w with [] -> 0Z | v :: rest -> (match v with Word (Some v) -> beyond x y rest + flag (counts x v && y < v) | _ -> beyond x y rest)
(* [y] is number [j] of those that count, from small to large: fewer than [j] are smaller, and no more are larger than come behind number [j]. *)
let[@def] has_rank (x : bar) (all : word list) (j : t) (y : t) : bool = below x y all < j && beyond x y all <= counted x all - j
(* The first value in [w] of which this holds, 0 when there is none. *)
let[@def] rec of_rank (x : bar) (all : word list) (j : t) (w : word list) : t =
  match w with [] -> 0Z | v :: rest -> (match v with Word (Some v) -> if counts x v && has_rank x all j v then v else of_rank x all j rest | _ -> of_rank x all j rest)

(* {1 The answer} *)

(* The smallest number from 1 on that is at least k p / 100, and the smallest above it that is not behind the last. *)
let[@def] lower_rank (k : t) (p : t) : t = if p = 0Z then 1Z else 0Z - (0Z - k * p) / 100Z
let[@def] upper_rank (k : t) (p : t) : t = if p = 100Z then k else k * p / 100Z + 1Z
(* The figure is this over that, before the scale. *)
let[@def] is_result (l : word list) (x : bar) (r : t) : bool =
  let w = words_from l 12Z in let what = number_at l 1Z in let p = number_at l 2Z in let k = counted x w in let a = number_at l 9Z in let b = number_at l 10Z in
  if what = 0Z then is_nearest (added x w * a) b r
  else if what = 1Z then is_nearest (k * a) b r
  else if what = 2Z then is_nearest (added x w * a) (k * b) r
  else if what = 3Z then is_nearest (of_rank x w k w * a) b r
  else is_nearest ((of_rank x w (lower_rank k p) w + of_rank x w (upper_rank k p) w) * a) (2Z * b) r
let[@def] is_value (v : t option) (w : t) : bool = match v with Some v -> v = w | None -> false
let[@def] is_gone (v : t option) : bool = match v with Some _ -> false | None -> true
let[@def] figure_say (l : word list) (a : t option list) : bool =
  let w = words_from l 12Z in let x = { free = number_at l 3Z = 0Z; twice = number_at l 4Z } in
  match a with
  | [ _; v; why; images; known; kept ] ->
    if is_mark l 4Z then is_gone v && is_value why (number_at l 5Z) && is_gone images && is_gone known && is_gone kept
    else
      is_value images (number_at l 11Z) && is_value known (there w) && is_value kept (counted x w)
      && (let reason = if number_at l 11Z = 0Z then 1Z else if there w = 0Z then 2Z else if counted x w = 0Z then 3Z else 0Z in
          is_value why reason
          && (if reason = 0Z then (match v with Some r -> is_result l x r | None -> false) else if number_at l (5Z + reason) = 1Z then is_value v 0Z else is_gone v))
  | _ -> false
let[@def] figure_right (l : word list) (a : t option list) : bool = ends_right (figure_question l) (figure_checks l) (figure_say l a) a
