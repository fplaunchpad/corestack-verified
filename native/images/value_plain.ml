(* Section 6 of rule_1.md a second time: the value of one image. The answer is a 0 and one value. *)
open Bigint
open Word_spec
open Plain
open Common_plain

(* A number or the mark stands at place [i]; and a number there is more than [most] away from 0. *)
let[@def] is_word (l : word list) (i : t) : bool = is_number l i || is_mark l i
let[@def] too_far (l : word list) (i : t) (most : t) : bool = is_number l i && (most < number_at l i || number_at l i < 0Z - most)

(* {1 The difference}  Places: 1 both, 2 the near value, 3 the red one. *)

let[@def] difference_question (l : word list) : bool = amount l = 4Z && is_number l 1Z && (number_at l 1Z = 0Z || number_at l 1Z = 1Z) && is_word l 2Z && is_word l 3Z
let[@def] difference_say (l : word list) (a : t option list) : bool =
  let p = number_at l 2Z in let q = number_at l 3Z in
  let none = is_mark l 2Z || is_mark l 3Z || p < 0Z || q < 0Z || (p = 0Z && q = 0Z && number_at l 1Z = 0Z) in
  match a with
  | [ _; v ] -> (match v with None -> none | Some r -> not none && (if p = 0Z && q = 0Z then r = 0Z else is_nearest (1_000_000Z * p - 1_000_000Z * q) (p + q) r))
  | _ -> false
let[@def] difference_right (l : word list) (a : t option list) : bool =
  ends_right (difference_question l) [ { code = 15Z; holds_ = too_far l 2Z 1_000_000_000Z || too_far l 3Z 1_000_000_000Z } ] (difference_say l a) a

(* {1 The speed}  Places: 1 and 2 the two parts. *)

let[@def] speed_question (l : word list) : bool = amount l = 3Z && is_word l 1Z && is_word l 2Z
let[@def] speed_say (l : word list) (a : t option list) : bool =
  let s = number_at l 1Z * number_at l 1Z + number_at l 2Z * number_at l 2Z in
  match a with
  | [ _; v ] -> (match v with None -> is_mark l 1Z || is_mark l 2Z | Some r -> is_number l 1Z && is_number l 2Z && 0Z <= r && s <= r * r && (r = 0Z || (r - 1Z) * (r - 1Z) < s))
  | _ -> false
let[@def] speed_right (l : word list) (a : t option list) : bool = ends_right (speed_question l) [ { code = 15Z; holds_ = too_far l 1Z 500_000_000Z || too_far l 2Z 500_000_000Z } ] (speed_say l a) a

(* {1 A valid value}  Places: 1 lo, 2 hi, 3 the value. *)

let[@def] valid_question (l : word list) : bool = amount l = 4Z && is_number l 1Z && is_number l 2Z && is_word l 3Z
let[@def] valid_say (l : word list) (a : t option list) : bool =
  let x = number_at l 3Z in let none = is_mark l 3Z || outside (number_at l 1Z) x (number_at l 2Z) in
  match a with [ _; v ] -> (match v with None -> none | Some r -> not none && r = x) | _ -> false
let[@def] valid_right (l : word list) (a : t option list) : bool =
  ends_right (valid_question l)
    [ { code = 15Z; holds_ = too_far l 1Z 1_000_000_000Z || too_far l 2Z 1_000_000_000Z || number_at l 2Z < number_at l 1Z || too_far l 3Z 1_000_000_000Z } ] (valid_say l a) a
