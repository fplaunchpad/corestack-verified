(* Section 5 of rule_4.md a second time: the nearest centre.

   Places: 1 how many dates, 2 how many centres, 3 how many classes are left out, 4 least, and from place 5 on the series, then those classes, and then the centres,
   each its class and a value for each date. A centre is said by the place [p] of its class. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Row_plain

(* {1 One centre} *)

(* How many of the [n] places from [i] on have a number. *)
let[@def] rec known_in (l : word list) (i : t) (n : t) : t = if n <= 0Z then 0Z else known_in l (i + 1Z) (n - 1Z) + flag (is_number l i)
[@@decreases if n < 0Z then 0Z else n]
(* None of the [n] dates has a number in the series, at [i], and none in the centre, at [p]. *)
let[@def] rec no_hole (l : word list) (i : t) (p : t) (n : t) : bool = n <= 0Z || ((not (is_number l i) || is_number l p) && no_hole l (i + 1Z) (p + 1Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec apart_by (l : word list) (i : t) (p : t) (n : t) : t =
  if n <= 0Z then 0Z else apart_by l (i + 1Z) (p + 1Z) (n - 1Z) + (if is_number l i && is_number l p then (number_at l p - number_at l i) * (number_at l p - number_at l i) else 0Z)
[@@decreases if n < 0Z then 0Z else n]
(* The centre at place [p] is in use, and its class is not [but]. *)
let[@def] usable (l : word list) (but : t option) (p : t) : bool =
  let n = number_at l 1Z in is_number l p && not (one_of l (5Z + n) (number_at l 3Z) (number_at l p)) && not (is_value but (number_at l p)) && no_hole l 5Z (p + 1Z) n
let[@def] far_from (l : word list) (p : t) : t = apart_by l 5Z (p + 1Z) (number_at l 1Z)

(* {1 The centres}  [m] centres from place [p] on. *)

let[@def] rec none_usable (l : word list) (but : t option) (p : t) (m : t) : bool = m <= 0Z || (not (usable l but p) && none_usable l but (p + number_at l 1Z + 1Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec none_nearer (l : word list) (but : t option) (d : t) (p : t) (m : t) : bool = m <= 0Z || ((not (usable l but p) || d <= far_from l p) && none_nearer l but d (p + number_at l 1Z + 1Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
(* The first one that is as far as [d]: its class is [c], and its number is [q] when the one at place [p] is number [i]. *)
let[@def] rec first_so_far (l : word list) (but : t option) (d : t) (p : t) (m : t) (i : t) (c : t) (q : t option) : bool =
  1Z <= m
  && (if usable l but p && far_from l p = d then number_at l p = c && (match q with Some q -> q = i | None -> true) else first_so_far l but d (p + number_at l 1Z + 1Z) (m - 1Z) (i + 1Z) c q)
[@@decreases if m < 0Z then 0Z else m]

(* {1 The question} *)

let[@def] rec centres_there (l : word list) (p : t) (m : t) : bool =
  let n = number_at l 1Z in if m <= 0Z then amount l = p else is_number l p && all_words l (p + 1Z) n && centres_there l (p + n + 1Z) (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec odd_kind (l : word list) (p : t) (m : t) : bool = 1Z <= m && (outside 0Z (number_at l p) 255Z || odd_kind l (p + number_at l 1Z + 1Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec odd_values (l : word list) (p : t) (m : t) : bool = 1Z <= m && (some_wrong l (p + 1Z) (number_at l 1Z) (-1_000_000Z) 1_000_000Z || odd_values l (p + number_at l 1Z + 1Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] first_centre (l : word list) : t = 5Z + number_at l 1Z + number_at l 3Z
let[@def] nearest_question (l : word list) : bool =
  let n = number_at l 1Z in let j = number_at l 3Z in
  all_numbers l 1Z 4Z && 0Z <= n && 0Z <= number_at l 2Z && 0Z <= j && all_words l 5Z n && all_numbers l (5Z + n) j && centres_there l (first_centre l) (number_at l 2Z)
let[@def] nearest_checks (l : word list) : check list =
  let n = number_at l 1Z in let m = number_at l 2Z in let j = number_at l 3Z in let p = first_centre l in
  [ { code = 13Z; holds_ = outside 1Z n 1_000Z || 1_001Z <= m || 257Z <= j }; { code = 18Z; holds_ = some_wrong l (5Z + n) j 0Z 255Z || odd_kind l p m };
    { code = 15Z; holds_ = some_wrong l 5Z n (-1_000_000Z) 1_000_000Z || odd_values l p m }; { code = 20Z; holds_ = outside 1Z (number_at l 4Z) n } ]
let[@def] nearest_say (l : word list) (a : t option list) : bool =
  let k = known_in l 5Z (number_at l 1Z) in let p = first_centre l in let m = number_at l 2Z in
  match a with
  | [ _; c; why; place; d; next; next_d; dates ] ->
    is_value dates k
    && (if k < number_at l 4Z || none_usable l None p m then is_value why (if k < number_at l 4Z then 1Z else 2Z) && is_gone c && is_gone place && is_gone d && is_gone next && is_gone next_d
        else
          is_value why 0Z
          && (match c, place, d with
              | Some c_, Some _, Some d ->
                none_nearer l None d p m && first_so_far l None d p m 1Z c_ place
                && (match next, next_d with
                    | None, None -> none_usable l c p m
                    | Some e, Some f -> none_nearer l c f p m && first_so_far l c f p m 1Z e None
                    | _ -> false)
              | _ -> false))
  | _ -> false
let[@def] nearest_right (l : word list) (a : t option list) : bool = ends_right (nearest_question l) (nearest_checks l) (nearest_say l a) a
