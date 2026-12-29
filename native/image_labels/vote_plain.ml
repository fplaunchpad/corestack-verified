(* Sections 2 and 3 of rule_4.md a second time: a vote from a figure, and votes counted. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Row_plain

(* {1 A vote from a figure}  Places: 1 the figure, 2 how many ranges, and from place 3 on the two ends of each. *)

let[@def] rec in_a_range (l : word list) (i : t) (n : t) (v : t) : bool = 1Z <= n && ((number_at l i <= v && v <= number_at l (i + 1Z)) || in_a_range l (i + 2Z) (n - 1Z) v)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec bad_range (l : word list) (i : t) (n : t) : bool =
  1Z <= n && (number_at l i < -1_000_000_000_000Z || 1_000_000_000_000Z < number_at l (i + 1Z) || number_at l (i + 1Z) < number_at l i || bad_range l (i + 2Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] vote_question (l : word list) : bool = is_word l 1Z && is_number l 2Z && 0Z <= number_at l 2Z && amount l = 3Z + 2Z * number_at l 2Z && all_numbers l 3Z (2Z * number_at l 2Z)
let[@def] vote_checks (l : word list) : check list =
  [ { code = 13Z; holds_ = outside 1Z (number_at l 2Z) 20Z }; { code = 24Z; holds_ = bad_range l 3Z (number_at l 2Z) }; { code = 15Z; holds_ = wrong_at l 1Z (-1_000_000_000_000Z) 1_000_000_000_000Z } ]
let[@def] vote_say (l : word list) (a : t option list) : bool =
  match a with [ _; v ] -> (match v with None -> is_mark l 1Z | Some v -> is_number l 1Z && v = flag (in_a_range l 3Z (number_at l 2Z) (number_at l 1Z))) | _ -> false
let[@def] vote_right (l : word list) (a : t option list) : bool = ends_right (vote_question l) (vote_checks l) (vote_say l a) a

(* {1 Votes counted}  How many of the votes are [v], and how many are missing. *)

let[@def] rec votes_like (votes : t option list) (v : t) : t = match votes with [] -> 0Z | w :: rest -> votes_like rest v + flag (is_value w v)
let[@def] rec votes_gone (votes : t option list) : t = match votes with [] -> 0Z | w :: rest -> votes_gone rest + flag (is_gone w)
(* How many count. [gap] is 0 for no, 1 for skip, 2 for sure and 3 for all. *)
let[@def] turnout (gap : t) (votes : t option list) : t = if gap = 1Z then size votes - votes_gone votes else size votes
(* Why there is no answer, when [need] have to say yes: 1 no vote was given, 2 none counts, 3 one is missing, 4 those that are missing decide. *)
let[@def] why_open (gap : t) (votes : t option list) (need : t) : t =
  if size votes = 0Z then 1Z
  else if gap = 1Z then (if votes_gone votes = size votes then 2Z else 0Z)
  else if gap = 2Z then (if need <= votes_like votes 1Z || votes_like votes 1Z + votes_gone votes < need then 0Z else 4Z)
  else if gap = 3Z && votes_gone votes <> 0Z then 3Z
  else 0Z
let[@def] verdict (gap : t) (votes : t option list) (need : t) (v : t option) : bool =
  if why_open gap votes need <> 0Z then is_gone v else is_value v (flag (need <= votes_like votes 1Z))
(* The six values: the answer, the reason, yes, no, missing and the need. *)
let[@def] counted_say (gap : t) (votes : t option list) (need : t) (r : t option list) : bool =
  match r with
  | [ v; why; yes; no; missing; needed ] ->
    verdict gap votes need v && is_value why (why_open gap votes need) && is_value yes (votes_like votes 1Z) && is_value no (votes_like votes 0Z) && is_value missing (votes_gone votes)
    && (if turnout gap votes = 0Z then is_gone needed else is_value needed need)
  | _ -> false

(* Places: 1 gap, 2 how many votes, 3 how many needs, and from place 4 on the votes and then the needs. *)
let[@def] counted_question (l : word list) : bool =
  let n = number_at l 2Z in let k = number_at l 3Z in
  all_numbers l 1Z 3Z && not (outside 0Z (number_at l 1Z) 3Z) && 0Z <= n && 0Z <= k && amount l = 4Z + n + k && all_words l 4Z n && all_numbers l (4Z + n) k
let[@def] counted_checks (l : word list) : check list =
  let n = number_at l 2Z in
  [ { code = 13Z; holds_ = 101Z <= n || number_at l 3Z <> n }; { code = 25Z; holds_ = some_wrong l (4Z + n) (number_at l 3Z) 1Z 100Z }; { code = 26Z; holds_ = some_wrong l 4Z n 0Z 1Z } ]
let[@def] counted_right (l : word list) (a : t option list) : bool =
  let n = number_at l 2Z in let gap = number_at l 1Z in let votes = values_at l 4Z n in
  ends_right (counted_question l) (counted_checks l) (match a with [] -> false | _ :: r -> counted_say gap votes (number_at l (3Z + n + turnout gap votes)) r) a
