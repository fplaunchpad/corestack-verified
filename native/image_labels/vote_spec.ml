(* Sections 2 and 3 of rule_4.md: a vote from a figure, and votes counted. Definition.

   The questions are [1 v n] with [n] ranges of two numbers, and [2 gap n k] with [n] votes and [k] needs. A vote is 1, 0 or M. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec

(* {1 A vote from a figure} *)

type range = { low : t; high : t }
let[@def] rec in_some (v : t) (l : range list) : bool = match l with [] -> false | r :: rest -> from_to r.low v r.high || in_some v rest
let[@def] vote_of (v : t option) (l : range list) : t option = match v with None -> None | Some v -> Some (if in_some v l then 1Z else 0Z)
let[@def] rec are_ranges (l : word list) : bool = match l with [] -> true | Word (Some _) :: Word (Some _) :: rest -> are_ranges rest | _ -> false
let[@def] rec ranges_of (l : word list) : range list = match l with Word (Some low) :: Word (Some high) :: rest -> { low; high } :: ranges_of rest | _ -> []
let[@def] rec how_many_ranges (l : range list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many_ranges rest
let[@def] rec good_ranges (l : range list) : bool = match l with [] -> true | r :: rest -> is_measure r.low && is_measure r.high && r.low <= r.high && good_ranges rest
(* Reasons: 13 Size, 24 Range, 15 Value. *)
let[@def] vote_reply (l : word list) : t option list =
  match l with
  | _ :: Word v :: Word (Some n) :: rest ->
    let ranges = ranges_of rest in
    if not (are_ranges rest && how_many_ranges ranges = n) then refuse 2Z
    else if not (from_to 1Z n 20Z) then refuse 13Z
    else if not (good_ranges ranges) then refuse 24Z
    else if not (is_allowed v) then refuse 15Z
    else [ Some 0Z; vote_of v ranges ]
  | _ -> refuse 2Z

(* {1 Votes counted}  [gap] is 0 for no, 1 for skip, 2 for sure and 3 for all. *)

let[@def] rec yes_of (l : t option list) : t = match l with [] -> 0Z | v :: rest -> (match v with Some v -> if v = 1Z then 1Z else 0Z | None -> 0Z) + yes_of rest
let[@def] rec no_of (l : t option list) : t = match l with [] -> 0Z | v :: rest -> (match v with Some v -> if v = 1Z then 0Z else 1Z | None -> 0Z) + no_of rest
let[@def] rec missing_of (l : t option list) : t = match l with [] -> 0Z | v :: rest -> (match v with Some _ -> 0Z | None -> 1Z) + missing_of rest

(* The answer, its reason, the three numbers and the need. *)
type outcome = { vote : t option; reason : t; yes : t; no : t; missing : t; need : t option }
let[@def] decide (gap : t) (needs : t list) (yes : t) (no : t) (missing : t) : outcome =
  let n = yes + no + missing in let c = if gap = 1Z then yes + no else n in
  if c = 0Z then { vote = None; reason = (if n = 0Z then 1Z else 2Z); yes; no; missing; need = None }
  else
    let need = Figure_spec.number_in needs c in
    let reason = if gap = 3Z && 0Z < missing then 3Z else if gap = 2Z && yes < need && need <= yes + missing then 4Z else 0Z in
    { vote = (if reason <> 0Z then None else Some (if need <= yes then 1Z else 0Z)); reason; yes; no; missing; need = Some need }
let[@def] counted (gap : t) (needs : t list) (votes : t option list) : outcome = decide gap needs (yes_of votes) (no_of votes) (missing_of votes)
let[@def] outcome_put (x : outcome) (rest : t option list) : t option list = x.vote :: Some x.reason :: Some x.yes :: Some x.no :: Some x.missing :: x.need :: rest
let[@def] all_votes (l : t option list) : bool = all_between 0Z 1Z l
(* Reasons: 13 Size, 25 Need, 26 Vote. *)
let[@def] counted_reply (l : word list) : t option list =
  match l with
  | _ :: Word (Some gap) :: Word (Some n) :: Word (Some k) :: rest ->
    let later = past n rest in
    if not (from_to 0Z gap 3Z && 0Z <= n && 0Z <= k && are_figures n rest && are_numbers k later && words later = k) then refuse 2Z
    else if not (n <= 100Z && k = n) then refuse 13Z
    else
      let votes = figures_of n rest in let needs = numbers_of k later in
      if not (all_from_to 1Z 100Z needs) then refuse 25Z else if not (all_votes votes) then refuse 26Z else Some 0Z :: outcome_put (counted gap needs votes) []
  | _ -> refuse 2Z
