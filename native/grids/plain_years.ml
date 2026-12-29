(* The second statement of section 6. The years have numbers from 1, and each question is asked of a year by its number. *)
open Bigint
open Plain
type choice = Years_spec.tie

let[@def] rec in_year (y : t) (l : t option list) : t option = match l with [] -> None | v :: rest -> if y = 1Z then v else in_year (y - 1Z) rest
(* What the year [y] votes for: a class, 14 for "missing", or 0 for no vote. *)
let[@def] ballot (skip : bool) (l : t option list) (y : t) : t = match in_year y l with Some c -> c | None -> if skip then 0Z else 14Z
(* The votes for [c] in the years from 1 to [y]. *)
let[@def] rec polled (skip : bool) (l : t option list) (c : t) (y : t) : t = if y <= 0Z then 0Z else polled skip l c (y - 1Z) + yes (ballot skip l y = c)
[@@decreases if y <= 0Z then 0Z else y]
let[@def] polls (skip : bool) (l : t option list) (c : t) : t = polled skip l c (amount l)
(* None of the classes from 1 to [k] has more votes than [c]. *)
let[@def] rec none_better (skip : bool) (l : t option list) (c : t) (k : t) : bool = k <= 0Z || (polls skip l k <= polls skip l c && none_better skip l c (k - 1Z))
[@@decreases if k <= 0Z then 0Z else k]
let[@def] leads (skip : bool) (l : t option list) (c : t) : bool = 0Z < c && 0Z < polls skip l c && none_better skip l c 14Z
let[@def] rec leading (skip : bool) (l : t option list) (k : t) : t = if k <= 0Z then 0Z else leading skip l (k - 1Z) + yes (leads skip l k)
[@@decreases if k <= 0Z then 0Z else k]

(* {1 Which leader}  0 when there is none. *)

(* The lowest of the classes from 1 to [k] that leads. *)
let[@def] rec lowest_ahead (skip : bool) (l : t option list) (k : t) : t =
  if k <= 0Z then 0Z else let lower = lowest_ahead skip l (k - 1Z) in if lower <> 0Z then lower else if leads skip l k then k else 0Z
[@@decreases if k <= 0Z then 0Z else k]
(* What the year votes for, when this leads and the year is one of those that are given. *)
let[@def] leader_in (skip : bool) (l : t option list) (y : t) : t = if 1Z <= y && y <= amount l && leads skip l (ballot skip l y) then ballot skip l y else 0Z
(* From the year [y] back to the first. *)
let[@def] rec latest_ahead (skip : bool) (l : t option list) (y : t) : t = if y <= 0Z then 0Z else let c = leader_in skip l y in if c <> 0Z then c else latest_ahead skip l (y - 1Z)
[@@decreases if y <= 0Z then 0Z else y]
(* The two years with |2 y - (Y + 1)| = [d], the earlier first, and then those with [d] + 1, up to Y - 1. *)
let[@def] rec nearest_ahead (skip : bool) (l : t option list) (d : t) : t =
  if amount l <= d then 0Z
  else if (amount l + 1Z - d) mod 2Z = 0Z then
    let c = leader_in skip l ((amount l + 1Z - d) / 2Z) in
    if c <> 0Z then c else let c = leader_in skip l ((amount l + 1Z + d) / 2Z) in if c <> 0Z then c else nearest_ahead skip l (d + 1Z)
  else nearest_ahead skip l (d + 1Z)
[@@decreases if amount l <= d then 0Z else amount l - d]

let[@def] some_class (c : t) : t option = if 1Z <= c && c <= 13Z then Some c else None
let[@def] class_said (skip : bool) (tie : choice) (l : t option list) : t =
  if leading skip l 14Z = 1Z then lowest_ahead skip l 14Z
  else match tie with Low -> lowest_ahead skip l 14Z | Middle -> nearest_ahead skip l 0Z | Late -> latest_ahead skip l (amount l) | Leave -> 0Z
let[@def] rec classes_known (l : t option list) : t = match l with [] -> 0Z | v :: rest -> classes_known rest + (match v with None -> 0Z | Some _ -> 1Z)
let[@def] pixel_classes (skip : bool) (tie : choice) (l : t option list) : t list =
  let c = lowest_ahead skip l 14Z in
  follow (maybe_said (some_class (class_said skip tie l))) [ (if c = 0Z then 0Z else polls skip l c); classes_known l; yes (2Z <= leading skip l 14Z) ]
let[@def] rec years_said (skip : bool) (tie : choice) (pixels : t option list list) : t list = match pixels with [] -> [] | l :: rest -> follow (pixel_classes skip tie l) (years_said skip tie rest)
let[@def] years_reasons (years : t) (pixels : t option list list) : reason list = [ { given_out = [ 60Z ]; holds_ = out 1Z years 100Z }; { given_out = [ 61Z ]; holds_ = one_row_out 1Z 13Z pixels } ]
