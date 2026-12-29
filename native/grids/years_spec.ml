(* Section 6: the most frequent class of a pixel over years. Definition. [l] has the class of each year, the oldest first. "Missing" is the class 14 where it
   can be voted for, so it comes after 13. *)
open Bigint
open Basic_spec
open Land_spec

type tie = Low | Middle | Late | Leave

(* A year that is a vote for [c]. With [skip] a year without a class is no vote. *)
let[@def] is_vote (skip : bool) (c : t) (v : t option) : bool = match v with None -> not skip && c = 14Z | Some k -> k = c
let[@def] rec votes_for (skip : bool) (c : t) (l : t option list) : t = match l with [] -> 0Z | v :: rest -> one_if (is_vote skip c v) + votes_for skip c rest
let[@def] larger (a : t) (b : t) : t = if a < b then b else a
(* The most votes of one of the classes from 1 to [c]. *)
let[@def] rec most_votes (skip : bool) (l : t option list) (c : t) : t = if c < 1Z then 0Z else larger (votes_for skip c l) (most_votes skip l (c - 1Z))
[@@decreases if c < 1Z then 0Z else c]
(* The leaders have [m] votes. How many of the classes from [c] on do, and the lowest of them, 0 for none. *)
let[@def] rec leaders (skip : bool) (l : t option list) (m : t) (c : t) : t = if 14Z < c then 0Z else one_if (votes_for skip c l = m) + leaders skip l m (c + 1Z)
[@@decreases if 14Z < c then 0Z else 15Z - c]
let[@def] rec lowest_leader (skip : bool) (l : t option list) (m : t) (c : t) : t = if 14Z < c then 0Z else if votes_for skip c l = m then c else lowest_leader skip l m (c + 1Z)
[@@decreases if 14Z < c then 0Z else 15Z - c]

(* The leader that a year voted for, 0 when it voted for none. *)
let[@def] led_by (skip : bool) (all : t option list) (m : t) (v : t option) : t =
  match v with None -> if not skip && votes_for skip 14Z all = m then 14Z else 0Z | Some c -> if votes_for skip c all = m then c else 0Z
(* Of the latest year that voted for a leader. *)
let[@def] rec latest_leader (skip : bool) (all : t option list) (m : t) (l : t option list) : t =
  match l with [] -> 0Z | v :: rest -> let later = latest_leader skip all m rest in if later <> 0Z then later else led_by skip all m v
(* The year nearest to the middle: [far] is |2y - (Y + 1)| and [code] the leader that it voted for, 0 when there is no such year. *)
type near_middle = { far : t; code : t }
let[@def] distance (years : t) (y : t) : t = let d = 2Z * y - (years + 1Z) in if d < 0Z then 0Z - d else d
let[@def] rec middle_leader (skip : bool) (all : t option list) (m : t) (years : t) (y : t) (l : t option list) : near_middle =
  match l with
  | [] -> { far = 0Z; code = 0Z }
  | v :: rest ->
    let later = middle_leader skip all m years (y + 1Z) rest in let c = led_by skip all m v in let d = distance years y in
    if c <> 0Z && (later.code = 0Z || d <= later.far) then { far = d; code = c } else later

(* 14 is given as missing. *)
let[@def] class_of (c : t) : t option = if c = 0Z || c = 14Z then None else Some c
let[@def] winner (skip : bool) (tie : tie) (l : t option list) (m : t) : t option =
  if m = 0Z then None
  else if leaders skip l m 1Z = 1Z then class_of (lowest_leader skip l m 1Z)
  else match tie with
    | Low -> class_of (lowest_leader skip l m 1Z)
    | Middle -> class_of (middle_leader skip l m (long_ l) 1Z l).code
    | Late -> class_of (latest_leader skip l m l)
    | Leave -> None
(* For each pixel: the class, the votes of a leader, the years with a class, and 1 when there were several leaders. *)
let[@def] rec years_answer (skip : bool) (tie : tie) (pixels : t option list list) : t list =
  match pixels with
  | [] -> []
  | l :: rest ->
    let m = most_votes skip l 14Z in
    maybe_written (winner skip tie l m) (m :: known_count l :: one_if (0Z < m && 1Z < leaders skip l m 1Z) :: years_answer skip tie rest)
