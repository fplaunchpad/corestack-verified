(* Section 4 of rule_1.md: the most frequent class of a window. Definition.

   A question is [4 from to zone tie n] and [n] images, each its time and its class. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec

(* {1 Votes}  Each image with a class is one. *)

type vote = { at : t; class_ : t }
let[@def] rec votes_of (l : image list) : vote list =
  match l with [] -> [] | x :: rest -> (match x.value with Some c -> { at = x.time; class_ = c } :: votes_of rest | None -> votes_of rest)
let[@def] rec how_many (l : vote list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many rest
let[@def] rec votes_for (c : t) (l : vote list) : t = match l with [] -> 0Z | x :: rest -> if x.class_ = c then 1Z + votes_for c rest else votes_for c rest

(* The votes of each class from [c] to 255, one after the other. *)
type tally = { of_class : t; number : t }
let[@def] rec tally (l : vote list) (c : t) : tally list = if 255Z < c then [] else { of_class = c; number = votes_for c l } :: tally l (c + 1Z)
[@@decreases if 255Z < c then 0Z else 256Z - c]
let[@def] rec most_votes (l : tally list) : t = match l with [] -> 0Z | x :: rest -> let m = most_votes rest in if m < x.number then x.number else m
(* The classes with [m] votes, the lowest first. *)
let[@def] rec leaders (m : t) (l : tally list) : t list = match l with [] -> [] | x :: rest -> if x.number = m then x.of_class :: leaders m rest else leaders m rest

(* {1 Ties} *)

let[@def] rec is_among (c : t) (l : t list) : bool = match l with [] -> false | d :: rest -> c = d || is_among c rest
(* The later of two votes, and of two at the same time the lower class. *)
let[@def] later_of (x : vote) (y : vote) : vote = if x.at < y.at || (x.at = y.at && y.class_ < x.class_) then y else x
(* The latest of the votes for a leader. *)
let[@def] rec latest (lead : t list) (l : vote list) : vote option =
  match l with
  | [] -> None
  | x :: rest -> let more = latest lead rest in if is_among x.class_ lead then (match more with None -> Some x | Some y -> Some (later_of x y)) else more
(* [tie] is 0 for low, 1 for late and 2 for none. *)
let[@def] winner (tie : t) (lead : t list) (l : vote list) : t option =
  match lead with
  | [] -> None
  | c :: rest -> (match rest with [] -> Some c | _ :: _ -> if tie = 0Z then Some c else if tie = 1Z then (match latest lead l with Some x -> Some x.class_ | None -> None) else None)
let[@def] rec number_of (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + number_of rest

(* {1 The answer}  The class, its reason, the votes of a leader, how many images have a class, and how many leaders there are. *)

let[@def] class_answer (tie : t) (found : image list) : t option list =
  let l = votes_of found in
  match found, l with
  | [], _ -> [ None; Some 1Z; Some 0Z; Some 0Z; Some 0Z ]
  | _, [] -> [ None; Some 2Z; Some 0Z; Some 0Z; Some 0Z ]
  | _ ->
    let all = tally l 0Z in let m = most_votes all in let lead = leaders m all in let c = winner tie lead l in
    [ c; Some (match c with Some _ -> 0Z | None -> 3Z); Some m; Some (how_many l); Some (number_of lead) ]
let[@def] rec are_classes (l : image list) : bool = match l with [] -> true | x :: rest -> (match x.value with Some c -> from_to 0Z c 255Z | None -> true) && are_classes rest
(* Reasons: 11 Window, 12 Zone, 13 Size, 14 Time, 18 Class. *)
let[@def] class_reply (l : word list) : t option list =
  match l with
  | _ :: Word (Some from) :: Word (Some behind) :: Word (Some zone) :: Word (Some tie) :: Word (Some n) :: rest ->
    let w = { from; behind } in let images = images_of rest in
    if not (from_to 0Z tie 2Z && are_images rest && many images = n) then refuse 2Z
    else if not (is_window w) then refuse 11Z
    else if not (is_zone zone) then refuse 12Z
    else if not (n <= 100_000Z) then refuse 13Z
    else if not (are_times images) then refuse 14Z
    else if not (are_classes images) then refuse 18Z
    else Some 0Z :: class_answer tie (inside zone w images)
  | _ -> refuse 2Z
