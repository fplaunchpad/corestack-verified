(* Sections 5 and 6 of the rule a second time. *)
open Form_spec
open Shapes_plain

(* {1 Section 5} *)

let[@def] rec in_area (p : corner) (l : line list) : bool = match l with [] -> false | h :: later -> in_area p later || is_in p (parts_of h)
type work = In | Out | Unknown
let[@def] is_work (w : work) (area : line list) (f : place) : bool =
  match f with At p -> (match w with In -> in_area p area | Out -> not (in_area p area) | Unknown -> false) | _ -> (match w with Unknown -> true | _ -> false)
let[@def] rec works_that (w : work) (area : line list) (l : line list) : Bigint.t = match l with [] -> 0Z | h :: later -> Bigint.add (works_that w area later) (if is_work w area h.place then 1Z else 0Z)
let[@def] rec works_say (area : line list) (l : line list) (a : cell list list) : bool =
  match l with
  | [] -> (match a with [] -> true | _ -> false)
  | h :: later ->
    (match a with
     | [] -> false
     | r :: rest ->
       works_say area later rest
       && (match r with [] -> false | c :: more -> (match more with [] -> if is_work In area h.place then says c 1Z else if is_work Out area h.place then says c 0Z else is_missing c | _ -> false)))
let[@def] works_answers (area : line list) (l : line list) (a : cell list list) : bool =
  match a with
  | [] -> false
  | first :: rest ->
    works_say area l rest
    && (match first with [] -> false | i :: more -> says i (works_that In area l)
        && (match more with [] -> false | o :: more -> says o (works_that Out area l) && (match more with [] -> false | u :: more -> says u (works_that Unknown area l) && (match more with [] -> true | _ -> false))))

(* {1 Section 6}  [l] are the villages. Those with a number have one from 1 on. *)

let[@def] rec in_rest (p : corner) (l : line list) : bool =
  match l with [] -> false | h :: later -> in_rest p later || (is_in p (parts_of h) && (match h.number with None -> true | Some v -> v <= 0))
(* How many villages with a number above [low] hold the position. *)
let[@def] rec villages_with (p : corner) (l : line list) (low : int) : Bigint.t =
  ghost_ (fewer low l); match after low l with None -> 0Z | Some v -> ghost_ (fewer v l); Bigint.add (villages_with p l v) (if is_in p (land_of v l) then 1Z else 0Z)
[@@decreases lines_after low l]
let[@def] number_of (h : line) : int = match h.number with Some v -> v | None -> 0
let[@def] rec was_there (n : int) (before : line list) : bool = match before with [] -> false | h :: more -> number_of h = n || was_there n more
let[@def] named (h : line) : bool = match h.rows with [] -> false | r :: _ -> if Names_plain.is_blank r then false else true

(* A line of the answer: facility [n], village [v], and 1 when the title is the name. *)
let[@def] pair_says (n : int) (v : int) (title : bool) (r : cell list) : bool =
  match r with
  | [] -> false
  | c :: more -> says c (big n) && (match more with [] -> false | d :: more -> says d (big v) && (match more with [] -> false | e :: more -> says e (if title then 1Z else 0Z) && (match more with [] -> true | _ -> false)))
(* What is left of the answer behind the lines of one facility. *)
let[@def] rec villages_say (p : corner) (n : int) (title : bool) (l : line list) (low : int) (a : cell list list) : cell list list option =
  ghost_ (fewer low l);
  match after low l with
  | None -> Some a
  | Some v -> ghost_ (fewer v l); if is_in p (land_of v l) then (match a with [] -> None | r :: rest -> if pair_says n v title r then villages_say p n title l v rest else None) else villages_say p n title l v a
[@@decreases lines_after low l]
(* [before] are the lines of facilities in front of [h]. *)
let[@def] facility_says (l : line list) (before : line list) (h : line) (a : cell list list) : cell list list option =
  if was_there (number_of h) before then Some a
  else match h.place with
    | At p ->
      if Bigint.( < ) 0Z (villages_with p l 0) then villages_say p (number_of h) (named h) l 0 a
      else if in_rest p l then (match a with [] -> None | r :: rest -> if pair_says (number_of h) 0 (named h) r then Some rest else None) else Some a
    | _ -> Some a
let[@def] rec all_say (l : line list) (before : line list) (m : line list) (a : cell list list) : bool =
  match m with [] -> (match a with [] -> true | _ -> false) | h :: later -> (match facility_says l before h a with None -> false | Some rest -> all_say l (h :: before) later rest)

type kind = Held | Held_twice | Repeated | Without_place
let[@def] is_kind (k : kind) (l : line list) (before : line list) (h : line) : bool =
  if was_there (number_of h) before then (match k with Repeated -> true | _ -> false)
  else match h.place with
    | At p -> (match k with Held -> in_rest p l || Bigint.( < ) 0Z (villages_with p l 0) | Held_twice -> Bigint.( < ) 1Z (villages_with p l 0) | _ -> false)
    | _ -> (match k with Without_place -> true | _ -> false)
let[@def] rec facilities_that (k : kind) (l : line list) (before : line list) (m : line list) : Bigint.t =
  match m with [] -> 0Z | h :: later -> Bigint.add (facilities_that k l (h :: before) later) (if is_kind k l before h then 1Z else 0Z)
let[@def] facilities_answers (l : line list) (m : line list) (a : cell list list) : bool =
  match a with
  | [] -> false
  | first :: rest ->
    all_say l [] m rest
    && (match first with [] -> false | c :: more -> says c (facilities_that Held l [] m)
        && (match more with [] -> false | d :: more -> says d (facilities_that Held_twice l [] m)
            && (match more with [] -> false | e :: more -> says e (facilities_that Repeated l [] m)
                && (match more with [] -> false | f :: more -> says f (facilities_that Without_place l [] m) && (match more with [] -> true | _ -> false)))))
