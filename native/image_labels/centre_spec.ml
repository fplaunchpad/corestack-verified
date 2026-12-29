(* Section 5 of rule_4.md: the nearest centre. Definition.

   A question is [4 n m j least], the series of [n] figures, [j] classes that are left out, and [m] centres, each its class and [n] figures. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec

type centre = { kind : t; at_dates : t option list }

(* {1 Centres in use} *)

(* [values] has a number on every date on which [series] has one. *)
let[@def] rec covers (series : t option list) (values : t option list) : bool =
  match series, values with
  | [], _ -> true
  | x :: later, v :: rest -> (match x, v with Some _, None -> false | _ -> true) && covers later rest
  | _ :: _, [] -> false
let[@def] in_use (series : t option list) (leave : t list) (c : centre) : bool = not (Class_spec.is_among c.kind leave) && covers series c.at_dates
(* The sum of the squares over the dates on which both have a number. *)
let[@def] rec squares_of (series : t option list) (values : t option list) : t =
  match series, values with
  | x :: later, v :: rest -> (match x, v with Some x, Some v -> (x - v) * (x - v) | _ -> 0Z) + squares_of later rest
  | _ -> 0Z

(* {1 The nearest}  The first of the list is number [place]. Of two that are as near the first is taken. *)

type found = { at_place : t; its_kind : t; far : t }
let[@def] rec nearest_in (series : t option list) (leave : t list) (place : t) (l : centre list) : found option =
  match l with
  | [] -> None
  | c :: rest ->
    let later = nearest_in series leave (place + 1Z) rest in
    if in_use series leave c then
      let this = { at_place = place; its_kind = c.kind; far = squares_of series c.at_dates } in
      (match later with Some f -> if f.far < this.far then later else Some this | None -> Some this)
    else later

(* {1 The answer}  The class, the reason, the place, the distance, the class and the distance of the next, and the dates in use. *)

let[@def] nearest_answer (series : t option list) (leave : t list) (least : t) (l : centre list) : t option list =
  let k = Figure_spec.long_ (Figure_spec.known_values series) in
  if k < least then [ None; Some 1Z; None; None; None; None; Some k ]
  else
    match nearest_in series leave 1Z l with
    | None -> [ None; Some 2Z; None; None; None; None; Some k ]
    | Some f ->
      let next = nearest_in series (f.its_kind :: leave) 1Z l in
      [ Some f.its_kind; Some 0Z; Some f.at_place; Some f.far; (match next with Some g -> Some g.its_kind | None -> None); (match next with Some g -> Some g.far | None -> None); Some k ]

(* {1 The question} *)

let[@def] rec are_centres (n : t) (m : t) (l : word list) : bool =
  if m <= 0Z then (match l with [] -> true | _ :: _ -> false) else match l with Word (Some _) :: rest -> are_figures n rest && are_centres n (m - 1Z) (past n rest) | _ -> false
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec centres_of (n : t) (m : t) (l : word list) : centre list =
  if m <= 0Z then [] else match l with Word (Some kind) :: rest -> { kind; at_dates = figures_of n rest } :: centres_of n (m - 1Z) (past n rest) | _ -> []
[@@decreases if m < 0Z then 0Z else m]
let[@def] all_near (l : t option list) : bool = all_between (-1_000_000Z) 1_000_000Z l
let[@def] rec good_kinds (l : centre list) : bool = match l with [] -> true | c :: rest -> is_label c.kind && good_kinds rest
let[@def] rec good_values (l : centre list) : bool = match l with [] -> true | c :: rest -> all_near c.at_dates && good_values rest
(* Reasons: 13 Size, 18 Class, 15 Value, 20 Least. *)
let[@def] nearest_reply (l : word list) : t option list =
  match l with
  | _ :: Word (Some n) :: Word (Some m) :: Word (Some j) :: Word (Some least) :: rest ->
    let behind = past n rest in let later = past j behind in
    if not (0Z <= n && 0Z <= m && 0Z <= j && are_figures n rest && are_numbers j behind && are_centres n m later) then refuse 2Z
    else if not (from_to 1Z n 1_000Z && m <= 1_000Z && j <= 256Z) then refuse 13Z
    else
      let series = figures_of n rest in let leave = numbers_of j behind in let centres = centres_of n m later in
      if not (good_kinds centres && all_from_to 0Z 255Z leave) then refuse 18Z
      else if not (all_near series && good_values centres) then refuse 15Z
      else if not (from_to 1Z least n) then refuse 20Z
      else Some 0Z :: nearest_answer series leave least centres
  | _ -> refuse 2Z
