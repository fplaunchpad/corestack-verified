(* Employment works in an area and facilities inside villages, sections 5 and 6 of the rule. Definition. *)
open Form_spec
open Name_spec
open Shape_spec
open Region_spec

(* {1 Section 5} *)

let[@def] rec in_some (p : corner) (l : line list) : bool = match l with [] -> false | h :: later -> inside p (shape_of h) || in_some p later
let[@def] work (area : line list) (w : place) : cell = match w with At p -> if in_some p area then N 1Z else N 0Z | _ -> M
let[@def] rec works (area : line list) (l : line list) : cell list = match l with [] -> [] | h :: later -> work area h.place :: works area later
let[@def] same_cell (c : cell) (d : cell) : bool = match c with M -> (match d with M -> true | N _ -> false) | N v -> (match d with M -> false | N w -> Bigint.equal v w)
let[@def] rec count_cell (c : cell) (l : cell list) : Bigint.t = match l with [] -> 0Z | d :: later -> Bigint.add (if same_cell c d then 1Z else 0Z) (count_cell c later)
let[@def] rec one_each (l : cell list) : cell list list = match l with [] -> [] | c :: later -> [ c ] :: one_each later
let[@def] works_answer (q : question) : cell list list =
  let l = works q.one q.two in [ N (count_cell (N 1Z) l); N (count_cell (N 0Z) l); N (count_cell M l) ] :: one_each l

(* {1 Section 6} *)

let[@def] village_number (h : line) : int = match h.number with None -> 0 | Some v -> if v < 1 then 0 else v
(* The numbers of the villages with this position, in growing order, and whether it is in the land without a number. *)
let[@def] rec holders (p : corner) (l : line list) : int list =
  match l with [] -> [] | h :: later -> if 1 <= village_number h && inside p (shape_of h) then put_in (village_number h) (holders p later) else holders p later
let[@def] rec in_loose (p : corner) (l : line list) : bool = match l with [] -> false | h :: later -> (village_number h = 0 && inside p (shape_of h)) || in_loose p later
let[@def] places_of (p : corner) (l : line list) : int list = match holders p l with [] -> if in_loose p l then [ 0 ] else [] | v :: more -> v :: more

(* What becomes of a line of facilities. *)
type fate = Repeat | No_position | Counts of int * bool * int list (* its number, whether its title is its name, its villages *)
let[@def] facility_number (h : line) : int = match h.number with None -> 0 | Some v -> v
let[@def] has_name (h : line) : bool = match h.rows with [] -> false | r :: _ -> not (blank r)
let[@def] fate (seen : int list) (villages : line list) (h : line) : fate =
  if Refusal_spec.member (facility_number h) seen then Repeat else match h.place with At p -> Counts (facility_number h, has_name h, places_of p villages) | _ -> No_position
(* [seen] are the numbers of the lines before. *)
let[@def] rec fates (seen : int list) (villages : line list) (l : line list) : fate list = match l with [] -> [] | h :: later -> fate seen villages h :: fates (facility_number h :: seen) villages later

let[@def] rec pairs_of (n : int) (named : bool) (villages : int list) (rest : cell list list) : cell list list =
  match villages with [] -> rest | v :: later -> [ N (big n); N (big v); N (if named then 1Z else 0Z) ] :: pairs_of n named later rest
let[@def] rec pairs (l : fate list) : cell list list = match l with [] -> [] | f :: later -> (match f with Counts (n, named, v) -> pairs_of n named v (pairs later) | _ -> pairs later)
type counts = { held : Bigint.t; twice : Bigint.t; repeats : Bigint.t; placeless : Bigint.t }
let[@def] rec counts (l : fate list) : counts =
  match l with
  | [] -> { held = 0Z; twice = 0Z; repeats = 0Z; placeless = 0Z }
  | f :: later ->
    let c = counts later in
    match f with
    | Repeat -> { c with repeats = Bigint.add 1Z c.repeats }
    | No_position -> { c with placeless = Bigint.add 1Z c.placeless }
    | Counts (_, _, v) ->
      (match v with [] -> c | _ :: more -> { c with held = Bigint.add 1Z c.held; twice = (match more with [] -> c.twice | _ :: _ -> Bigint.add 1Z c.twice) })
let[@def] facilities_answer (q : question) : cell list list =
  let l = fates [] q.one q.two in let c = counts l in [ N c.held; N c.twice; N c.repeats; N c.placeless ] :: pairs l
