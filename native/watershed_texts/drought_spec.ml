(* Section 9 of the rule: drought years beside other years. Definition.

   A question is [9 weeks edge gaps limit ratio on n] and n years of four cells: the weeks of moderate and of severe drought, [a] and [b]. *)
open Bigint
open Word_spec
open Cell_spec

(* {1 Years and groups} *)

(* The two amounts of a year. *)
type year = { a : cell; b : cell }
(* The group of a year: 0 drought, 1 other, 2 none. [edge] is 0 for at least and 1 for above. *)
let[@def] group_of (weeks : t) (edge : t) (moderate : cell) (severe : cell) : t =
  if moderate.why <> 0Z || severe.why <> 0Z then 2Z
  else let both = num moderate + num severe in if weeks < both || (weeks = both && edge = 0Z) then 0Z else 1Z
let[@def] rec group (weeks : t) (edge : t) (g : t) (l : cell list) : year list =
  match l with
  | moderate :: severe :: a :: b :: rest -> let more = group weeks edge g rest in if group_of weeks edge moderate severe = g then { a; b } :: more else more
  | _ -> []
(* The reason of the first missing number of weeks. *)
let[@def] rec missing_weeks (l : cell list) : t =
  match l with
  | moderate :: severe :: _ :: _ :: rest -> if moderate.why <> 0Z then moderate.why else if severe.why <> 0Z then severe.why else missing_weeks rest
  | _ -> 0Z
let[@def] rec years (l : year list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + years rest

(* {1 Figures of a group}  [set] says which columns a figure has: 1 for a, 2 for b, 3 for both. *)

let[@def] gap_in (set : t) (y : year) : t = if set <> 2Z && y.a.why <> 0Z then y.a.why else if set <> 1Z then y.b.why else 0Z
let[@def] rec used (set : t) (l : year list) : t = match l with [] -> 0Z | y :: rest -> one_if (gap_in set y = 0Z) + used set rest
let[@def] rec first_gap (set : t) (l : year list) : t = match l with [] -> 0Z | y :: rest -> if gap_in set y <> 0Z then gap_in set y else first_gap set rest
let[@def] rec sum_a (set : t) (l : year list) : t = match l with [] -> 0Z | y :: rest -> (if gap_in set y = 0Z then num y.a else 0Z) + sum_a set rest
let[@def] rec sum_b (set : t) (l : year list) : t = match l with [] -> 0Z | y :: rest -> (if gap_in set y = 0Z then num y.b else 0Z) + sum_b set rest
(* The sum of b / a over the used years with a > 0, and how many these are. *)
type ratios = { up : t; down : t; n : t }
let[@def] rec ratios (l : year list) : ratios =
  match l with
  | [] -> { up = 0Z; down = 1Z; n = 0Z }
  | y :: rest -> let r = ratios rest in if gap_in 3Z y = 0Z && 0Z < num y.a then { up = num y.b * r.down + num y.a * r.up; down = num y.a * r.down; n = r.n + 1Z } else r

(* Why a figure of a group is missing, before the question whether it has an answer. [first] is the first missing number of weeks. *)
let[@def] group_reason (gaps : t) (first : t) (set : t) (l : year list) : t =
  if gaps = 0Z && first <> 0Z then first
  else match l with [] -> 5Z | _ :: _ -> let why = first_gap set l in if why <> 0Z && gaps = 1Z && used set l <> 0Z then 0Z else why
let[@def] with_answer (why : t) (answer : bool) (v : t) : cell = over (if why <> 0Z then why else if answer then 0Z else 5Z) v
let[@def] sign (v : t) : t = if 0Z < v then 1Z else if v < 0Z then -1Z else 0Z

type figures = { mean_a : cell; sign_a : cell; mean_b : cell; part : cell; drop : cell; pairs : t }
(* [ratio] is 0 for sums and 1 for years. [pairs] is why a figure with both columns is missing. *)
let[@def] figures_of (gaps : t) (first : t) (ratio : t) (l : year list) : figures =
  let why (set : t) = group_reason gaps first set l in let a = sum_a 3Z l in let b = sum_b 3Z l in let r = ratios l in
  { mean_a = over (why 1Z) (nearest (sum_a 1Z l) (used 1Z l)); sign_a = over (why 1Z) (sign (sum_a 1Z l)); mean_b = over (why 2Z) (nearest (sum_b 2Z l) (used 2Z l));
    part = (if ratio = 0Z then with_answer (why 3Z) (0Z < a) (nearest (1_000_000Z * b) a) else with_answer (why 3Z) (0Z < r.n) (nearest (1_000_000Z * r.up) (r.n * r.down)));
    drop = with_answer (why 3Z) (0Z < a) (nearest (1_000_000Z * (a - b)) a); pairs = why 3Z }
let[@def] put_with (f : cell) (n : t) (rest : t option list) : t option list = put f (Some n :: rest)
let[@def] put_group (l : year list) (f : figures) (rest : t option list) : t option list =
  Some (years l) :: put_with f.mean_a (used 1Z l) (put_with f.sign_a (used 1Z l) (put_with f.mean_b (used 2Z l) (put_with f.part (used 3Z l) (put_with f.drop (used 3Z l) rest))))

(* {1 The groups beside each other}  [d] are the drought years and [o] the others. *)

let[@def] first_of (r : t) (s : t) : t = if r <> 0Z then r else s
(* 1, 0 or -1 as u is above, equal to or below v. *)
let[@def] order (u : t) (v : t) : t = if v < u then 1Z else if u < v then -1Z else 0Z
let[@def] put_beside (limit : t) (on : t) (d : year list) (o : year list) (f : figures) (g : figures) : t option list =
  let nd = used 1Z d in let no = used 1Z o in let sd = sum_a 1Z d in let so = sum_a 1Z o in let e = so * nd - sd * no in let why = first_of f.mean_a.why g.mean_a.why in
  let ad = sum_a 3Z d in let ao = sum_a 3Z o in let fall = ad - sum_b 3Z d in let fall' = ao - sum_b 3Z o in
  put (over why (nearest e (no * nd))) (put (over why (one_if (limit * (no * nd) < e))) (put (with_answer why (0Z < so) (nearest (1_000_000Z * e) (nd * so)))
    (put (if on = 0Z then over (first_of f.drop.why g.drop.why) (order (fall * ao) (fall' * ad)) else over (first_of f.pairs g.pairs) (order (fall * used 3Z o) (fall' * used 3Z d))) [])))

let[@def] drought_figures (weeks : t) (edge : t) (gaps : t) (limit : t) (ratio : t) (on : t) (l : cell list) : t option list =
  let first = missing_weeks l in let d = group weeks edge 0Z l in let o = group weeks edge 1Z l in
  let f = figures_of gaps first ratio d in let g = figures_of gaps first ratio o in
  Some (years (group weeks edge 2Z l)) :: put_group d f (put_group o g (put_beside limit on d o f g))

(* {1 A question} *)

let[@def] rec are_years (l : cell list) : bool =
  match l with
  | moderate :: severe :: a :: b :: rest ->
    is_cell 0Z 100Z moderate && is_cell 0Z 100Z severe && is_cell (-100_000_000_000_000Z) 100_000_000_000_000Z a && is_cell (-100_000_000_000_000Z) 100_000_000_000_000Z b && are_years rest
  | _ -> true

let[@def] drought_reply (l : word list) : t option list =
  match l with
  | _ :: weeks :: edge :: gaps :: limit :: ratio :: on :: Word (Some n) :: rest ->
    if not (0Z <= n && words rest = 8Z * n) then refuse 2Z
    else if not (is_from_to 0Z weeks 100Z && is_from_to 0Z edge 1Z && is_from_to 0Z gaps 1Z && is_from_to 0Z limit 100_000_000_000_000Z && is_from_to 0Z ratio 1Z && is_from_to 0Z on 1Z) then refuse 11Z
    else if 200Z < n then refuse 12Z
    else
      let cells = cells_of rest in
      if not (are_years cells) then refuse 13Z else Some 0Z :: drought_figures (number weeks) (number edge) (number gaps) (number limit) (number ratio) (number on) cells
  | _ -> refuse 2Z
