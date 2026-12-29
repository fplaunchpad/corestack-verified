(* rule_2.md a second time: the gaps in a series of dates. The two values beside a gap are those with no known date between them and the gap.

   Places: 1 method, 2 before or reach, 3 after or single, 4 marked, 5 least, 6 a, 7 b, 8 how many dates, and from place 9 on the day, the value and the mark of each. *)
open Bigint
open Word_spec
open Plain
open Common_plain

(* {1 Known dates}  A value is known when its mark is not below [least], which is 0 when there are no marks. *)

type spot = { on_ : t; worth_ : t }
let[@def] rec none_between (least : t) (u : t) (v : t) (w : word list) : bool =
  match w with Word (Some day) :: Word x :: Word (Some mark) :: rest -> (match x with Some _ -> mark < least || day <= u || v <= day | None -> true) && none_between least u v rest | _ -> true
(* The known date before [day] with no known date between, and the one behind it. *)
let[@def] rec next_before (least : t) (all : word list) (day : t) (w : word list) : spot option =
  match w with
  | Word (Some on_) :: Word x :: Word (Some mark) :: rest ->
    (match x with Some worth_ -> if least <= mark && on_ < day && none_between least on_ day all then Some { on_; worth_ } else next_before least all day rest | None -> next_before least all day rest)
  | _ -> None
let[@def] rec next_behind (least : t) (all : word list) (day : t) (w : word list) : spot option =
  match w with
  | Word (Some on_) :: Word x :: Word (Some mark) :: rest ->
    (match x with Some worth_ -> if least <= mark && day < on_ && none_between least day on_ all then Some { on_; worth_ } else next_behind least all day rest | None -> next_behind least all day rest)
  | _ -> None
(* The known values from [low] days before to less than [high] days behind [day]. *)
let[@def] is_near (low : t) (high : t) (day : t) (u : t) : bool = day - u <= low && u - day < high
let[@def] rec near_sum (least : t) (low : t) (high : t) (day : t) (w : word list) : t =
  match w with Word (Some u) :: Word x :: Word (Some mark) :: rest -> near_sum least low high day rest + (match x with Some v -> if least <= mark && is_near low high day u then v else 0Z | None -> 0Z) | _ -> 0Z
let[@def] rec near_number (least : t) (low : t) (high : t) (day : t) (w : word list) : t =
  match w with Word (Some u) :: Word x :: Word (Some mark) :: rest -> near_number least low high day rest + (match x with Some _ -> flag (least <= mark && is_near low high day u) | None -> 0Z) | _ -> 0Z

(* {1 One date}  What stands for it: a value or the mark M, the way or the reason, and a number. *)

let[@def] is_said (v : t option) (way : t option) (number : t option) (value : bool) (a_way : t) (a_number : t) : bool =
  (match v with Some _ -> value | None -> not value) && (match way with Some w -> w = a_way | None -> false) && (match number with Some n -> n = a_number | None -> false)
(* It is p / q, with the scale of the line. *)
let[@def] is_worth (l : word list) (v : t option) (p : t) (q : t) : bool = match v with Some r -> is_nearest (p * number_at l 6Z) (q * number_at l 7Z) r | None -> false
let[@def] mean_says (l : word list) (day : t) (v : t option) (way : t option) (number : t option) : bool =
  let w = words_from l 9Z in let k = near_number (number_at l 5Z) (number_at l 2Z) (number_at l 3Z) day w in
  if k = 0Z then is_said v way number false 4Z 0Z else is_said v way number true 1Z k && is_worth l v (near_sum (number_at l 5Z) (number_at l 2Z) (number_at l 3Z) day w) k
(* Between two values each counts with the days to the other one. *)
let[@def] line_says (l : word list) (day : t) (v : t option) (way : t option) (number : t option) : bool =
  let w = words_from l 9Z in let least = number_at l 5Z in let reach = number_at l 2Z in
  let one = (match next_before least w day w with Some s -> if day - s.on_ <= reach then Some s else None | None -> None) in
  let two = (match next_behind least w day w with Some s -> if s.on_ - day <= reach then Some s else None | None -> None) in
  match one, two with
  | None, None -> is_said v way number false 4Z 0Z
  | Some s, Some e -> is_said v way number true 1Z (e.on_ - s.on_) && is_worth l v (s.worth_ * (e.on_ - day) + e.worth_ * (day - s.on_)) (e.on_ - s.on_)
  | Some s, None -> if number_at l 3Z = 1Z then is_said v way number false 5Z 0Z else is_said v way number true 2Z (day - s.on_) && is_worth l v s.worth_ 1Z
  | None, Some e -> if number_at l 3Z = 1Z then is_said v way number false 5Z 0Z else is_said v way number true 3Z (e.on_ - day) && is_worth l v e.worth_ 1Z
let[@def] date_says (l : word list) (day : t) (x : t option) (mark : t) (v : t option) (way : t option) (number : t option) : bool =
  let gap = if number_at l 1Z = 0Z then mean_says l day v way number else line_says l day v way number in
  match x with Some y -> if mark < number_at l 5Z then gap else is_said v way number true 0Z 0Z && is_worth l v y 1Z | None -> gap
let[@def] rec dates_say (l : word list) (w : word list) (r : t option list) : bool =
  match w with
  | Word (Some day) :: Word x :: Word (Some mark) :: rest -> (match r with v :: way :: number :: more -> date_says l day x mark v way number && dates_say l rest more | _ -> false)
  | _ -> (match r with [] -> true | _ -> false)

(* {1 Which lines are a question, and the refusals} *)

let[@def] rec some_mark (w : word list) (high : t) : bool = match w with Word (Some _) :: Word _ :: Word (Some mark) :: rest -> outside 0Z mark high || some_mark rest high | _ -> false
let[@def] rec wrong_days (w : word list) : bool =
  match w with Word (Some day) :: Word _ :: Word (Some _) :: rest -> outside 0Z day 84_005Z || (match rest with Word (Some next) :: _ -> next <= day | _ -> false) || wrong_days rest | _ -> false
let[@def] rec wrong_worths (w : word list) : bool = match w with Word (Some _) :: Word x :: Word (Some _) :: rest -> (match x with Some v -> outside (-1_000_000_000Z) v 1_000_000_000Z | None -> false) || wrong_worths rest | _ -> false
let[@def] gap_question (l : word list) : bool =
  let v (i : t) = number_at l i in let two (i : t) = number_at l i = 0Z || number_at l i = 1Z in
  all_numbers l 1Z 8Z && two 1Z && two 4Z && (v 1Z = 0Z || two 3Z) && amount l = 9Z + 3Z * v 8Z && Month_plain.are_threes (words_from l 9Z) && (v 4Z = 1Z || (v 5Z = 0Z && not (some_mark (words_from l 9Z) 0Z)))
let[@def] gap_checks (l : word list) : check list =
  let w = words_from l 9Z in let v (i : t) = number_at l i in
  [ { code = 13Z; holds_ = outside 1Z (v 8Z) 1_000Z }; { code = 21Z; holds_ = wrong_days w }; { code = 15Z; holds_ = wrong_worths w }; { code = 22Z; holds_ = some_mark w 10Z || outside 0Z (v 5Z) 10Z };
    { code = 23Z; holds_ = outside 0Z (v 2Z) 400Z || (v 1Z = 0Z && outside 0Z (v 3Z) 400Z) }; { code = 17Z; holds_ = Figure_plain.odd_scale l 6Z } ]
let[@def] gap_say (l : word list) (a : t option list) : bool = match a with _ :: r -> dates_say l (words_from l 9Z) r | [] -> false
let[@def] gap_right (l : word list) (a : t option list) : bool = ends_right (gap_question l) (gap_checks l) (gap_say l a) a
