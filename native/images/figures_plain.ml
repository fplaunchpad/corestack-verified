(* Section 6b of rule_1.md a second time: from the stored numbers of the images to a figure for each window. What is right for a window is said by the second statements
   about windows and about a figure, for lines whose words are put together here.

   Places: 1 way, 2 to 5 its numbers, 6 how windows end, 7 zone. 8 step, 9 and 10 its arguments. 11 what, 12 p, 13 how the limit is given, 14 twice the limit. The other
   window: 15 from, 16 to, 17 what, 18 p, 19 how, 20 twice its limit. 21 no_image, 22 no_value, 23 none_kept, 24 a, 25 b, 26 how many images, and from place 27 on
   three words for each image, its time and two stored numbers. *)
open Bigint
open Word_spec
open Plain
open Common_plain

let[@def] copied (l : word list) (i : t) : word = Word (Some (number_at l i))

(* {1 The value of an image} *)

(* The first number from [r] on whose square reaches [s]. *)
let[@def] rec root_from (s : t) (r : t) : t = if s <= r * r || s <= r then r else root_from s (r + 1Z)
[@@decreases if s <= r then 0Z else s - r]
let[@def] index_of (both : t) (p : t) (q : t) : t option =
  if p < 0Z || q < 0Z then None else if p = 0Z && q = 0Z then (if both = 0Z then None else Some 0Z) else Some ((2_000_000Z * p - 2_000_000Z * q + p + q) / (2Z * p + 2Z * q))
(* The value for two stored numbers, by the step at place 8. *)
let[@def] image_value (l : word list) (x : t option) (y : t option) : t option =
  let step = number_at l 8Z in let c = number_at l 9Z in
  if step = 0Z then x
  else
    match x with
    | None -> None
    | Some p -> if step = 3Z then (if outside c p (number_at l 10Z) then None else x) else (match y with None -> None | Some q -> if step = 1Z then index_of c p q else Some (root_from (p * p + q * q) 0Z))
(* The values of the images whose local day is in a window, as words, in the order of the line. [w] are the words from place 27 on. *)
let[@def] rec window_values (l : word list) (from : t) (behind : t) (w : word list) : word list =
  match w with Word (Some time) :: Word x :: Word y :: rest -> if falls_in from behind (number_at l 7Z) time then Word (image_value l x y) :: window_values l from behind rest else window_values l from behind rest | _ -> []

(* {1 The lines about windows and figures} *)

let[@def] ways_line (l : word list) : word list = [ Word (Some 1Z); copied l 1Z; copied l 2Z; copied l 3Z; copied l 4Z; copied l 5Z; copied l 6Z; copied l 7Z ]
(* The limit of a figure: how it is given, twice the limit, and a reason. *)
type ceiling = { given_as : t; double : t option; because : t }
let[@def] figure_line (l : word list) (x : ceiling) (values : word list) : word list =
  Word (Some 3Z) :: copied l 11Z :: copied l 12Z :: Word (Some x.given_as) :: Word x.double :: Word (Some x.because) :: copied l 21Z :: copied l 22Z :: copied l 23Z :: copied l 24Z :: copied l 25Z :: Word (Some (amount values)) :: values
let[@def] other_line (l : word list) (values : word list) : word list =
  Word (Some 3Z) :: copied l 17Z :: copied l 18Z :: copied l 19Z :: copied l 20Z :: Word (Some 0Z) :: Word (Some 0Z) :: Word (Some 0Z) :: Word (Some 0Z) :: Word (Some 2Z) :: Word (Some 1Z) :: Word (Some (amount values)) :: values

(* {1 Which lines are a question} *)

let[@def] rec are_triples (w : word list) : bool =
  match w with [] -> true | time :: rest -> (match time, rest with Word (Some _), Word _ :: Word _ :: more -> are_triples more | _ -> false)
let[@def] rec some_second (w : word list) : bool = match w with _ :: _ :: y :: rest -> (match y with Word None -> some_second rest | _ -> true) | _ -> false
let[@def] step_question (l : word list) : bool =
  let step = number_at l 8Z in let c = number_at l 9Z in let d = number_at l 10Z in
  if step = 0Z then c = 0Z && d = 0Z && not (some_second (words_from l 27Z)) else if step = 1Z then (c = 0Z || c = 1Z) && d = 0Z else if step = 2Z then c = 0Z && d = 0Z else step = 3Z && not (some_second (words_from l 27Z))
let[@def] is_nil (l : word list) (i : t) : bool = number_at l i = 0Z
let[@def] is_yes_or_no (l : word list) (i : t) : bool = number_at l i = 0Z || number_at l i = 1Z
let[@def] ceiling_question (l : word list) : bool =
  let how = number_at l 13Z in
  if how = 2Z then is_nil l 14Z && not (outside 2Z (number_at l 17Z) 4Z) && is_yes_or_no l 19Z && (number_at l 19Z = 1Z || is_nil l 20Z)
  else (how = 1Z || (how = 0Z && is_nil l 14Z)) && is_nil l 15Z && is_nil l 16Z && is_nil l 17Z && is_nil l 18Z && is_nil l 19Z && is_nil l 20Z
let[@def] figures_question (l : word list) : bool =
  all_numbers l 1Z 26Z && Window_plain.windows_question (ways_line l) && amount l = 27Z + 3Z * number_at l 26Z && are_triples (words_from l 27Z) && step_question l && not (outside 0Z (number_at l 11Z) 4Z) && ceiling_question l
  && is_yes_or_no l 21Z && is_yes_or_no l 22Z && is_yes_or_no l 23Z

(* {1 The refusals} *)

let[@def] rec within_window (l : word list) (from : t) (behind : t) (w : word list) : t =
  match w with Word (Some time) :: _ :: _ :: rest -> within_window l from behind rest + flag (falls_in from behind (number_at l 7Z) time) | _ -> 0Z
let[@def] is_crowded (l : word list) (from : t) (behind : t) : bool = 10_001Z <= within_window l from behind (words_from l 27Z)
(* One of [n] months from month [k] on; and one of the windows that begin [i] or more steps after A. *)
let[@def] rec month_crowded (l : word list) (k : t) (n : t) : bool = 1Z <= n && (is_crowded l (month_first k) (month_first k + month_long k) || month_crowded l (k + 1Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec step_crowded (l : word list) (from : t) : bool =
  let last = number_at l 3Z in let stop = from + number_at l 5Z in
  from <= last && 1Z <= number_at l 4Z
  && ((if number_at l 6Z = 0Z && last < stop then is_crowded l from last else (number_at l 6Z <> 2Z || stop <= last) && is_crowded l from stop) || step_crowded l (from + number_at l 4Z))
[@@decreases if number_at l 3Z < from then 0Z else number_at l 3Z - from + 1Z]
let[@def] some_window_crowded (l : word list) : bool =
  let way = number_at l 1Z in let y = number_at l 2Z in
  if way = 0Z then is_crowded l y (number_at l 3Z)
  else if way = 1Z then month_crowded l (12Z * y + number_at l 3Z - 1Z) (number_at l 4Z)
  else if way = 2Z then is_crowded l (month_first (12Z * y + 6Z)) (month_first (12Z * y + 18Z))
  else step_crowded l y
let[@def] rec odd_moment (w : word list) : bool = match w with Word (Some time) :: _ :: _ :: rest -> outside 0Z time 10_000_000_000_000Z || odd_moment rest | _ -> false
let[@def] beyond_most (most : t) (v : t option) : bool = match v with Some v -> most < v || v < 0Z - most | None -> false
let[@def] rec odd_stored (most : t) (w : word list) : bool = match w with Word (Some _) :: Word x :: Word y :: rest -> beyond_most most x || beyond_most most y || odd_stored most rest | _ -> false
let[@def] odd_ends (l : word list) : bool =
  let lo = number_at l 9Z in let hi = number_at l 10Z in number_at l 8Z = 3Z && (outside (-1_000_000_000Z) lo 1_000_000_000Z || outside (-1_000_000_000Z) hi 1_000_000_000Z || hi < lo)
let[@def] figures_checks (l : word list) : check list =
  let other = number_at l 13Z = 2Z in let wl = ways_line l in
  [ { code = 11Z; holds_ = Window_plain.windows_window wl || (other && no_window (number_at l 15Z) (number_at l 16Z)) };
    { code = 12Z; holds_ = no_zone (number_at l 7Z) };
    { code = 13Z; holds_ = Window_plain.windows_size wl || 100_001Z <= number_at l 26Z || some_window_crowded l || (other && is_crowded l (number_at l 15Z) (number_at l 16Z)) };
    { code = 14Z; holds_ = odd_moment (words_from l 27Z) };
    { code = 15Z; holds_ = odd_stored (if number_at l 8Z = 2Z then 500_000_000Z else 1_000_000_000Z) (words_from l 27Z) || odd_ends l || outside (-2_000_000_000Z) (number_at l 14Z) 2_000_000_000Z || outside (-2_000_000_000Z) (number_at l 20Z) 2_000_000_000Z };
    { code = 16Z; holds_ = (number_at l 11Z = 4Z && outside 0Z (number_at l 12Z) 100Z) || (number_at l 17Z = 4Z && outside 0Z (number_at l 18Z) 100Z) };
    { code = 17Z; holds_ = Figure_plain.odd_scale l 24Z } ]

(* {1 The answer}  The part with the windows, as the answer to the question about windows, and what stands behind it. *)

let[@def] rec front_of (a : t option list) (n : t) : t option list = if n <= 0Z then [] else match a with [] -> [] | v :: rest -> v :: front_of rest (n - 1Z)
let[@def] rec back_of (a : t option list) (n : t) : t option list = if n <= 0Z then a else match a with [] -> [] | _ :: rest -> back_of rest (n - 1Z)
let[@def] windows_part (a : t option list) : t option list = front_of a (2Z + 2Z * value a 1Z)
let[@def] figures_part (a : t option list) : t option list = back_of a (2Z + 2Z * value a 1Z)
(* Five values for each window, right for its values. [days] are the first day of each window and the day behind it. *)
let[@def] rec each_right (l : word list) (x : ceiling) (days : t option list) (r : t option list) : bool =
  match days with
  | Some from :: Some behind :: more ->
    (match r with v :: why :: images :: known :: kept :: later -> Figure_plain.figure_right (figure_line l x (window_values l from behind (words_from l 27Z))) [ Some 0Z; v; why; images; known; kept ] && each_right l x more later | _ -> false)
  | _ -> (match r with [] -> true | _ :: _ -> false)
let[@def] figures_behind (l : word list) (days : t option list) (r : t option list) : bool =
  if number_at l 13Z = 2Z then
    (match r with
     | v :: why :: images :: known :: kept :: later ->
       Figure_plain.figure_right (other_line l (window_values l (number_at l 15Z) (number_at l 16Z) (words_from l 27Z))) [ Some 0Z; v; why; images; known; kept ]
       && each_right l { given_as = 2Z; double = v; because = (match why with Some why -> why | None -> 0Z) } days later
     | _ -> false)
  else each_right l { given_as = number_at l 13Z; double = Some (number_at l 14Z); because = 0Z } days r
let[@def] figures_say (l : word list) (a : t option list) : bool = Window_plain.windows_right (ways_line l) (windows_part a) && figures_behind l (back_of (windows_part a) 2Z) (figures_part a)
let[@def] figures_right (l : word list) (a : t option list) : bool = ends_right (figures_question l) (figures_checks l) (figures_say l a) a
