(* Section 6 of rule_9.md: the line between four cells for each image, and then the month. Definition, and also the code. The line is that of native/stored_forest,
   the valid numbers, the windows and the days of an image are those of native/images. A figure is rounded once, at its end:
   [Dividing.rounded] is the rounding of native/image_fits, and quicker for long numbers. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec

(* {1 One image} *)

let[@def] valid_held (c : chain) (v : t option) : Forest_spec.held = Forest_spec.with_number { Forest_spec.total = 0Z; count = 0Z } (Value_spec.valid c.lo c.hi v)
let[@def] all_held (c : chain) (v : four) : Forest_spec.held_four =
  { Forest_spec.h1 = valid_held c v.lower_left; h2 = valid_held c v.lower_right; h3 = valid_held c v.upper_left; h4 = valid_held c v.upper_right }
(* The four centres are 0 and 10^9 to the right and upward. *)
let[@def] cell_weights (c : chain) : Forest_spec.weights = Forest_spec.weights_of { left = 0Z; right = 1_000_000_000Z; below = 0Z; above = 1_000_000_000Z } c.to_right c.upward
type seen = { first : t; long : t; value : Forest_spec.fraction option }
let[@def] rec all_seen (c : chain) (l : shot list) : seen list =
  match l with [] -> [] | s :: r -> { first = s.day; long = s.span; value = Forest_spec.between_four c.leave (cell_weights c) (all_held c s.stored) } :: all_seen c r

(* {1 A window}  How many images belong to it, how many of them have a value, and their days are those of native/images, which counts them without looking at the
   value itself. *)

let[@def] marked (s : seen) : Month_spec.sum = { Month_spec.first_ = s.first; value_ = (match s.value with Some _ -> Some 0Z | None -> None); span = s.long }
let[@def] rec all_marked (l : seen list) : Month_spec.sum list = match l with [] -> [] | s :: r -> marked s :: all_marked r
let[@def] by_number (c : chain) : t = if c.by_days then 1Z else 0Z
(* The sum of v c / s, for the days c that count of the s days of an image. *)
let[@def] rec shares (c : chain) (w : Window_spec.window) (l : seen list) : Frac_spec.frac =
  match l with
  | [] -> Frac_spec.whole 0Z
  | s :: r ->
    let f = shares c w r in
    (match s.value with
      | None -> f
      | Some v ->
        let days = Month_spec.days_counted (by_number c) w (marked s) in
        if days = 0Z then f else Frac_spec.sum_of f { Frac_spec.top = v.Forest_spec.top * days; low = v.Forest_spec.low * s.long })
let[@def] over_days (c : chain) (n : t) (days : t) : t = if not c.of_mean then 1Z else if c.by_days then days else 8Z * n
(* The windows are pairs of numbers: the first day, and the day behind the last. Each has a figure, its reason, n and C. *)
let[@def] rec figures (c : chain) (l : seen list) (marks : Month_spec.sum list) (days : t option list) : t option list =
  match days with
  | Some from :: Some behind :: r ->
    let w = { Window_spec.from; behind } in let f = Month_spec.found_in (by_number c) w marks in let why = Month_spec.month_reason (by_number c) c.least f in let n = f.Month_spec.number_ in let d = f.Month_spec.days in
    let v = shares c w l in
    (if why = 0Z then Some (Dividing.rounded { v with Frac_spec.low = v.Frac_spec.low * over_days c n d } { Frac_spec.a = c.scale.a; b = c.scale.b }) else None) :: Some why :: Some n :: Some d :: figures c l marks r
  | _ -> []

(* {1 Which questions are refused} *)

let[@def] rec all_days (l : shot list) : Month_spec.sum list = match l with [] -> [] | s :: r -> { Month_spec.first_ = s.day; value_ = None; span = s.span } :: all_days r
let[@def] in_ (low : t) (v : t) (high : t) : bool = Window_spec.from_to low v high
let[@def] four_in (v : four) : bool =
  Value_spec.is_up_to 1_000_000Z v.lower_left && Value_spec.is_up_to 1_000_000Z v.lower_right && Value_spec.is_up_to 1_000_000Z v.upper_left && Value_spec.is_up_to 1_000_000Z v.upper_right
let[@def] rec fours_in (l : shot list) : bool = match l with [] -> true | s :: r -> four_in s.stored && fours_in r
let[@def] limits_in (c : chain) : bool = in_ (-1_000_000_000Z) c.lo 1_000_000_000Z && in_ (-1_000_000_000Z) c.hi 1_000_000_000Z && c.lo <= c.hi
(* 13 Size, 14 Place, 15 Image, 16 Value, 17 Least and 18 Scale, the first that holds, and 0 for none. *)
let[@def] refusal (c : chain) : t =
  if not (many_shots c.shots <= 1_000Z) then 13Z else if not (in_ 0Z c.to_right 1_000_000_000Z && in_ 0Z c.upward 1_000_000_000Z) then 14Z else if not (Month_spec.sums_fine (all_days c.shots)) then 15Z
  else if not (fours_in c.shots && limits_in c) then 16Z else if not (in_ 1Z c.least 366Z) then 17Z else if not (in_ 1Z c.scale.a 1_000_000_000Z && in_ 1Z c.scale.b 1_000_000_000Z) then 18Z else 0Z
