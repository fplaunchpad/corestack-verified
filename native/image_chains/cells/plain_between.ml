(* Section 6 of rule_9.md a second time: what the figure of a month between four cells is. Of the definition only the types of the question are used. How many days
   of an image count is said by the second statement of native/images, day by day. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Asked_spec
open Chain_spec

(* {1 One image}  A cell is said by its side: right or left, upper or lower. *)

let[@def] number_of (v : four) (is_right : bool) (is_upper : bool) : t option =
  if is_right then (if is_upper then v.upper_right else v.lower_right) else if is_upper then v.upper_left else v.lower_left
let[@def] usable (c : chain) (v : t option) : t option = match v with None -> None | Some n -> if n < c.lo || c.hi < n then None else v
(* The nearer the pixel is to the side of a cell, the more the cell counts. *)
let[@def] side_part (is_far_side : bool) (way : t) : t = if is_far_side then way else 1_000_000_000Z - way
let[@def] part_of (c : chain) (is_right : bool) (is_upper : bool) : t = side_part is_right c.to_right * side_part is_upper c.upward
type cell = { counts : t; number : t option }
let[@def] cell_at (c : chain) (v : four) (is_right : bool) (is_upper : bool) : cell = { counts = part_of c is_right is_upper; number = usable c (number_of v is_right is_upper) }
let[@def] cells (c : chain) (v : four) : cell list = [ cell_at c v false false; cell_at c v true false; cell_at c v false true; cell_at c v true true ]
let[@def] rec parts_there (l : cell list) : t = match l with [] -> 0Z | k :: r -> parts_there r + (match k.number with None -> 0Z | Some _ -> k.counts)
let[@def] rec drawn_there (l : cell list) : t = match l with [] -> 0Z | k :: r -> drawn_there r + (match k.number with None -> 0Z | Some v -> k.counts * v)
let[@def] rec some_gap (l : cell list) : bool = match l with [] -> false | k :: r -> some_gap r || (k.counts <> 0Z && (match k.number with None -> true | Some _ -> false))
(* The numbers that are there, each times its part, over the sum of these parts. *)
let[@def] value_at (c : chain) (v : four) : Frac_spec.frac option =
  let l = cells c v in if parts_there l = 0Z || (some_gap l && not c.leave) then None else Some { Frac_spec.top = drawn_there l; low = parts_there l }

(* {1 A window} *)

(* The images as native/images has them: the first day, a number when there is a value, and the days. *)
let[@def] rec as_words (c : chain) (l : shot list) : word list =
  match l with [] -> [] | s :: r -> Word (Some s.day) :: Word (match value_at c s.stored with None -> None | Some _ -> Some 0Z) :: Word (Some s.span) :: as_words c r
(* The sum of v c / s as one fraction. *)
let[@def] rec sum_of_all (c : chain) (x : Month_plain.frame) (l : shot list) : Frac_spec.frac =
  match l with
  | [] -> { Frac_spec.top = 0Z; low = 1Z }
  | s :: r ->
    let f = sum_of_all c x r in let days = Month_plain.weight x s.day s.span in
    (match value_at c s.stored with
      | Some v -> if 1Z <= days then { Frac_spec.top = f.Frac_spec.top * (v.Frac_spec.low * s.span) + days * v.Frac_spec.top * f.Frac_spec.low; low = f.Frac_spec.low * (v.Frac_spec.low * s.span) } else f
      | None -> f)
let[@def] is (v : t option) (w : t) : bool = match v with None -> false | Some v -> v = w
let[@def] window_right (c : chain) (from : t) (behind : t) (figure : t option) (why : t option) (number : t option) (days : t option) : bool =
  let x = { Month_plain.by_days = c.by_days; start = from; stop = behind } in let w = as_words c c.shots in let n = Month_plain.with_value x w in let all = Month_plain.weights x w in let f = sum_of_all c x c.shots in
  let reason = if Month_plain.belonging x w = 0Z then 1Z else if n = 0Z then 2Z else if c.by_days && all < c.least then 3Z else 0Z in
  is why reason && is number n && is days all
  && (match figure with
      | None -> reason <> 0Z
      | Some r -> reason = 0Z && is_nearest (f.Frac_spec.top * c.scale.a) (f.Frac_spec.low * (if not c.of_mean then 1Z else if c.by_days then all else 8Z * n) * c.scale.b) r)
(* The windows are pairs of numbers: the first day, and the day behind the last. Each has four values, in the same order, and there is nothing else. *)
let[@def] rec each_right (c : chain) (days : t option list) (r : t option list) : bool =
  match days with
  | Some from :: Some behind :: more -> (match r with figure :: why :: number :: all :: later -> window_right c from behind figure why number all && each_right c more later | _ -> false)
  | _ -> (match r with [] -> true | _ :: _ -> false)

(* {1 What is wrong} *)

let[@def] beyond (v : t option) : bool = match v with None -> false | Some v -> outside (-1_000_000Z) v 1_000_000Z
let[@def] rec odd_number (l : shot list) : bool =
  match l with [] -> false | s :: r -> odd_number r || beyond (number_of s.stored false false) || beyond (number_of s.stored true false) || beyond (number_of s.stored false true) || beyond (number_of s.stored true true)
let[@def] odd_limits (c : chain) : bool = outside (-1_000_000_000Z) c.lo 1_000_000_000Z || outside (-1_000_000_000Z) c.hi 1_000_000_000Z || c.hi < c.lo
(* The days of an image are outside their range, or the next image begins before they are over. *)
let[@def] rec odd_days (l : shot list) : bool =
  match l with [] -> false | s :: r -> outside 0Z s.day 84_005Z || outside 1Z s.span 8Z || (match r with n :: _ -> n.day < s.day + s.span | [] -> false) || odd_days r
(* The refusals behind those of the windows, in the order of the rule: 13 Size, 14 Place, 15 Image, 16 Value, 17 Least and 18 Scale. *)
let[@def] image_checks (c : chain) : check list =
  [ { code = 13Z; holds_ = 1_001Z <= many_shots c.shots }; { code = 14Z; holds_ = outside 0Z c.to_right 1_000_000_000Z || outside 0Z c.upward 1_000_000_000Z }; { code = 15Z; holds_ = odd_days c.shots };
    { code = 16Z; holds_ = odd_number c.shots || odd_limits c }; { code = 17Z; holds_ = outside 1Z c.least 366Z }; { code = 18Z; holds_ = outside 1Z c.scale.a 1_000_000_000Z || outside 1Z c.scale.b 1_000_000_000Z } ]
