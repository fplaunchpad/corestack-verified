(* Section 8, greenness without its bad dates and its mean, and section 9, fire figures of a watershed. Definition. *)
open Bigint
open Basic_spec

(* {1 Section 8} *)

type date = { day : t; ndvi : t option; weight : t option }
(* The value when it is good. *)
let[@def] good (drop : t list) (x : date) : t option =
  match x.ndvi with
  | None -> None
  | Some v -> (match drop with [] -> Some v | _ -> (match x.weight with None -> None | Some w -> if is_in w drop then None else Some v))
(* [closed]: the last day belongs to the window. *)
let[@def] in_window (closed : bool) (first : t) (last : t) (x : date) : bool = first <= x.day && (x.day < last || (x.day = last && closed))
let[@def] rec good_values (drop : t list) (l : date list) (more : t list) : t list = match l with [] -> more | x :: rest -> maybe_written (good drop x) (good_values drop rest more)
let[@def] rec good_sum (closed : bool) (first : t) (last : t) (drop : t list) (l : date list) : t =
  match l with [] -> 0Z | x :: rest -> (if in_window closed first last x then (match good drop x with None -> 0Z | Some v -> v) else 0Z) + good_sum closed first last drop rest
let[@def] rec good_count (closed : bool) (first : t) (last : t) (drop : t list) (l : date list) : t =
  match l with [] -> 0Z | x :: rest -> (if in_window closed first last x then (match good drop x with None -> 0Z | Some _ -> 1Z) else 0Z) + good_count closed first last drop rest
let[@def] rec window_count (closed : bool) (first : t) (last : t) (l : date list) : t = match l with [] -> 0Z | x :: rest -> one_if (in_window closed first last x) + window_count closed first last rest
let[@def] green_answer (closed : bool) (first : t) (last : t) (drop : t list) (l : date list) : t list =
  let k = good_count closed first last drop l in
  good_values drop l (maybe_written (if k = 0Z then None else Some (nearest (good_sum closed first last drop l) k)) [ k; window_count closed first last l ])

(* {1 Section 9} *)

type fire = { inside : t; power : t option; peak : t option; days : t option }
(* Each number of a pixel is missing for itself: 1 is its power, 2 its peak and 3 its days. *)
let[@def] fire_number (which : t) (x : fire) : t option = if which = 1Z then x.power else if which = 2Z then x.peak else x.days
(* The sum of the parts, and of part times number, over the pixels whose number is known. *)
let[@def] rec part_sum (which : t) (l : fire list) : t = match l with [] -> 0Z | x :: rest -> (match fire_number which x with None -> 0Z | Some _ -> x.inside) + part_sum which rest
let[@def] rec weighed_sum (which : t) (l : fire list) : t = match l with [] -> 0Z | x :: rest -> (match fire_number which x with None -> 0Z | Some v -> x.inside * v) + weighed_sum which rest
let[@def] rec all_parts (l : fire list) : t = match l with [] -> 0Z | x :: rest -> x.inside + all_parts rest
let[@def] rec largest_peak (l : fire list) : t option =
  match l with [] -> None | x :: rest -> (match x.peak, largest_peak rest with None, m -> m | Some v, None -> Some v | Some v, Some w -> Some (if v < w then w else v))
let[@def] mean_power (years : t) (l : fire list) : t option = let p = part_sum 1Z l in if p = 0Z then None else Some (nearest (100Z * weighed_sum 1Z l) (years * p))
let[@def] days_a_year (years : t) (least : t) (l : fire list) : t option =
  let s = weighed_sum 3Z l in if part_sum 3Z l = 0Z then None else Some (if s < 1_000Z * least then 0Z else nearest s (1_000Z * years))
let[@def] fires_answer (years : t) (least : t) (l : fire list) : t list =
  maybe_written (mean_power years l) (maybe_written (largest_peak l) (maybe_written (days_a_year years least l) [ all_parts l; part_sum 3Z l ]))
