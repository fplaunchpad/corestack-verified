(* The rain of four weeks against the normal, in percent, and its class: sections 4 and 5 of the rule. Definition.

   From [cell] on everything is worked out from the weekly sums of each cell, and these functions are also the code. *)
open Numbers
open Common_spec

(* The first 8 numbers of the file: 4, and then these. Behind them stand the weights of the [cells] cells, and then for each cell [years] lists of [days]
   numbers: the season, and the past years one after the other. *)
type job = { ratios : int; strict : int; older : int; past : int; cells : int; years : int; days : int }
let[@def] job_of (b : bytes) : job = { ratios = num b 1; strict = num b 2; older = num b 3; past = num b 4; cells = num b 5; years = num b 6; days = num b 7 }

module Size = struct
  open Bigint
  let[@def] wanted (j : job) = 8Z + of_int j.cells + of_int j.cells * of_int j.years * of_int j.days
end
let[@def] fits (b : bytes) (j : job) =
  8 <= count b && Int.Refined.rem (Iarray.length b) 8 = 0 && 0 <= j.cells && 0 <= j.years && 0 <= j.days && Bigint.equal (Bigint.of_int (count b)) (Size.wanted j)
  && flag j.ratios && flag j.strict && flag j.older

let[@def] refused (b : bytes) (j : job) : int option =
  if not (fits b j) then Some 0
  else if not (1 <= j.past && j.past <= 120) then Some 1
  else if not (1 <= j.cells && j.cells <= 100_000 && all_in b 1 1_000_000 8 (8 + j.cells)) then Some 2
  else if not (j.years = j.past + 1 && j.days = 28) then Some 3
  else if not (all_in b (-1) 2_000_000 (8 + j.cells) (count b)) then Some 4
  else None

(* {1 The weeks of a cell} *)

(* The sum of the [n] numbers from place [i] on, and -1 when one of them is missing. *)
let[@def] rec week (b : bytes) (i : int) (n : int) : int =
  if 0 < n then (let later = week b (i + 1) (n - 1) in let v = num b i in if v < 0 || later < 0 then -1 else v + later) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The sum of the same week over [n] years. The first of these weeks is at place [i], and the same day of the next year is 28 places on. *)
let[@def] rec weeks (b : bytes) (i : int) (n : int) : int =
  if 0 < n then (let later = weeks b (i + 28) (n - 1) in let v = week b i 7 in if v < 0 || later < 0 then -1 else v + later) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* A number for each of the four weeks. -1 is missing. *)
type four = { w1 : int; w2 : int; w3 : int; w4 : int }
(* A cell with the rain of the season, and with the sum of its past years. The normal is this sum divided by the number of these years. *)
type cell = { weight : int; rain : four; normal : four }
let[@def] cell (b : bytes) (j : job) (w : int) (i : int) : cell =
  { weight = num b w; rain = { w1 = week b i 7; w2 = week b (i + 7) 7; w3 = week b (i + 14) 7; w4 = week b (i + 21) 7 };
    normal = { w1 = weeks b (i + 28) j.past; w2 = weeks b (i + 35) j.past; w3 = weeks b (i + 42) j.past; w4 = weeks b (i + 49) j.past } }
(* The [n] cells whose first weight is at place [w] and whose first number is at place [i]. *)
let[@def] rec cells (b : bytes) (j : job) (w : int) (i : int) (n : int) : cell list =
  if 0 < n then cell b j w i :: cells b j (w + 1) (i + 28 * (j.past + 1)) (n - 1) else []
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Fractions}  [top] / [bottom] with a [bottom] above 0, or [Missing]. *)

type ratio = { top : Bigint.t; bottom : Bigint.t }
type value = Missing | Ratio of ratio

let[@def] pick (f : four) (w : int) = if w = 1 then f.w1 else if w = 2 then f.w2 else if w = 3 then f.w3 else f.w4

module Exact = struct
  open Bigint
  (* The cells with a number: the sum of their weights times these numbers, the sum of their weights, and whether a cell has none. *)
  type tally = { sum : t; weights : t; gap : bool }
  let[@def] rec tally (l : cell list) (normal : bool) (w : int) : tally =
    match l with
    | [] -> { sum = 0Z; weights = 0Z; gap = false }
    | c :: later ->
      let t = tally later normal w in
      let v = pick (if normal then c.normal else c.rain) w in
      if Stdlib.( < ) v 0 then { t with gap = true } else { t with sum = of_int c.weight * of_int v + t.sum; weights = of_int c.weight + t.weights }

  (* The mean by weight of one week. [years] divides the sums of the normal, and is 1 for the season. *)
  let[@def] mean (strict : bool) (years : int) (t : tally) : value =
    if t.weights <= 0Z || (strict && t.gap) then Missing else Ratio { top = t.sum; bottom = of_int years * t.weights }

  let[@def] plus (a : value) (b : value) : value =
    match a, b with Ratio a, Ratio b -> Ratio { top = a.top * b.bottom + b.top * a.bottom; bottom = a.bottom * b.bottom } | _ -> Missing

  (* 100 (a - n) / n. *)
  let[@def] deviation (a : value) (n : value) : value =
    match a, n with
    | Ratio a, Ratio n -> if n.top <= 0Z then Missing else Ratio { top = 100Z * (a.top * n.bottom - n.top * a.bottom); bottom = n.top * a.bottom }
    | _ -> Missing

  let[@def] four_weeks (strict : bool) (years : int) (normal : bool) (l : cell list) : value =
    let one w = mean strict years (tally l normal w) in plus (one 1) (plus (one 2) (plus (one 3) (one 4)))

  (* [mean] = totals. *)
  let[@def] of_totals (strict : bool) (past : int) (l : cell list) : value = deviation (four_weeks strict 1 false l) (four_weeks strict past true l)

  (* [mean] = ratios: first the deviation of a cell on its own. *)
  let[@def] whole (years : int) (f : four) : value =
    if Stdlib.( || ) (Stdlib.( || ) (Stdlib.( < ) f.w1 0) (Stdlib.( < ) f.w2 0)) (Stdlib.( || ) (Stdlib.( < ) f.w3 0) (Stdlib.( < ) f.w4 0)) then Missing
    else Ratio { top = of_int f.w1 + of_int f.w2 + of_int f.w3 + of_int f.w4; bottom = of_int years }
  let[@def] of_cell (past : int) (c : cell) : value = deviation (whole 1 c.rain) (whole past c.normal)

  (* The sum of weights times deviations as a fraction, the sum of the weights, and whether a cell has none. *)
  type mixed = { up : t; low : t; weighed : t; hole : bool }
  let[@def] rec mix (past : int) (l : cell list) : mixed =
    match l with
    | [] -> { up = 0Z; low = 1Z; weighed = 0Z; hole = false }
    | c :: later ->
      let m = mix past later in
      match of_cell past c with
      | Missing -> { m with hole = true }
      | Ratio q -> { m with up = m.up * q.bottom + of_int c.weight * q.top * m.low; low = m.low * q.bottom; weighed = of_int c.weight + m.weighed }
  let[@def] of_ratios (strict : bool) (past : int) (l : cell list) : value =
    let m = mix past l in if m.weighed <= 0Z || (strict && m.hole) then Missing else Ratio { top = m.up; bottom = m.low * m.weighed }

  (* {1 The numbers given out} *)

  (* The nearest whole number to 100 q: the largest that is at most 100 q + 1/2. *)
  let[@def] hundredths (q : value) : t = match q with Missing -> -1_000_000Z | Ratio q -> if q.bottom <= 0Z then -1_000_000Z else (200Z * q.top + q.bottom) / (2Z * q.bottom)

  (* -1 not known, 0 normal, 1 deficit, 2 scanty. *)
  let[@def] class_of (older : bool) (q : value) : t =
    match q with
    | Missing -> -1Z
    | Ratio q -> if -19Z * q.bottom <= q.top then 0Z else if older then (if -59Z * q.bottom <= q.top then 1Z else 2Z) else if -60Z * q.bottom < q.top then 1Z else 2Z

  let[@def] numbers (older : bool) (q : value) : t list =
    match q with Missing -> [hundredths q; class_of older q; 0Z; 0Z] | Ratio r -> [hundredths q; class_of older q; r.top; r.bottom]
end

(* {1 The answer}  One line: the deviation, its class, and the exact q as a numerator and a denominator, both 0 when it is missing. *)

let[@def] exact (j : job) (l : cell list) : value = if j.ratios = 1 then Exact.of_ratios (j.strict = 1) j.past l else Exact.of_totals (j.strict = 1) j.past l
let[@def] answer (b : bytes) : line list =
  let j = job_of b in
  match refused b j with
  | Some why -> [Refused why]
  | None -> [Numbers (Exact.numbers (j.older = 1) (exact j (cells b j 8 (8 + j.cells) j.cells)))]
