(* Words for the laws of answer_laws.ml: which value of an answer of section 4 stands for what. [a] are the values behind the 0, and [q] gives the years. *)
open Bigint
open Land_spec
open Works_spec

let[@def] rec behind (n : t) (a : t option list) : t option list = if n <= 0Z then a else match a with [] -> [] | _ :: r -> behind (n - 1Z) r
[@@decreases if n < 0Z then 0Z else n]
let[@def] value_at (n : t) (a : t option list) : t option = match behind n a with [] -> None | v :: _ -> v
(* The counts of a region: one for each year and kind. *)
let[@def] width (q : jobs) : t = 8Z * (q.upto - q.from + 1Z)
(* What stands behind the number [v] when [k] regions are there, or None when none of them has it. Behind its counts a region has its total, and then 0 or 1 for low. *)
let[@def] rec row_of (w : t) (k : t) (v : int) (a : t option list) : t option list option =
  if k <= 0Z then None else match a with [] -> None | n :: r -> if (match n with None -> false | Some n -> n = of_int v) then Some r else row_of w (k - 1Z) v (behind (w + 2Z) r)
[@@decreases if k < 0Z then 0Z else k]
let[@def] row (q : jobs) (v : int) (a : t option list) : t option list option = match a with [] -> None | k :: r -> (match k with None -> None | Some k -> row_of (width q) k v r)
let[@def] is_there (q : jobs) (v : int) (a : t option list) : bool = match row q v a with None -> false | Some _ -> true
let[@def] in_row (q : jobs) (v : int) (n : t) (a : t option list) : t option = match row q v a with None -> None | Some r -> value_at n r
let[@def] count_said (q : jobs) (v : int) (year : t) (kind : t) (a : t option list) : t option = in_row q v (8Z * (year - q.from) + kind) a
let[@def] total_said (q : jobs) (v : int) (a : t option list) : t option = in_row q v (width q) a
let[@def] low_said (q : jobs) (v : int) (a : t option list) : t option = in_row q v (width q + 1Z) a
(* The totals of the first [k] regions together, where each is a number. *)
let[@def] rec totals_of (w : t) (k : t) (a : t option list) : t =
  if k <= 0Z then 0Z else match a with [] -> 0Z | _ :: r -> (match value_at w r with None -> 0Z | Some n -> n) + totals_of w (k - 1Z) (behind (w + 2Z) r)
[@@decreases if k < 0Z then 0Z else k]
let[@def] totals (q : jobs) (a : t option list) : t = match a with [] -> 0Z | k :: r -> (match k with None -> 0Z | Some k -> totals_of (width q) k r)
(* The six numbers at the end: 0 undated, 1 other years, 2 left out, 3 outside, 4 counted, 5 without a position. *)
let[@def] works_said (q : jobs) (i : t) (a : t option list) : t option = match a with [] -> None | k :: r -> (match k with None -> None | Some k -> value_at ((width q + 3Z) * k + i) r)

(* {1 Other questions} *)

let[@def] rec both (a : work list) (b : work list) : work list = match a with [] -> b | w :: r -> w :: both r b
let[@def] with_works (q : jobs) (m : work list) : jobs = { from = q.from; upto = q.upto; unknown = q.unknown; shared = q.shared; enough = q.enough; areas = q.areas; works = m }
let[@def] with_unknown (q : jobs) (u : t) : jobs = { from = q.from; upto = q.upto; unknown = u; shared = q.shared; enough = q.enough; areas = q.areas; works = q.works }
let[@def] with_areas (q : jobs) (l : shed list) : jobs = { from = q.from; upto = q.upto; unknown = q.unknown; shared = q.shared; enough = q.enough; areas = l; works = q.works }
(* The line [h] at the place [i], from 0 on. *)
let[@def] rec with_line (i : t) (h : shed) (l : shed list) : shed list = if i <= 0Z then h :: l else match l with [] -> [ h ] | g :: r -> g :: with_line (i - 1Z) h r
[@@decreases if i < 0Z then 0Z else i]
(* The works at the places [i] and [i + 1] change places. *)
let[@def] rec swapped (i : t) (m : work list) : work list =
  match m with [] -> [] | a :: r -> if i <= 0Z then (match r with [] -> m | b :: s -> b :: a :: s) else a :: swapped (i - 1Z) r
let[@def] sum_of (a : t option) (b : t option) : t option = match a, b with Some a, Some b -> Some (a + b) | _ -> None
