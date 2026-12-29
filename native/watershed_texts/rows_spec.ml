(* Section 15 of the rule: rows of figures, their totals, means, ratios, the most frequent value and trends. Definition.

   A question is [15 c how gaps scale crit R n] and R rows of n entries, each of [c] cells. *)
open Bigint
open Word_spec
open Cell_spec

(* {1 Entries}  A value and what it is weighed with or divided by. *)

type pair = { x : cell; y : cell }
let[@def] rec single (l : cell list) : pair list = match l with [] -> [] | x :: rest -> { x; y = known 1Z } :: single rest
let[@def] rec by_two (l : cell list) : pair list = match l with x :: y :: rest -> { x; y } :: by_two rest | _ -> []
(* Each value with the one beside it in another list, and each with the same one. *)
let[@def] rec beside (l : cell list) (m : cell list) : pair list = match l, m with x :: l, y :: m -> { x; y } :: beside l m | _ -> []
let[@def] rec all_with (l : cell list) (y : cell) : pair list = match l with [] -> [] | x :: rest -> { x; y } :: all_with rest y

let[@def] gap_of (e : pair) : t = if e.x.why <> 0Z then e.x.why else e.y.why
let[@def] rec used_pairs (l : pair list) : t = match l with [] -> 0Z | e :: rest -> one_if (gap_of e = 0Z) + used_pairs rest
let[@def] rec first_gap_of (l : pair list) : t = match l with [] -> 0Z | e :: rest -> if gap_of e <> 0Z then gap_of e else first_gap_of rest
let[@def] rec product_sum (l : pair list) : t = match l with [] -> 0Z | e :: rest -> (if gap_of e = 0Z then num e.x * num e.y else 0Z) + product_sum rest
let[@def] rec x_sum (l : pair list) : t = match l with [] -> 0Z | e :: rest -> (if gap_of e = 0Z then num e.x else 0Z) + x_sum rest
let[@def] rec y_sum (l : pair list) : t = match l with [] -> 0Z | e :: rest -> (if gap_of e = 0Z then num e.y else 0Z) + y_sum rest
(* The sum of x / y over the used entries with y above 0, and how many these are. *)
type quotients = { above : t; below : t; m : t }
let[@def] rec quotients (l : pair list) : quotients =
  match l with
  | [] -> { above = 0Z; below = 1Z; m = 0Z }
  | e :: rest -> let r = quotients rest in if gap_of e = 0Z && 0Z < num e.y then { above = num e.x * r.below + num e.y * r.above; below = num e.y * r.below; m = r.m + 1Z } else r
let[@def] why_pairs (gaps : t) (l : pair list) : t =
  match l with [] -> 5Z | _ :: _ -> let why = first_gap_of l in if why <> 0Z && gaps = 1Z && used_pairs l <> 0Z then 0Z else why

(* {1 The most frequent value, and trends} *)

let[@def] rec values (l : pair list) : t list = match l with [] -> [] | e :: rest -> if gap_of e = 0Z then num e.x :: values rest else values rest
let[@def] rec running (before : t) (l : t list) : t list = match l with [] -> [] | v :: rest -> (before + v) :: running (before + v) rest
let[@def] rec same_as (v : t) (l : t list) : t = match l with [] -> 0Z | w :: rest -> one_if (w = v) + same_as v rest
type leader = { value : t; many : t }
let[@def] rec leader (all : t list) (l : t list) : leader =
  match l with
  | [] -> { value = 0Z; many = 0Z }
  | v :: rest -> let later = leader all rest in let many = same_as v all in if later.many < many || (later.many = many && v < later.value) then { value = v; many } else later
(* How many of the later values are larger, less how many are smaller. *)
let[@def] rec lead (v : t) (l : t list) : t = match l with [] -> 0Z | w :: rest -> (if v < w then 1Z else if w < v then -1Z else 0Z) + lead v rest
let[@def] rec leads (l : t list) : t = match l with [] -> 0Z | v :: rest -> lead v rest + leads rest
let[@def] rec ties (all : t list) (l : t list) : t = match l with [] -> 0Z | v :: rest -> let many = same_as v all in (many - 1Z) * (2Z * many + 5Z) + ties all rest
let[@def] rec length (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + length rest
let[@def] trend_sign (crit : t) (l : t list) : t =
  let s = leads l in let k = length l in let size = if s < 0Z then 0Z - s else s in
  if s = 0Z || 18Z * (size - 1Z) * (size - 1Z) * 100_000_000Z <= crit * (k * (k - 1Z) * (2Z * k + 5Z) - ties l l) then 0Z else if 0Z < s then 1Z else -1Z

(* {1 The figure of a row}  A fraction, and why it is missing, 0 when it is there. *)

type exact = { top : t; under : t; lack : t }
let[@def] answered (why : t) (answer : bool) (top : t) (under : t) : exact = { top; under; lack = (if why <> 0Z then why else if answer then 0Z else 5Z) }
let[@def] total_of (gaps : t) (l : pair list) : exact = answered (why_pairs gaps l) true (product_sum l) 1Z
let[@def] mean_of (gaps : t) (l : pair list) : exact = answered (why_pairs gaps l) (0Z < y_sum l) (product_sum l) (y_sum l)
let[@def] ratio_of (gaps : t) (l : pair list) : exact = answered (why_pairs gaps l) (0Z < y_sum l) (x_sum l) (y_sum l)
let[@def] ratios_of (gaps : t) (l : pair list) : exact = let r = quotients l in answered (why_pairs gaps l) (0Z < r.m) r.above (r.m * r.below)
let[@def] frequent_of (gaps : t) (l : pair list) : exact = let v = values l in answered (why_pairs gaps l) true (leader v v).value 1Z
(* [turn] is 1 for the values and 2 for their running totals, which a gap ends. *)
let[@def] trend_of (turn : t) (gaps : t) (crit : t) (l : pair list) : exact =
  let v = values l in if turn = 2Z then answered (why_pairs 0Z l) (5Z <= length v) (trend_sign crit (running 0Z v)) 1Z else answered (why_pairs gaps l) (5Z <= length v) (trend_sign crit v) 1Z
(* [how] is 1 total, 2 mean, 3 ratio, 4 ratios, 5 frequent, 6 trend and 7 level. *)
let[@def] row_figure (how : t) (gaps : t) (crit : t) (l : pair list) : exact =
  if how = 1Z then total_of gaps l else if how = 2Z then mean_of gaps l else if how = 3Z then ratio_of gaps l else if how = 4Z then ratios_of gaps l else if how = 5Z then frequent_of gaps l
  else trend_of (how - 5Z) gaps crit l

(* What is given out of it: rounded, and as it is. *)
let[@def] rounded (scale : t) (e : exact) : cell = over e.lack (nearest (scale * e.top) e.under)
let[@def] put_exact (e : exact) (rest : t option list) : t option list = if e.lack <> 0Z then None :: None :: Some e.lack :: rest else Some e.top :: Some e.under :: Some 0Z :: rest

(* {1 A question} *)

let[@def] entries (c : t) (l : cell list) : pair list = if c = 2Z then by_two l else single l
let[@def] rec row_figures (c : t) (how : t) (gaps : t) (scale : t) (crit : t) (n : t) (rows : t) (l : cell list) : t option list =
  if rows <= 0Z then []
  else let e = entries c (first_cells (c * n) l) in let f = row_figure how gaps crit e in
    put (rounded scale f) (put_exact f (Some (used_pairs e) :: row_figures c how gaps scale crit n (rows - 1Z) (cells_behind (c * n) l)))
[@@decreases if rows <= 0Z then 0Z else rows]
(* Some weight is below 0: the third of four words. *)
let[@def] rec some_below (l : word list) : bool = match l with _ :: _ :: y :: _ :: rest -> number y < 0Z || some_below rest | _ -> false
let[@def] most (how : t) : t = if how = 4Z then 100Z else if 5Z <= how then 1_000Z else 1_000_000Z

let[@def] rows_reply (l : word list) : t option list =
  match l with
  | _ :: Word (Some c) :: how :: gaps :: scale :: crit :: Word (Some rows) :: Word (Some n) :: rest ->
    if not ((c = 1Z || c = 2Z) && 0Z <= rows && 0Z <= n && words rest = 2Z * (c * n * rows)) then refuse 2Z
    else if not (is_from_to 1Z how (if c = 1Z then 7Z else 4Z) && is_from_to 0Z gaps 1Z && is_from_to 1Z scale 1_000_000Z && is_from_to 0Z crit 1_000_000_000Z) || (c = 2Z && some_below rest) then refuse 11Z
    else if rows < 1Z || 1_000_000Z < rows || most (number how) < n then refuse 12Z
    else
      let cells = cells_of rest in
      if not (are_cells (-100_000_000_000_000Z) 100_000_000_000_000Z cells) then refuse 13Z
      else Some 0Z :: row_figures c (number how) (number gaps) (number scale) (number crit) n rows cells
  | _ -> refuse 2Z
