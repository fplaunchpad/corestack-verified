(* The sums that are worked out along the list are those by the places of the months, and the reference that is picked out of them is that of the years. *)
open Bigint
open Asked_spec
open Curve_of_spec
open Plain_range
open Plain_curve
open Plain_month
open Pair_laws

(* {1 Places} *)

let rec (nothing_outside @ total) (l : t option list) (i : {i : t | i < 0Z || amount_of l <= i}) : {u : unit | at l i === None} = at_def l i; amount_of_def l; match l with [] -> () | _ :: r -> many_is r; nothing_outside r (i - 1Z)
let[@def] same (v : t option) (w : t option) : bool = match v, w with Some v, Some w -> v = w | None, None -> true | _ -> false
let (same_is @ total) (v : t option) (w : t option) : {u : unit | same v w === (v === w)} = same_def v w; match v, w with Some _, Some _ -> () | None, None -> () | _ -> ()
(* [past] are the months of [w] before month [i], the last one first, and [l] are those from month [i] on. *)
let[@def] rec behind (w : t option list) (past : t option list) (i : t) : bool = match past with [] -> i = 0Z | v :: r -> 1Z <= i && same v (at w (i - 1Z)) && behind w r (i - 1Z)
let[@def] rec follows (w : t option list) (i : t) (l : t option list) : bool = match l with [] -> amount_of w = i | v :: r -> i < amount_of w && same (at w i) v && follows w (i + 1Z) r
let rec (behind_pile @ total) (past : t option list) (l : t option list) (j : {j : t | 0Z <= j}) : {u : unit | at (onto past l) (amount_of past + j) === at l j && amount_of (onto past l) = amount_of past + amount_of l} =
  onto_def past l; amount_of_def past; match past with [] -> () | v :: r -> many_is r; behind_pile r (v :: l) (j + 1Z); at_def (v :: l) (j + 1Z); amount_of_def (v :: l)
let rec (it_follows @ total) (past : t option list) (l : t option list) : {u : unit | follows (onto past l) (amount_of past) l} =
  let w = onto past l in follows_def w (amount_of past) l; behind_pile past l 0Z; at_def l 0Z; amount_of_def l; many_is l;
  match l with [] -> () | v :: r -> many_is r; same_is v v; onto_def (v :: past) r; amount_of_def (v :: past); it_follows (v :: past) r
let (whole_follows @ total) (w : t option list) : {u : unit | follows w 0Z w} = onto_def [] w; amount_of_def ([] : t option list); it_follows [] w

(* {1 Sums} *)

let[@def] sum_at (w : t option list) (k : t) (i : t) : t option = if all_there w i k then Some (run w i k) else None
let rec (sum_is @ total) (w : t option list) (k : t) (past : t option list) (i : {i : t | behind w past (i + 1Z)}) (sum : t) :
    {u : unit | sum_of k past sum === (if all_there w i k then Some (sum + run w i k) else None)} =
  sum_of_def k past sum; all_there_def w i k; run_def w i k; behind_def w past (i + 1Z); known_at_def w i; value_at_def w i;
  if k <= 0Z then () else match past with [] -> nothing_outside w i | v :: r -> same_is v (at w i); (match v with Some v -> sum_is w (k - 1Z) r (i - 1Z) (sum + v) | None -> ())
[@@decreases if k <= 0Z then 0Z else k]
(* [s] are the sums of [k] months from that of month [i] on. *)
let[@def] rec sums_told (w : t option list) (k : t) (i : t) (s : t option list) : bool = match s with [] -> amount_of w = i | v :: r -> i < amount_of w && same v (sum_at w k i) && sums_told w k (i + 1Z) r
let rec (sums_are @ total) (w : t option list) (k : t) (past : t option list) (i : {i : t | 0Z <= i && behind w past i}) (l : {l : t option list | follows w i l}) : {u : unit | sums_told w k i (sums_of k past l)} =
  sums_of_def k past l; follows_def w i l; sums_told_def w k i (sums_of k past l); match l with [] -> () | v :: r -> same_is (at w i) v; same_is v (at w i); behind_def w (v :: past) (i + 1Z); sum_is w k (v :: past) i 0Z; sum_at_def w k i; same_is (sum_at w k i) (sum_at w k i); sums_are w k (v :: past) (i + 1Z) r
let (all_sums_are @ total) (w : t option list) (k : t) : {u : unit | sums_told w k 0Z (sums_of k [] w)} = whole_follows w; behind_def w [] 0Z; sums_are w k [] 0Z w

(* {1 The reference} *)

let[@def] latest (x : t) (y : t) : t = if x < y then y else x
(* The first year whose calendar month [c] is not before month [i]. *)
let[@def] year_from (q : question) (c : t) (i : t) : t = q.first + (i - c + 11Z) / 12Z
(* Years before the first month and behind the last one have no sums. *)
let rec (no_years_late @ total) (q : question) (k : {k : t | 1Z <= k}) (c : t) (y : {y : t | amount_of q.balance <= month_of q c y}) : {u : unit | by_years q k c y === []} =
  by_years_def q k c y; all_there_def q.balance (month_of q c y) k; known_at_def q.balance (month_of q c y); nothing_outside q.balance (month_of q c y); month_of_def q c y; month_of_def q c (y + 1Z);
  if q.until < y then () else no_years_late q k c (y + 1Z)
[@@decreases if q.until < y then 0Z else q.until + 1Z - y]
let rec (no_years_early @ total) (q : question) (k : {k : t | 1Z <= k}) (c : {c : t | 0Z <= c && c < 12Z}) (y : {y : t | y <= q.first}) : {u : unit | by_years q k c y === by_years q k c q.first} =
  if y = q.first then () else begin
    by_years_def q k c y; month_of_def q c y; nothing_outside q.balance (month_of q c y); all_there_def q.balance (month_of q c y) k; known_at_def q.balance (month_of q c y);
    if q.until < y then by_years_def q k c q.first else no_years_early q k c (y + 1Z) end
[@@decreases q.first - y]
let (year_moves @ total) (q : question) (c : {c : t | 0Z <= c && c < 12Z}) (i : {i : t | 0Z <= i}) :
    {u : unit | if i mod 12Z = c then year_from q c i = q.first + i / 12Z && year_from q c (i + 1Z) = year_from q c i + 1Z && month_of q c (year_from q c i) = i else year_from q c (i + 1Z) = year_from q c i} =
  year_from_def q c i; year_from_def q c (i + 1Z); month_of_def q c (year_from q c i); let _ : {u : unit | i = 12Z * (i / 12Z) + i mod 12Z && 0Z <= i mod 12Z && i mod 12Z < 12Z} = () in ()
let rec (chosen_is @ total) (q : question) (k : {k : t | 1Z <= k}) (c : {c : t | 0Z <= c && c < 12Z}) (i : {i : t | 0Z <= i}) (s : {s : t option list | sums_told q.balance k i s}) :
    {u : unit | chosen q c i s === by_years q k c (latest q.since (year_from q c i))} =
  chosen_def q c i s; sums_told_def q.balance k i s; latest_def q.since (year_from q c i);
  match s with
  | [] ->
    let y = latest q.since (year_from q c i) in year_from_def q c i; month_of_def q c y;
    let _ : {u : unit | i <= 12Z * ((i - c + 11Z) / 12Z) + c} = () in no_years_late q k c y
  | v :: r ->
    chosen_is q k c (i + 1Z) r; year_moves q c i; is_chosen_def q c i; latest_def q.since (year_from q c (i + 1Z)); sum_at_def q.balance k i; same_is v (sum_at q.balance k i);
    let y = year_from q c i in by_years_def q k c y; if q.until < y then by_years_def q k c (y + 1Z) else (); match v with Some _ -> () | None -> ()
let (reference_is @ total) (q : question) (k : {k : t | 1Z <= k}) (c : {c : t | 0Z <= c && c < 12Z}) : {u : unit | chosen q c 0Z (sums_of k [] q.balance) === reference q k c} =
  all_sums_are q.balance k; chosen_is q k c 0Z (sums_of k [] q.balance); reference_def q k c; year_from_def q c 0Z; latest_def q.since q.first; if q.since < q.first then no_years_early q k c q.since else ()

(* {1 Sizes} *)

let rec (not_many @ total) (q : question) (k : t) (c : {c : t | 0Z <= c && c < 12Z}) (i : {i : t | 0Z <= i}) (s : {s : t option list | sums_told q.balance k i s}) :
    {u : unit | amount_of (chosen q c i s) <= year_from q c (amount_of q.balance) - year_from q c i} =
  chosen_def q c i s; sums_told_def q.balance k i s; amount_of_def (chosen q c i s);
  match s with [] -> () | v :: r -> not_many q k c (i + 1Z) r; year_moves q c i; is_chosen_def q c i; (match v with Some _ -> () | None -> ())
let (at_most_201 @ total) (q : {q : question | amount_of q.balance <= 2_406Z}) (k : {k : t | 1Z <= k}) (c : {c : t | 0Z <= c && c < 12Z}) : {u : unit | amount_of (reference q k c) <= 201Z} =
  reference_is q k c; all_sums_are q.balance k; not_many q k c 0Z (sums_of k [] q.balance); year_from_def q c 0Z; year_from_def q c (amount_of q.balance)
let rec (value_within @ total) (l : {l : t option list | not (bad_balance l)}) (i : t) : {u : unit | -1_000_000_000Z <= value_at l i && value_at l i <= 1_000_000_000Z} =
  value_at_def l i; at_def l i; bad_balance_def l;
  match l with [] -> () | v :: r -> (match v with Some v -> off_def (-1_000_000_000Z) v 1_000_000_000Z | None -> ()); if i = 0Z then () else begin value_within r (i - 1Z); value_at_def r (i - 1Z) end
let rec (run_within @ total) (l : {l : t option list | not (bad_balance l)}) (i : t) (k : {k : t | 0Z <= k}) : {u : unit | 0Z - 1_000_000_000Z * k <= run l i k && run l i k <= 1_000_000_000Z * k} =
  run_def l i k; if k = 0Z then () else begin value_within l i; run_within l (i - 1Z) (k - 1Z) end
[@@decreases k]
let rec (years_within @ total) (q : {q : question | not (bad_balance q.balance)}) (k : {k : t | 1Z <= k && k <= 12Z}) (c : t) (y : t) : {u : unit | all_within 12_000_000_000Z (by_years q k c y)} =
  by_years_def q k c y; all_within_def 12_000_000_000Z (by_years q k c y); if q.until < y then () else begin years_within q k c (y + 1Z); run_within q.balance (month_of q c y) k end
[@@decreases if q.until < y then 0Z else q.until + 1Z - y]
