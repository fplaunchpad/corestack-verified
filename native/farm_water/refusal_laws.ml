(* The reason that question_spec.ml gives for a refusal is the first that holds in plain.ml, and there is none exactly when it gives none. *)
open Bigint
open Rule_spec
open Question_spec
open Plain
open Place_laws

let (odd_is @ total) (low : t) (high : t) (v : t) : {u : unit | there_in_range low high v === not (odd low high v) && is_missing v === gone v} =
  odd_def low high v; there_in_range_def low high v; in_range_def low high v; is_missing_def v; missing_def ()

let rec (all_are @ total) (l : t list) (i : {i : t | 0Z <= i && i <= amount l}) (low : t) (high : t) : {u : unit | some_odd l i (amount l) 1Z low high === not (all_in_range low high (rest_at l i))} =
  some_odd_def l i (amount l) 1Z low high; all_in_range_def low high (rest_at l i); step l i; odd_is low high (number_at l i);
  if i < amount l then all_are l (i + 1Z) low high else ()
[@@decreases below l i]

(* From place [i] on there are [n] months of three numbers. *)
let rec (months_are @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n && amount l = i + 3Z * n}) :
    {u : unit | let stop = amount l in let r = rest_at l i in
      rates_right r === (not (some_odd l i stop 3Z 0Z 1_000_000Z) && not (some_odd l (i + 1Z) stop 3Z 0Z 1_000_000Z)) && corrected_right r === not (some_odd l (i + 2Z) stop 3Z 0Z 50_000_000_000_000_000Z)} =
  let r = rest_at l i in let stop = amount l in let most = 50_000_000_000_000_000Z in
  rates_right_def r; corrected_right_def r; step l i; step l (i + 1Z); step l (i + 2Z);
  some_odd_def l i stop 3Z 0Z 1_000_000Z; some_odd_def l (i + 1Z) stop 3Z 0Z 1_000_000Z; some_odd_def l (i + 2Z) stop 3Z 0Z most;
  odd_is 0Z 1_000_000Z (number_at l i); odd_is 0Z 1_000_000Z (number_at l (i + 1Z)); odd_is 0Z most (number_at l (i + 2Z));
  if n = 0Z then () else months_are l (i + 3Z) (n - 1Z)
[@@decreases n]

(* And here [n] pairs of index and class. *)
let rec (pairs_are @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n && amount l = i + 2Z * n}) :
    {u : unit | let stop = amount l in let r = rest_at l i in
      values_right r === (not (some_odd l i stop 2Z 0Z 10_000Z) && not (some_odd l (i + 1Z) stop 2Z 0Z 2Z)) && pairs_right r === not (some_single l i stop)} =
  let r = rest_at l i in let stop = amount l in
  values_right_def r; pairs_right_def r; step l i; step l (i + 1Z);
  some_odd_def l i stop 2Z 0Z 10_000Z; some_odd_def l (i + 1Z) stop 2Z 0Z 2Z; some_single_def l i stop; odd_is 0Z 10_000Z (number_at l i); odd_is 0Z 2Z (number_at l (i + 1Z));
  if n = 0Z then () else pairs_are l (i + 2Z) (n - 1Z)
[@@decreases n]

let (refused_told @ total) (l : t list) (q : {q : question | stands l q}) : {u : unit | if refusal q = 0Z then is_accepted l else is_refused l (refusal q)} =
  let why = refusal q in let r = 10Z * number_at l 0Z in
  stands_def l q; refusal_def q; is_accepted_def l; is_refused_def l why; last_reason_def (number_at l 0Z);
  let last = last_reason (number_at l 0Z) in
  let holds (f : t) (last : t) : {u : unit | none_holds l f last === (last < f || (not (wrong l f) && none_holds l (f + 1Z) last))} = none_holds_def l f last in
  holds (r + 1Z) last; holds (r + 2Z) last; holds (r + 3Z) last; holds (r + 4Z) last; holds (r + 5Z) last; holds (r + 6Z) last; holds (r + 7Z) last;
  holds (r + 1Z) (why - 1Z); holds (r + 2Z) (why - 1Z); holds (r + 3Z) (why - 1Z); holds (r + 4Z) (why - 1Z); holds (r + 5Z) (why - 1Z); holds (r + 6Z) (why - 1Z);
  wrong_def l (r + 1Z); wrong_def l (r + 2Z); wrong_def l (r + 3Z); wrong_def l (r + 4Z); wrong_def l (r + 5Z); wrong_def l (r + 6Z);
  match q with
  | Correct (_, y, x, aets) -> amount_up aets; in_range_def 1_900Z 2_098Z y; odd_is 0Z 30_000Z x; all_are l 4Z 0Z 1_000_000Z
  | Adequacy (_, _, _, aet_year, pet_year, w, months) ->
    amount_up months; years_right_def aet_year pet_year w; odd_is 0Z 1_000_000_000Z aet_year; odd_is 0Z 1_000_000_000Z pet_year; is_missing_fraction_def w; missing_def ();
    if amount l = 44Z then months_are l 8Z 12Z else ()
  | Droughts (need, dry, n, years) -> amount_up years; in_range_def 1Z 4Z need; in_range_def 1Z 4Z dry; if amount years = 8Z * n then pairs_are l 4Z (4Z * n) else ()
  | Types (need, _, n, years) -> amount_up years; in_range_def 1Z 4Z need; if amount years = 8Z * n then pairs_are l 4Z (4Z * n) else ()

(* Refused and accepted exclude each other. *)
let rec (one_holds @ total) (l : t list) (from : t) (last : t) (why : {w : t | from <= w && w <= last && wrong l w}) : {u : unit | not (none_holds l from last)} =
  none_holds_def l from last; if why = from then () else one_holds l (from + 1Z) last why
[@@decreases if from <= last then last + 1Z - from else 0Z]
let (not_accepted @ total) (l : t list) (why : {w : t | is_refused l w}) : {u : unit | not (is_accepted l)} =
  is_refused_def l why; is_accepted_def l; let s = number_at l 0Z in one_holds l (10Z * s + 1Z) (last_reason s) why
