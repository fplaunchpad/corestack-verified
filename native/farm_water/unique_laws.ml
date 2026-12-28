(* The second statement fixes the numbers of an answer: two lists of numbers that it takes for one accepted line are the same, and at most one
   reason of refusal fits a line. *)
open Bigint
open Plain

(* {1 Lists by their places} *)

(* The numbers at the places from [i] up to and without [stop] are the same. *)
let[@def] rec same_from (a : t list) (b : t list) (i : t) (stop : t) : bool = stop <= i || (number_at a i = number_at b i && same_from a b (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let rec (amount_0 @ total) (l : t list) : {u : unit | 0Z <= amount l} = amount_def l; match l with [] -> () | _ :: r -> amount_0 r
let rec (shifted @ total) (x : t) (y : t) (a : t list) (b : t list) (i : {i : t | 0Z <= i}) (stop : {s : t | same_from (x :: a) (y :: b) (i + 1Z) (s + 1Z)}) : {u : unit | same_from a b i stop} =
  same_from_def (x :: a) (y :: b) (i + 1Z) (stop + 1Z); same_from_def a b i stop; number_at_def (x :: a) (i + 1Z); number_at_def (y :: b) (i + 1Z);
  if i < stop then shifted x y a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (same_list @ total) (a : t list) (b : {b : t list | amount a = amount b && same_from a b 0Z (amount a)}) : {u : unit | a === b} =
  amount_def a; amount_def b; same_from_def a b 0Z (amount a); number_at_def a 0Z; number_at_def b 0Z;
  match a, b with [], [] -> () | x :: a, y :: b -> amount_0 a; amount_0 b; shifted x y a b 0Z (amount a); same_list a b | [], _ :: r -> amount_0 r | _ :: r, [] -> amount_0 r
let rec (same_at @ total) (a : t list) (b : t list) (i : t) (stop : {s : t | same_from a b i s}) (k : {k : t | i <= k && k < stop}) : {u : unit | number_at a k = number_at b k} =
  same_from_def a b i stop; if k = i then () else same_at a b (i + 1Z) stop k
[@@decreases if i < stop then stop - i else 0Z]
let rec (joined @ total) (a : t list) (b : t list) (i : t) (m : {m : t | i <= m && same_from a b i m}) (stop : {s : t | same_from a b m s}) : {u : unit | same_from a b i stop} =
  same_from_def a b i m; same_from_def a b i stop; if i < m then joined a b (i + 1Z) m stop else ()
[@@decreases if i < m then m - i else 0Z]

let (one_round @ total) (a : t) (b : {b : t | 0Z < b}) (m : {m : t | rounds a b m}) (k : {k : t | rounds a b k}) : {u : unit | m = k} =
  rounds_def a b m; rounds_def a b k;
  let apart (m : t) (k : {k : t | m < k}) : {u : unit | m * b + b <= k * b} = let _ : {u : unit | k * b = m * b + (k - m) * b && b <= (k - m) * b} = () in () in
  if m < k then apart m k else if k < m then apart k m else ()

(* {1 Section 3} *)

let rec (one_months @ total) (l : t list) (a : t list) (b : t list) (i : {i : t | 1Z <= i && i <= 13Z && months_say l a i && months_say l b i}) : {u : unit | same_from a b i 13Z && same_from a b (14Z + i) 27Z} =
  months_say_def l a i; months_say_def l b i; same_from_def a b i 13Z; same_from_def a b (14Z + i) 27Z;
  if i = 13Z then () else begin
    month_says_def l a i; month_says_def l b i; exact_at_def a i; exact_at_def b i; one_months l a b (i + 1Z);
    if gone (number_at l (3Z + i)) || gone (number_at l 3Z) then () else one_round (exact_at a i) 10_000_000_000Z (number_at a i) (number_at b i)
  end
[@@decreases 13Z - i]
let rec (one_known @ total) (y : t) (a : t list) (b : {b : t list | same_from a b 15Z 27Z}) (i : {i : t | 1Z <= i && i <= 13Z}) :
    {u : unit | known a i = known b i && known_days y a i = known_days y b i && known_water y a i = known_water y b i && 0Z <= known a i && known a i <= known_days y a i} =
  known_def a i; known_def b i; known_days_def y a i; known_days_def y b i; known_water_def y a i; known_water_def y b i;
  if i = 13Z then () else begin same_at a b 15Z 27Z (14Z + i); exact_at_def a i; exact_at_def b i; month_length_def y i; leap_day_def y; one_known y a b (i + 1Z) end
[@@decreases 13Z - i]
let (one_correct @ total) (l : t list) (a : {a : t list | number_at a 0Z = 0Z && correct_answer l a}) (b : {b : t list | number_at b 0Z = 0Z && correct_answer l b}) : {u : unit | a === b} =
  correct_answer_def l a; correct_answer_def l b; one_months l a b 1Z; let y = number_at l 2Z in one_known y a b 1Z;
  let s (i : t) (stop : t) : {u : unit | same_from a b i stop === (stop <= i || (number_at a i = number_at b i && same_from a b (i + 1Z) stop))} = same_from_def a b i stop in
  (if known a 1Z = 0Z || (number_at l 1Z = 1Z && known a 1Z < 12Z) then ()
   else begin one_round (number_at a 27Z) (number_at a 28Z * 10_000_000_000Z) (number_at a 13Z) (number_at b 13Z) end);
  s 0Z 1Z; s 1Z 1Z; joined a b 0Z 1Z 13Z; s 13Z 15Z; s 14Z 15Z; s 15Z 15Z; joined a b 0Z 13Z 15Z; joined a b 0Z 15Z 27Z; s 27Z 29Z; s 28Z 29Z; s 29Z 29Z; joined a b 0Z 27Z 29Z; same_list a b

(* {1 Section 4} *)

let (one_index @ total) (w : t) (d : {d : t | gone d || 0Z <= d}) (m : {m : t | index_says w d m}) (k : {k : t | index_says w d k}) : {u : unit | m = k} =
  index_says_def w d m; index_says_def w d k; no_index_def w d; if no_index w d then () else if w < d then one_round (10_000Z * w) d m k else ()
let (one_class @ total) (decide : t) (w : t) (d : t) (m : t) (c : {c : t | class_says decide w d m c}) (k : {k : t | class_says decide w d m k}) : {u : unit | c = k} = class_says_def decide w d m c; class_says_def decide w d m k
let rec (one_indices @ total) (l : {l : t list | Index_laws.is_input l}) (a : t list) (b : t list) (i : {i : t | 1Z <= i && i <= 13Z && indices_say l a i && indices_say l b i}) : {u : unit | same_from a b (2Z * i - 1Z) 25Z} =
  indices_say_def l a i; indices_say_def l b i; same_from_def a b (2Z * i - 1Z) 25Z; same_from_def a b (2Z * i) 25Z;
  if i = 13Z then () else begin
    Index_laws.month_told l i; let w = supply l i in let d = need_of l i in let m = number_at a (2Z * i - 1Z) in one_index w d m (number_at b (2Z * i - 1Z)); one_class (number_at l 2Z) w d m (number_at a (2Z * i)) (number_at b (2Z * i));
    one_indices l a b (i + 1Z) end
[@@decreases 13Z - i]
let rec (one_season @ total) (a : t list) (b : {b : t list | same_from a b 1Z 25Z}) (i : {i : t | 1Z <= i && i <= 5Z}) : {u : unit | season_known a i = season_known b i && season_added a i = season_added b i && 0Z <= season_known a i} =
  season_known_def a i; season_known_def b i; season_added_def a i; season_added_def b i; if i = 5Z then () else begin same_at a b 1Z 25Z (2Z * i - 1Z); one_season a b (i + 1Z) end
[@@decreases 5Z - i]
let (one_adequacy @ total) (l : {l : t list | Index_laws.is_input l}) (a : {a : t list | number_at a 0Z = 0Z && adequacy_answer l a}) (b : {b : t list | number_at b 0Z = 0Z && adequacy_answer l b}) : {u : unit | a === b} =
  adequacy_answer_def l a; adequacy_answer_def l b; Index_laws.is_input_def l; one_indices l a b 1Z; one_season a b 1Z;
  let s (i : t) (stop : t) : {u : unit | same_from a b i stop === (stop <= i || (number_at a i = number_at b i && same_from a b (i + 1Z) stop))} = same_from_def a b i stop in
  season_says_def a (number_at a 25Z); season_says_def b (number_at b 25Z); (if season_known a 1Z = 0Z then () else one_round (season_added a 1Z) (season_known a 1Z) (number_at a 25Z) (number_at b 25Z));
  year_says_def l (number_at a 26Z); year_says_def l (number_at b 26Z); odd_def 0Z 1_000_000_000Z (number_at l 5Z);
  (if number_at l 3Z = 0Z then one_index (number_at l 4Z) (number_at l 5Z) (number_at a 26Z) (number_at b 26Z)
   else if gone (number_at l 5Z) || number_at l 6Z + 1_000_000_000_000_000_000Z * number_at l 7Z = 0Z then ()
   else begin let _ : {u : unit | 0Z <= number_at l 7Z * number_at l 5Z} = () in one_index (number_at l 6Z) (number_at l 7Z * number_at l 5Z * 10_000_000_000Z) (number_at a 26Z) (number_at b 26Z) end);
  s 0Z 1Z; s 1Z 1Z; joined a b 0Z 1Z 25Z; s 25Z 28Z; s 26Z 28Z; s 27Z 28Z; s 28Z 28Z; joined a b 0Z 25Z 28Z; same_list a b

(* {1 Sections 5 and 6} *)

let rec (asked_0 @ total) (l : t list) (k : t) (j : t) : {u : unit | 0Z <= asked_from l k j} = asked_from_def l k j; if number_at l 3Z <= j then () else asked_0 l k (j + 1Z)
[@@decreases if j < number_at l 3Z then number_at l 3Z - j else 0Z]
let (one_drought @ total) (l : t list) (k : t) (p : t) (a : {a : t list | drought_says l a k p}) (b : {b : t list | drought_says l b k p}) : {u : unit | same_from a b p (p + 5Z)} =
  drought_says_def l a k p; drought_says_def l b k p; asked_0 l k 0Z; let d = asked_from l k 0Z in
  let s (i : t) : {u : unit | same_from a b i (p + 5Z) === (p + 5Z <= i || (number_at a i = number_at b i && same_from a b (i + 1Z) (p + 5Z)))} = same_from_def a b i (p + 5Z) in
  s p; s (p + 1Z); s (p + 2Z); s (p + 3Z); s (p + 4Z); s (p + 5Z);
  if d = 0Z then () else begin
    one_round (100Z * years_from l 0Z) d (number_at a (p + 3Z)) (number_at b (p + 3Z));
    one_round (12Z * added_from l k 1Z 0Z + 6Z * added_from l k 2Z 0Z + 4Z * added_from l k 3Z 0Z + 3Z * added_from l k 4Z 0Z) (12Z * d) (number_at a (p + 4Z)) (number_at b (p + 4Z)) end

(* {1 Every line of numbers} *)

let (one_answer @ total) (l : {l : t list | is_question l && is_accepted l}) (a : {a : t list | answer_says l a}) (b : {b : t list | answer_says l b}) : {u : unit | a === b} =
  is_question_def l; is_accepted_def l; answer_says_def l a; answer_says_def l b; let section = number_at l 0Z in
  same_from_def a b 0Z 1Z; same_from_def a b 1Z 1Z;
  if section = 3Z then one_correct l a b
  else if section = 4Z then begin
    let last = last_reason section in last_reason_def section; none_holds_def l 41Z last; none_holds_def l 42Z last; none_holds_def l 43Z last; none_holds_def l 44Z last;
    wrong_def l 41Z; wrong_def l 42Z; wrong_def l 43Z; wrong_def l 44Z; Rule_spec.missing_def (); Index_laws.is_input_def l; one_adequacy l a b end
  else if section = 5Z then begin one_drought l 0Z 1Z a b; joined a b 0Z 1Z 6Z; same_list a b end
  else begin one_drought l 1Z 1Z a b; one_drought l 2Z 6Z a b; joined a b 0Z 1Z 6Z; joined a b 0Z 6Z 11Z; same_list a b end
(* And at most one reason fits. *)
let rec (none_at @ total) (l : t list) (from : t) (last : {n : t | none_holds l from n}) (k : {k : t | from <= k && k <= last}) : {u : unit | not (wrong l k)} =
  none_holds_def l from last; if k = from then () else none_at l (from + 1Z) last k
[@@decreases if from <= last then last + 1Z - from else 0Z]
let (one_reason @ total) (l : t list) (v : {v : t | is_refused l v}) (w : {w : t | is_refused l w}) : {u : unit | v = w} =
  is_refused_def l v; is_refused_def l w; let r = 10Z * number_at l 0Z + 1Z in if v < w then none_at l r (w - 1Z) v else if w < v then none_at l r (v - 1Z) w else ()
