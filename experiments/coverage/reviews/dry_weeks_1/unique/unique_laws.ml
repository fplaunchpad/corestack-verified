(* The second statement fixes the numbers of an answer: two lists of numbers that it takes for one line are the same. *)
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
let rec (longer @ total) (a : t list) (b : t list) (i : t) (stop : {s : t | i <= s && same_from a b i s && number_at a s = number_at b s}) : {u : unit | same_from a b i (stop + 1Z)} =
  same_from_def a b i stop; same_from_def a b i (stop + 1Z); same_from_def a b (stop + 1Z) (stop + 1Z); if i < stop then longer a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]

(* {1 Kinds 1 to 4} *)

let (one_mean @ total) (empty : t) (n : {n : t | 0Z <= n}) (s : t) (m : {m : t | mean_says empty n s m}) (k : {k : t | mean_says empty n s k}) : {u : unit | m = k} =
  mean_says_def empty n s m; mean_says_def empty n s k;
  if n = 0Z then () else if m < k then begin let _ : {u : unit | m * n + n <= k * n} = (let d = k - m in let _ : {u : unit | k * n = m * n + d * n && n <= d * n} = () in ()) in () end
  else if k < m then begin let _ : {u : unit | k * n + n <= m * n} = (let d = m - k in let _ : {u : unit | m * n = k * n + d * n && n <= d * n} = () in ()) in () end else ()
let rec (reach_0 @ total) (l : t list) (k : t) (w : t) : {u : unit | 0Z <= weeks_reaching l k w} = weeks_reaching_def l k w; if w <= 43Z then reach_0 l k (w + 1Z) else ()
[@@decreases if w <= 43Z then 44Z - w else 0Z]
let (one_class @ total) (l : t list) (a : t list) (b : t list) (k : {k : t | class_says l a k && class_says l b k}) :
    {u : unit | number_at a (2Z + k) = number_at b (2Z + k) && number_at a (6Z + k) = number_at b (6Z + k) && number_at a (10Z + k) = number_at b (10Z + k)} =
  class_says_def l a k; class_says_def l b k; let o = number_at l 1Z in reach_0 l k o; one_mean (number_at l 3Z) (weeks_reaching l k o) (labels_added l k o) (number_at a (10Z + k)) (number_at b (10Z + k))
let (one_weeks @ total) (l : t list) (a : {a : t list | number_at a 0Z = 0Z && weeks_answer l a}) (b : {b : t list | number_at b 0Z = 0Z && weeks_answer l b}) : {u : unit | a === b} =
  weeks_answer_def l a; weeks_answer_def l b; let s (i : t) : {u : unit | same_from a b i (amount a) === (amount a <= i || (number_at a i = number_at b i && same_from a b (i + 1Z) (amount a)))} = same_from_def a b i (amount a) in
  s 0Z; s 1Z; s 2Z;
  if amount a = 14Z then begin
    one_class l a b 0Z; one_class l a b 1Z; one_class l a b 2Z; one_class l a b 3Z; s 3Z; s 4Z; s 5Z; s 6Z; s 7Z; s 8Z; s 9Z; s 10Z; s 11Z; s 12Z; s 13Z; s 14Z end else ();
  same_list a b
let rec (votes_0 @ total) (l : t list) (c : t) (n : t) (k : t) (j : {j : t | 1Z <= j && j <= k && none_better l c n k}) : {u : unit | j = c || votes l j < n || (votes l j = n && j < c)} =
  none_better_def l c n k; if j = k then () else votes_0 l c n (k - 1Z) j
[@@decreases if 1Z <= k then k else 0Z]
let (one_index @ total) (l : t list) (a : {a : t list | number_at a 0Z = 0Z && index_answer l a}) (b : {b : t list | number_at b 0Z = 0Z && index_answer l b}) : {u : unit | a === b} =
  index_answer_def l a; index_answer_def l b; let last = if number_at l 1Z = 3Z then 8Z else 3Z in
  let c = number_at a 1Z in let d = number_at b 1Z in
  (if no_votes l last then () else begin votes_0 l c (number_at a 2Z) last d; votes_0 l d (number_at b 2Z) last c end);
  same_from_def a b 0Z 3Z; same_from_def a b 1Z 3Z; same_from_def a b 2Z 3Z; same_from_def a b 3Z 3Z; same_list a b
let (one_mark @ total) (l : t list) (a : {a : t list | number_at a 0Z = 0Z && marks_answer l a}) (b : {b : t list | number_at b 0Z = 0Z && marks_answer l b}) : {u : unit | a === b} =
  marks_answer_def l a; marks_answer_def l b; same_from_def a b 0Z 2Z; same_from_def a b 1Z 2Z; same_from_def a b 2Z 2Z; same_list a b
let (one_area @ total) (l : t list) (a : {a : t list | number_at a 0Z = 0Z && area_answer l a}) (b : {b : t list | number_at b 0Z = 0Z && area_answer l b}) : {u : unit | a === b} =
  area_answer_def l a; area_answer_def l b; same_from_def a b 0Z 2Z; same_from_def a b 1Z 2Z; same_from_def a b 2Z 2Z; same_list a b

(* {1 Kind 5} *)

let[@def] is_good (x : traits) : bool =
  within 1Z x.t_class 3Z && within 0Z x.t_dry 1Z && within 0Z x.t_scanty 1Z && within 0Z x.t_low 1Z && 1Z <= x.t_dry + x.t_scanty + x.t_low
  && within 0Z x.t_vci 2Z && within 0Z x.t_mai 2Z && within 0Z x.t_sown 2Z
(* The place in the order as one number. *)
let[@def] rank (x : traits) (m : t) : t =
  (((-4Z * m - x.t_class) * 10Z + trigger_turn x) * 4Z + level_turn x.t_vci) * 16Z + 4Z * level_turn x.t_mai + level_turn x.t_sown
let (rank_is @ total) (x : {x : traits | is_good x}) (m : t) (y : {y : traits | is_good y}) (n : t) :
    {u : unit | goes_first x m y n === (rank x m < rank y n) && (rank x m <> rank y n || (x === y && m = n))} =
  is_good_def x; is_good_def y; rank_def x m; rank_def y n; goes_first_def x m y n; trigger_turn_def x; trigger_turn_def y;
  level_turn_def x.t_vci; level_turn_def x.t_mai; level_turn_def x.t_sown; level_turn_def y.t_vci; level_turn_def y.t_mai; level_turn_def y.t_sown

let rec (flag_at @ total) (l : t list) (s : t) (w : {w : t | s <= w && w <= 40Z && not (some_odd_flag l s)}) : {u : unit | within 0Z (of_window l w 0Z) 1Z && within 0Z (of_window l w 1Z) 1Z} =
  some_odd_flag_def l s; if w = s then () else flag_at l (s + 1Z) w
[@@decreases if s <= 40Z then 41Z - s else 0Z]
let[@def] flags_fine (l : t list) : bool = not (some_odd_flag l 19Z)
let (window_good @ total) (l : {l : t list | flags_fine l}) (second : bool) (w : {w : t | belongs l second w}) : {u : unit | is_good (traits_of_window l w)} =
  flags_fine_def l; belongs_def l second w; is_counted_def l w; flag_at l 19Z w; traits_of_window_def l w; is_good_def (traits_of_window l w); grade_def l w; green_def l w; moist_def l w; sowing_def l; rain_is_low_def l w
let (alike_same @ total) (x : traits) (y : traits) : {u : unit | alike x y === (x === y)} = alike_def x y
(* A window that has the traits. *)
let rec (window_with @ total) (l : t list) (second : bool) (x : traits) (s : {s : t | 1Z <= windows_with l second x s}) : {w : t | s <= w && w <= 40Z && belongs l second w && x === traits_of_window l w} =
  windows_with_def l second x s; alike_same x (traits_of_window l s);
  if belongs l second s && alike x (traits_of_window l s) then s else if s <= 40Z then window_with l second x (s + 1Z) else s
[@@decreases if s <= 40Z then 41Z - s else 0Z]

let[@def] trait (a : t list) (p : t) (j : t) : traits = traits_at a (entry p j)
let[@def] place_in (l : t list) (second : bool) (a : t list) (p : t) (j : t) : t = rank (trait a p j) (windows_with l second (trait a p j) 19Z)
type list_of = { l : t list; second : bool; p : t; given : t }
let[@def] fits (q : list_of) (a : t list) : bool = flags_fine q.l && 0Z <= q.p && causes_say q.l a q.second q.p q.given 0Z && none_left_out q.l a q.second q.p q.given 19Z

let rec (say_from @ total) (l : t list) (a : t list) (second : bool) (p : t) (given : t) (i : {i : t | causes_say l a second p given i}) (j : {j : t | i <= j && j <= given}) : {u : unit | causes_say l a second p given j} =
  causes_say_def l a second p given i; if i = j then () else say_from l a second p given (i + 1Z) j
[@@decreases if i < given then given - i else 0Z]
(* Cause [j] is that of a window, and its last number is how many have it. *)
let (cause_at @ total) (q : list_of) (a : {a : t list | fits q a}) (j : {j : t | 0Z <= j && j < q.given}) :
    {u : unit | is_good (trait a q.p j) && 1Z <= windows_with q.l q.second (trait a q.p j) 19Z && number_at a (entry q.p j + 7Z) = windows_with q.l q.second (trait a q.p j) 19Z} =
  fits_def q a; say_from q.l a q.second q.p q.given 0Z j; causes_say_def q.l a q.second q.p q.given j; trait_def a q.p j;
  let w = window_with q.l q.second (trait a q.p j) 19Z in window_good q.l q.second w
let rec (growing @ total) (q : list_of) (a : {a : t list | fits q a}) (i : {i : t | 0Z <= i}) (j : {j : t | i <= j && j < q.given}) :
    {u : unit | if i = j then true else place_in q.l q.second a q.p i < place_in q.l q.second a q.p j} =
  if i = j then () else begin
    fits_def q a; say_from q.l a q.second q.p q.given 0Z i; causes_say_def q.l a q.second q.p q.given i; cause_at q a i; cause_at q a (i + 1Z);
    trait_def a q.p i; trait_def a q.p (i + 1Z); place_in_def q.l q.second a q.p i; place_in_def q.l q.second a q.p (i + 1Z);
    rank_is (trait a q.p i) (windows_with q.l q.second (trait a q.p i) 19Z) (trait a q.p (i + 1Z)) (windows_with q.l q.second (trait a q.p (i + 1Z)) 19Z);
    growing q a (i + 1Z) j end
[@@decreases j - i]
let rec (given_at @ total) (a : t list) (p : t) (given : t) (x : traits) (j : {j : t | is_given a p given x j}) : {i : t | j <= i && i < given && x === trait a p i} =
  ghost_ (is_given_def a p given x j; trait_def a p j; alike_same x (traits_at a (entry p j)));
  if alike x (traits_at a (entry p j)) then j else given_at a p given x (j + 1Z)
[@@decreases if j < given then given - j else 0Z]
let rec (left_from @ total) (l : t list) (a : t list) (second : bool) (p : t) (given : t) (s : {s : t | none_left_out l a second p given s}) (w : {w : t | s <= w && w <= 40Z}) : {u : unit | none_left_out l a second p given w} =
  none_left_out_def l a second p given s; if s = w then () else left_from l a second p given (s + 1Z) w
[@@decreases if s <= 40Z then 41Z - s else 0Z]

(* Cause [j] of [a] does not stand before cause [j] of [b], when the lists are the same in front of it. *)
let (not_before @ total) (q : list_of) (a : {a : t list | fits q a}) (b : {b : t list | fits q b}) (j : {j : t | 0Z <= j && j < q.given && same_from a b 0Z (entry q.p j)}) :
    {u : unit | place_in q.l q.second b q.p j <= place_in q.l q.second a q.p j} =
  let l = q.l in let second = q.second in let p = q.p in let given = q.given in
  let x = trait a p j in let m = windows_with l second x 19Z in
  cause_at q a j; place_in_def l second a p j; place_in_def l second b p j;
  let w = window_with l second x 19Z in
  fits_def q b; left_from l b second p given 19Z w; none_left_out_def l b second p given w;
  if is_given b p given x 0Z then begin
    let i = given_at b p given x 0Z in place_in_def l second b p i;
    if j <= i then growing q b j i
    else begin
      growing q a i j; place_in_def l second a p i;
      let e = entry p i in entry_def p i; entry_def p j;
      let s (k : {k : t | 0Z <= k && k <= 6Z}) : {u : unit | number_at a (e + k) = number_at b (e + k)} = same_at a b 0Z (entry p j) (e + k) in
      s 0Z; s 1Z; s 2Z; s 3Z; s 4Z; s 5Z; s 6Z; trait_def a p i; trait_def b p i; traits_at_def a e; traits_at_def b e
    end
  end else begin
    let i = given - 1Z in cause_at q b i; trait_def b p i; place_in_def l second b p i; rank_is (trait b p i) (windows_with l second (trait b p i) 19Z) x m; growing q b j i
  end
let rec (same_back @ total) (a : t list) (b : t list) (i : t) (stop : {s : t | same_from a b i s}) : {u : unit | same_from b a i stop} =
  same_from_def a b i stop; same_from_def b a i stop; if i < stop then same_back a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (same_causes @ total) (q : list_of) (a : {a : t list | fits q a}) (b : {b : t list | fits q b}) (j : {j : t | 0Z <= j && j <= q.given && same_from a b 0Z (entry q.p j)}) :
    {u : unit | same_from a b 0Z (entry q.p q.given)} =
  if j = q.given then () else begin
    let p = q.p in let l = q.l in let second = q.second in
    not_before q a b j; same_back a b 0Z (entry p j); not_before q b a j; cause_at q a j; cause_at q b j;
    place_in_def l second a p j; place_in_def l second b p j; rank_is (trait a p j) (windows_with l second (trait a p j) 19Z) (trait b p j) (windows_with l second (trait b p j) 19Z);
    let e = entry p j in entry_def p j; entry_def p (j + 1Z); trait_def a p j; trait_def b p j; traits_at_def a e; traits_at_def b e; fits_def q a;
    longer a b 0Z e; longer a b 0Z (e + 1Z); longer a b 0Z (e + 2Z); longer a b 0Z (e + 3Z); longer a b 0Z (e + 4Z); longer a b 0Z (e + 5Z); longer a b 0Z (e + 6Z); longer a b 0Z (e + 7Z);
    same_causes q a b (j + 1Z) end
[@@decreases q.given - j]
let (same_lists @ total) (l : {l : t list | flags_fine l}) (a : t list) (b : t list) (second : bool) (p : {p : t | 0Z <= p && same_from a b 0Z p && list_says l a second p && list_says l b second p}) :
    {u : unit | number_at a (p + 2Z) = number_at b (p + 2Z) && 0Z <= number_at a (p + 2Z) && same_from a b 0Z (entry p (number_at a (p + 2Z)))} =
  list_says_def l a second p; list_says_def l b second p; longer a b 0Z p; longer a b 0Z (p + 1Z); longer a b 0Z (p + 2Z); entry_def p 0Z;
  let q = { l; second; p; given = number_at a (p + 2Z) } in fits_def q a; fits_def q b; same_causes q a b 0Z
let rec (same_labels @ total) (l : t list) (a : t list) (b : t list) (w : {w : t | 19Z <= w && w <= 44Z && labels_say l a w && labels_say l b w && same_from a b 0Z (w - 16Z)}) : {u : unit | same_from a b 0Z 28Z} =
  labels_say_def l a w; labels_say_def l b w; if w = 44Z then () else begin label_says_def l w (number_at a (w - 16Z)); label_says_def l w (number_at b (w - 16Z)); longer a b 0Z (w - 16Z); same_labels l a b (w + 1Z) end
[@@decreases 44Z - w]
let (one_season @ total) (l : {l : t list | flags_fine l}) (a : {a : t list | number_at a 0Z = 0Z && season_answer l a}) (b : {b : t list | number_at b 0Z = 0Z && season_answer l b}) : {u : unit | a === b} =
  season_answer_def l a; season_answer_def l b; same_from_def a b 0Z 0Z; longer a b 0Z 0Z;
  if amount a = 1Z && (number_at l 1Z < 0Z || number_at l 2Z = 0Z) then same_list a b
  else begin
    longer a b 0Z 1Z; longer a b 0Z 2Z;
    if number_at a 1Z < number_at l 5Z then same_list a b
    else begin
      same_labels l a b 19Z; same_lists l a b false 28Z; let p = entry 28Z (number_at a 30Z) in entry_def 28Z (number_at a 30Z);
      same_lists l a b true p; same_list a b end end

(* {1 Every line of numbers} *)

let (one_answer @ total) (l : {l : t list | is_question l && is_accepted l && number_at l 0Z <> 6Z}) (a : {a : t list | answer_says l a}) (b : {b : t list | answer_says l b}) : {u : unit | a === b} =
  is_question_def l; is_accepted_def l; answer_says_def l a; answer_says_def l b; let kind = number_at l 0Z in
  if kind = 1Z then one_weeks l a b else if kind = 2Z then one_index l a b else if kind = 3Z then one_mark l a b else if kind = 4Z then one_area l a b
  else begin
    last_reason_def 5Z; none_holds_def l 50Z 55Z; none_holds_def l 51Z 55Z; none_holds_def l 52Z 55Z; wrong_def l 52Z; flags_fine_def l; one_season l a b end
(* And at most one reason fits. *)
let rec (none_at @ total) (l : t list) (from : t) (last : {n : t | none_holds l from n}) (k : {k : t | from <= k && k <= last}) : {u : unit | not (wrong l k)} =
  none_holds_def l from last; if k = from then () else none_at l (from + 1Z) last k
[@@decreases if from <= last then last + 1Z - from else 0Z]
let (one_reason @ total) (l : t list) (v : {v : t | is_refused l v}) (w : {w : t | is_refused l w}) : {u : unit | v = w} =
  is_refused_def l v; is_refused_def l w; let r = 10Z * number_at l 0Z in if v < w then none_at l r (w - 1Z) v else if w < v then none_at l r (v - 1Z) w else ()
