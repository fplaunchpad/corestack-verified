(* The second statement fixes the numbers of an answer: two lists of numbers that it takes for one accepted line are the same, and at most one
   reason of refusal fits a line. *)
open Bigint
open Land_spec
open Plain
open Plain_answers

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
let rec (longer @ total) (a : t list) (b : t list) (i : t) (stop : {s : t | i <= s && same_from a b i s && number_at a s = number_at b s}) : {u : unit | same_from a b i (stop + 1Z)} =
  same_from_def a b i stop; same_from_def a b i (stop + 1Z); same_from_def a b (stop + 1Z) (stop + 1Z); if i < stop then longer a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]
(* In front of place [i] the lists are the same. *)
let[@def transparent] alike (a : t list) (b : t list) (i : t) : bool = 0Z <= i && same_from a b 0Z i
let (nothing @ total) (a : t list) (b : t list) : {u : unit | same_from a b 0Z 0Z} = same_from_def a b 0Z 0Z

(* {1 Section 2} *)

let rec (one_kinds @ total) (l : t list) (a : {a : t list | amount a = 1Z + points_count l}) (b : {b : t list | amount b = amount a}) (i : {i : t | 1Z <= i && i <= points_count l + 1Z && kinds_are l a i && kinds_are l b i && alike a b i}) :
    {u : unit | a === b} =
  kinds_are_def l a i; kinds_are_def l b i;
  if i <= points_count l then begin kind_is_def l (point_at l i) (number_at a i); kind_is_def l (point_at l i) (number_at b i); longer a b 0Z i; one_kinds l a b (i + 1Z) end else same_list a b
[@@decreases let n = points_count l in if i <= n then n + 1Z - i else 0Z]

(* {1 Section 3} *)

let rec (one_marks @ total) (l : t list) (a : t list) (b : t list) (k : {k : t | 1Z <= k && k <= number_at l 3Z + 1Z && marks_are l a k && marks_are l b k && alike a b k}) : {u : unit | alike a b (number_at l 3Z + 1Z)} =
  marks_are_def l a k; marks_are_def l b k; if k <= number_at l 3Z then begin longer a b 0Z k; one_marks l a b (k + 1Z) end else ()
[@@decreases let n = number_at l 3Z in if k <= n then n + 1Z - k else 0Z]

(* {1 Section 5} *)

let rec (none_before @ total) (l : t list) (farm : t) (y : t) (k : t) (from : {f : t | no_stronger l farm y k f}) (j : {j : t | from <= j && j <= number_at l 3Z && is_of l farm y j}) : {u : unit | not (stronger l y j k)} =
  no_stronger_def l farm y k from; if from < j then none_before l farm y k (from + 1Z) j else ()
[@@decreases j - from]
let (one_line @ total) (l : t list) (a : t list) (b : t list) (farm : t) (y : t) (i : {i : t | line_is l a farm y i && line_is l b farm y i && alike a b i}) : {u : unit | alike a b (i + 13Z)} =
  line_is_def l a farm y i; line_is_def l b farm y i; let j = number_at a (i + 2Z) in let k = number_at b (i + 2Z) in
  none_before l farm y k 1Z j; none_before l farm y j 1Z k; stronger_def l y j k; stronger_def l y k j;
  is_day_def l (item l j 2Z) (number_at a (i + 9Z)); is_day_def l (item l k 2Z) (number_at b (i + 9Z)); is_day_def l (item l j 3Z) (number_at a (i + 10Z)); is_day_def l (item l k 3Z) (number_at b (i + 10Z));
  longer a b 0Z i; longer a b 0Z (i + 1Z); longer a b 0Z (i + 2Z); longer a b 0Z (i + 3Z); longer a b 0Z (i + 4Z); longer a b 0Z (i + 5Z); longer a b 0Z (i + 6Z);
  longer a b 0Z (i + 7Z); longer a b 0Z (i + 8Z); longer a b 0Z (i + 9Z); longer a b 0Z (i + 10Z); longer a b 0Z (i + 11Z); longer a b 0Z (i + 12Z)
let rec (one_lines @ total) (l : t list) (a : t list) (b : t list) (farm : t) (y : t) (i : {i : t | lines_are l a farm y i && lines_are l b farm y i && alike a b i}) : {u : unit | a === b} =
  lines_are_def l a farm y i; lines_are_def l b farm y i;
  if 1_000_000_000Z < farm then same_list a b
  else if 2099Z < y then one_lines l a b (farm + 1Z) 1899Z i
  else if 1Z <= count_of l farm y 1Z then begin one_line l a b farm y i; one_lines l a b farm (y + 1Z) (i + 13Z) end else one_lines l a b farm (y + 1Z) i
[@@decreases (if farm <= 1_000_000_000Z then 1_000_000_001Z - farm else 0Z), (if y <= 2099Z then 2100Z - y else 0Z)]

(* {1 Section 6} *)

let rec (later_january @ total) (y : t) (z : {z : t | y <= z}) : {u : unit | january y <= january z} = if y < z then begin january_def y; january_def (y + 1Z); later_january (y + 1Z) z end else ()
[@@decreases z - y]
let (one_cover @ total) (day : t) (y : {y : t | january y <= day && day < january (y + 1Z)}) (z : {z : t | january z <= day && day < january (z + 1Z)}) : {u : unit | y = z} =
  if y < z then later_january (y + 1Z) z else if z < y then later_january (z + 1Z) y else ()
let rec (one_windows @ total) (first : t) (a : t list) (b : t list) (n : t) (w : {w : t | 0Z <= w && w <= n && windows_are first a n w && windows_are first b n w && alike a b (2Z + 3Z * w)}) : {u : unit | alike a b (2Z + 3Z * n)} =
  windows_are_def first a n w; windows_are_def first b n w; let p = 2Z + 3Z * w in
  if w < n then begin one_cover (first + 364Z * w) (number_at a (p + 2Z)) (number_at b (p + 2Z)); longer a b 0Z p; longer a b 0Z (p + 1Z); longer a b 0Z (p + 2Z); one_windows first a b n (w + 1Z) end else ()
[@@decreases if w < n then n - w else 0Z]
let rec (one_dates @ total) (first : t) (a : t list) (b : t list) (p : {p : t | 0Z <= p}) (n : t) (j : {j : t | 0Z <= j && j <= n && dates_are first a p n j && dates_are first b p n j && alike a b (p + j)}) : {u : unit | alike a b (p + n)} =
  dates_are_def first a p n j; dates_are_def first b p n j; if j < n then begin longer a b 0Z (p + j); one_dates first a b p n (j + 1Z) end else ()
[@@decreases if j < n then n - j else 0Z]
let (one_series @ total) (first : t) (last : t) (a : {a : t list | series_is first last a}) (b : {b : t list | series_is first last b && alike a b 1Z}) : {u : unit | a === b} =
  series_is_def first last a; series_is_def first last b; let n = number_at a 1Z in longer a b 0Z 1Z; one_windows first a b n 0Z; longer a b 0Z (2Z + 3Z * n);
  one_dates first a b (3Z + 3Z * n) (if n = 0Z then 0Z else 26Z * n + 1Z) 0Z; same_list a b

(* {1 Every line of numbers} *)

(* None of the reasons holds. *)
let rec (none_at @ total) (l : t list) (from : t) (last : {n : t | none_holds l from n}) (k : {k : t | from <= k && k <= last}) : {u : unit | not (wrong l k)} =
  none_holds_def l from last; if k = from then () else none_at l (from + 1Z) last k
[@@decreases if from <= last then last + 1Z - from else 0Z]
let (one_answer @ total) (l : {l : t list | is_question l && is_accepted l}) (a : {a : t list | answer_says l a}) (b : {b : t list | answer_says l b}) : {u : unit | a === b} =
  is_question_def l; answer_says_def l a; answer_says_def l b; let section = number_at l 0Z in nothing a b; longer a b 0Z 0Z;
  if section = 2Z then one_kinds l a b 1Z
  else if section = 3Z then begin let n = number_at l 3Z in one_marks l a b 1Z; longer a b 0Z (n + 1Z); longer a b 0Z (n + 2Z); same_list a b end
  else if section = 4Z then begin
    let start = number_at l 1Z in let stop = number_at l 2Z in longer a b 0Z 1Z;
    if stop <= start then same_list a b
    else begin Year_laws.one_year start stop (number_at l 3Z) (number_at a 2Z) (number_at b 2Z); longer a b 0Z 2Z; longer a b 0Z 3Z; same_list a b end end
  else if section = 5Z then one_lines l a b 1Z 1899Z 1Z
  else one_series (number_at l 1Z) (number_at l 2Z) a b
(* And at most one reason fits. *)
let (one_reason @ total) (l : t list) (v : {v : t | is_refused l v}) (w : {w : t | is_refused l w}) : {u : unit | v = w} =
  is_refused_def l v; is_refused_def l w; let r = 10Z * number_at l 0Z + 1Z in if v < w then none_at l r (w - 1Z) v else if w < v then none_at l r (v - 1Z) w else ()
(* A line with a reason is not an accepted one. *)
let (not_both @ total) (l : t list) (v : {v : t | is_refused l v}) : {u : unit | not (is_accepted l)} =
  is_refused_def l v; is_accepted_def l; if is_accepted l then none_at l (10Z * number_at l 0Z + 1Z) (last_reason (number_at l 0Z)) v else ()

(* The reason that is given is the smallest that holds. *)
let rec (not_before @ total) (l : t list) (from : t) (last : {last : t | none_holds l from last}) (w : {w : t | from <= w && wrong l w}) : {u : unit | last < w} =
  none_holds_def l from last; if last < from then () else if w = from then () else not_before l (from + 1Z) last w
[@@decreases if from <= last then last + 1Z - from else 0Z]
let (smallest @ total) (l : t list) (why : {w : t | is_refused l w}) (other : {w : t | 10Z * number_at l 0Z + 1Z <= w && wrong l w}) : {u : unit | why <= other} =
  is_refused_def l why; not_before l (10Z * number_at l 0Z + 1Z) (why - 1Z) other
