(* What the corrections do to every history (section 6 of the rule), for the kinds of the years. *)
open Years_spec
open Corrected
open Lists

(* {1 Step 2} *)

let[@def transparent] among (s : six) (k : int) = k = s.k1 || k = s.k2 || k = s.k3 || k = s.k4 || k = s.k5 || k = s.k6

(* Every kind of [u] is one of [s], and the two have 0 in the same years. *)
let[@def] from_these (s : six) (u : six) =
  among s u.k1 && among s u.k2 && among s u.k3 && among s u.k4 && among s u.k5 && among s u.k6
  && (s.k1 = 0) = (u.k1 = 0) && (s.k2 = 0) = (u.k2 = 0) && (s.k3 = 0) = (u.k3 = 0)
  && (s.k4 = 0) = (u.k4 = 0) && (s.k5 = 0) = (u.k5 = 0) && (s.k6 = 0) = (u.k6 = 0)

let (two_from @ total) (r : rule) (s : six) : {u : unit | from_these s (if_two r s)} =
  if_two_def r s; from_these_def s (if_two r s); from_these_def s s;
  let m (t : {t : int | 2 <= t && t <= 4}) : {u : unit | not (only_two r.table s t) || from_these s (majority r s t)} =
    let a = at s (t - 1) in let b = at s t in
    Rounds.may_means r.table a b; Rounds.may_means r.table b a;
    majority_def r s t; every_other_def s a b; every_other_def s b a; from_these_def s (majority r s t) in
  m 2; m 3; m 4

let (trans @ total) (s : six) (u : six) (v : six) : {x : unit | not (from_these s u && from_these u v) || from_these s v} =
  from_these_def s u; from_these_def u v; from_these_def s v

let (round_from @ total) (r : rule) (s : six) : {u : unit | from_these s (round r s)} =
  let t = r.table in
  let ok (a : int) (b : int) : {u : unit | not (may t a b) || (a <> b && a <> 0 && b <> 0)} = Rounds.may_means t a b in
  ok s.k1 s.k2; ok s.k2 s.k3; ok s.k3 s.k4; ok s.k4 s.k5; ok s.k1 s.k3; ok s.k2 s.k4; ok s.k3 s.k5;
  round_def r s; with_pair_def r s; with_long_run_def s 2 5; with_long_run_def s 2 4; with_long_run_def s 3 5; each_single_def t s;
  from_these_def s (round r s); from_these_def s s;
  let a = fill s 5 5 (at s 4) in let b = fill s 2 2 (at s 1) in
  two_from r s; two_from r a; two_from r b; from_these_def s a; from_these_def s b; trans s a (if_two r a); trans s b (if_two r b)

let rec (rounds_from @ total) (r : rule) (s : six) : {u : unit | from_these s (Rounds.rounds r s)} =
  let next = round r s in
  Rounds.rounds_def r s; Rounds.fewer r s; Rounds.changes_def s; Rounds.changes_def next; round_from r s;
  if Rounds.equal next s then () else begin rounds_from r next; trans s next (Rounds.rounds r next) end
[@@decreases Rounds.changes s]

(* With [again] the rounds end where another one changes nothing. *)
let rec (rounds_end @ total) (r : rule) (s : six) : {u : unit | round r (Rounds.rounds r s) === Rounds.rounds r s} =
  let next = round r s in
  Rounds.rounds_def r s; Rounds.fewer r s; Rounds.changes_def s; Rounds.changes_def next;
  if Rounds.equal next s then () else rounds_end r next
[@@decreases Rounds.changes s]

let (first_from @ total) (r : rule) (y : int list) : {u : unit | from_these (six_of y) (first_six r y)} =
  first_six_def r y; round_from r (six_of y); rounds_from r (six_of y)

(* {1 All years} *)

(* A year that has the kind which year [t] has in the end. *)
let rec (origin @ total) (r : rule) (y : {l : int list | 6 <= size l && size l <= 40}) (t : {t : int | 1 <= t && t <= size y}) :
    {u : int | 1 <= u && u <= size y && raw_kind y u = corrected r y t} =
  let n = size y in let raw = raw_kind y in let first = first_six r y in
  let s = six_of y in let k = corrected r y t in
  corrected_def r y t; later_kind_def r.table raw first n t; six_of_def y; first_from r y; from_these_def s first;
  raw_kind_def y 1; raw_kind_def y 2; raw_kind_def y 3; raw_kind_def y 4; raw_kind_def y 5; raw_kind_def y 6;
  if t <= 5 || n <= 6 then
    (if k = s.k1 then 1 else if k = s.k2 then 2 else if k = s.k3 then 3 else if k = s.k4 then 4 else if k = s.k5 then 5 else 6)
  else if k = raw t then t
  else begin corrected_def r y (t - 1); origin r y (t - 1) end
[@@decreases let t : int = t in t]

(* No data stays no data, and no year gets it. *)
let rec (zero @ total) (r : rule) (y : {l : int list | 6 <= size l && size l <= 40}) (t : {t : int | 1 <= t && t <= size y}) :
    {u : unit | (corrected r y t = 0) = (raw_kind y t = 0)} =
  let n = size y in let raw = raw_kind y in let first = first_six r y in
  let s = six_of y in
  corrected_def r y t; later_kind_def r.table raw first n t; six_of_def y; first_from r y; from_these_def s first;
  raw_kind_def y t; Rounds.may_means r.table (corrected r y (t - 1)) (raw t);
  if t <= 5 || n <= 6 then () else begin corrected_def r y (t - 1); zero r y (t - 1) end
[@@decreases let t : int = t in t]

(* {1 One change for good}  The years up to [m] have the kind [a], and all later ones [b]. *)

let[@def] split_at (m : int) (a : int) (b : int) (t : int) = if t <= m then a else b

let (six_split @ total) (r : rule) (m : int) (a : int) (b : int)
    (s : {s : six | s.k1 = split_at m a b 1 && s.k2 = split_at m a b 2 && s.k3 = split_at m a b 3 && s.k4 = split_at m a b 4 && s.k5 = split_at m a b 5 && s.k6 = split_at m a b 6}) :
    {u : unit | round r s === s && Rounds.rounds r s === s} =
  split_at_def m a b 1; split_at_def m a b 2; split_at_def m a b 3; split_at_def m a b 4; split_at_def m a b 5; split_at_def m a b 6;
  Rounds.may_means r.table a a; Rounds.may_means r.table b b;
  round_def r s; with_pair_def r s; Rounds.rounds_def r s

let rec (one_change @ total) (r : rule) (y : {l : int list | 6 <= size l && size l <= 40}) (m : int) (a : int) (b : int)
    (is : ((t : {t : int | 1 <= t && t <= size y}) -> {u : unit | raw_kind y t = split_at m a b t}) @ total)
    (t : {t : int | 1 <= t && t <= size y}) : {u : unit | corrected r y t = raw_kind y t} =
  let n = size y in let raw = raw_kind y in
  corrected_def r y t; later_kind_def r.table raw (first_six r y) n t;
  if t <= 5 || n <= 6 then begin
    is 1; is 2; is 3; is 4; is 5; is 6; six_of_def y; first_six_def r y;
    raw_kind_def y 1; raw_kind_def y 2; raw_kind_def y 3; raw_kind_def y 4; raw_kind_def y 5; raw_kind_def y 6;
    six_split r m a b (six_of y)
  end
  else if t = n then ()
  else begin
    corrected_def r y (t - 1); one_change r y m a b (fun t -> is t) (t - 1); is (t - 1); is t; is (t + 1);
    split_at_def m a b (t - 1); split_at_def m a b t; split_at_def m a b (t + 1)
  end
[@@decreases let t : int = t in t]

(* {1 Step 3 done twice}  The second time, the kinds that the first time left are the raw ones. *)

let[@def] done_kind : rule @ immutable total -> (int list @ immutable total -> (int -> int) @ total) @ total = fun r y t -> corrected r y t

let rec (step_3_twice @ total) (r : rule) (y : {l : int list | 6 <= size l && size l <= 40}) (t : {t : int | 1 <= t && t <= size y}) :
    {u : unit | later_kind r.table ((done_kind r) y) (first_six r y) (size y) t = corrected r y t} =
  let n = size y in
  later_kind_def r.table ((done_kind r) y) (first_six r y) n t; later_kind_def r.table (raw_kind y) (first_six r y) n t; later_kind_def r.table (raw_kind y) (first_six r y) n (t + 1);
  corrected_def r y t; corrected_def r y (t + 1); corrected_def r y (t - 1); done_kind_def r y t; done_kind_def r y (t + 1);
  if t <= 5 || n <= 6 || t = n then () else step_3_twice r y (t - 1)
[@@decreases let t : int = t in t]

(* {1 One more year} *)

let[@def] rec with_year (l : int list) (v : int) : int list = match l with [] -> [v] | x :: later -> x :: with_year later v

let rec (more @ total) (l : {l : int list | size l <= 39}) (v : int) (t : {t : int | t <= size l}) :
    {u : unit | size (with_year l v) = size l + 1 && year (with_year l v) t = year l t} =
  with_year_def l v; size_def l; size_def (with_year l v); year_def l t; year_def (with_year l v) t; size_range l;
  match l with
  | [] -> size_def []; year_def [] (t - 1)
  | _ :: later -> size_range later; if 0 < t then more later v (t - 1) else begin more later v 0; outside l t; outside (with_year l v) t end

let rec (full @ total) (l : {l : int list | 40 <= size l}) (v : int) : {u : unit | size (with_year l v) = 41} =
  with_year_def l v; size_def l; size_def (with_year l v);
  match l with [] -> () | _ :: later -> size_range later; size_range (with_year later v); if 40 <= size later then full later v else more later v 0

let rec (kinds_stay @ total) (r : rule) (y : {l : int list | 6 <= size l && size l <= 39}) (v : int) (t : {t : int | 1 <= t && t < size y}) :
    {u : unit | corrected r (with_year y v) t = corrected r y t} =
  let n = size y in let z = with_year y v in
  let same (t : {t : int | 1 <= t && t <= size y}) : {u : unit | size z = size y + 1 && raw_kind z t = raw_kind y t && year z t = year y t} =
    more y v t; raw_kind_def y t; raw_kind_def z t in
  same 1; same 2; same 3; same 4; same 5; same 6; six_of_def y; six_of_def z; first_six_def r y; first_six_def r z;
  corrected_def r y t; corrected_def r z t;
  later_kind_def r.table (raw_kind y) (first_six r y) n t; later_kind_def r.table (raw_kind z) (first_six r z) (n + 1) t;
  if t <= 5 then () else begin
    same t; same (t + 1); corrected_def r y (t - 1); corrected_def r z (t - 1); kinds_stay r y v (t - 1)
  end
[@@decreases let t : int = t in t]

(* The classes stay too, whatever the crop class of the new year is. *)
let rec (classes_stay @ total) (r : rule) (h : {h : history | 6 <= size h.y && size h.y <= 39 && size h.crop = size h.y}) (v : int) (w : int)
    (g : {g : history | g.y === with_year h.y v && g.crop === with_year h.crop w}) (t : {t : int | 1 <= t && t < size h.y}) :
    {u : unit | class_at r g t = class_at r h t} =
  class_at_def r g t; class_at_def r h t; kinds_stay r h.y v t; more h.y v t; more h.y v (t - 1); more h.crop w t;
  if t <= 5 then () else classes_stay r h v w g (t - 1)
[@@decreases let t : int = t in t]
