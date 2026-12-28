(* How rain, fire, wind and drought stress a forest: one pixel with its years. Definition only, in the order of
   experiments/coverage/hazards/rule.md. The two short rules are in small_spec.ml, and the areas in areas_spec.ml. *)

(* Stands for a missing value. *)
let gone : {v : int | v = -1_000_000_000_000} = -1_000_000_000_000
let (gone_is @ total) () : {u : unit | gone = -1_000_000_000_000} = ()

(* The value of year [t], counted from 1. A year that is not in the list has none. *)
let[@def] rec year (l : int list) (t : int) = match l with [] -> gone | v :: later -> if t = 1 then v else year later (t - 1)

(* R (a, b): the nearest whole number to a / b, a half up. *)
let[@def] near (a : int) (b : int) = if 0 < b && b <= 2_000_000_000_000_000_000 then Rounding.divide Rounding.Nearest a b else 0

(* {1 A pixel} *)

(* [last] is the argument "end" of the rule, a word of OCaml. The three lists have [years], [n_tree] and [n_green] values. *)
type pixel = {
  way : int; edge : int; spread : int; start : int; stop : int; last : int; reach : int; fill : int; latest : int; always : int; least : int;
  years : int; index : int list; n_tree : int; tree : int list; n_green : int; green : int list }

(* {2 What is refused}  Each reason has a number. The first that holds is given, and 0 stands for none. *)

let[@def] rec within (low : int) (high : int) (l : int list) =
  match l with [] -> true | v :: later -> (v = gone || (low <= v && v <= high)) && within low high later

let[@def] flag (v : int) = v = 0 || v = 1

let[@def] edge_good (way : int) (edge : int) =
  if way = 0 then 1 <= edge && edge <= 10_000 else if way = 3 then 1 <= edge && edge <= 100_000_000 else -100_000_000 <= edge && edge <= 100_000_000

let[@def] index_good (way : int) (l : int list) = if way = 0 then within 0 10_000_000 l else within (-100_000_000) 100_000_000 l

let[@def] fault (p : pixel) =
  if p.years < 1 || 60 < p.years then 3
  else if p.n_tree <> p.years then 4
  else if p.n_green <> p.years + 1 then 5
  else if p.way < 0 || 3 < p.way then 6
  else if not (edge_good p.way p.edge) then 7
  else if not (flag p.spread) then 8
  else if not (1 <= p.start && p.start <= p.stop && p.stop <= p.years) then 9
  else if p.last < 1 || p.years < p.last then 10
  else if p.reach < 0 || 10 < p.reach then 11
  else if not (flag p.fill) then 12
  else if not (flag p.latest) then 13
  else if not (flag p.always) then 14
  else if p.least < 1 || 60 < p.least then 15
  else if not (index_good p.way p.index) then 16
  else if not (within 0 1 p.tree) then 17
  else if not (within 0 1_000_000 p.green) then 18
  else 0

(* {2 Step 1: the kind of a year} *)

(* The present values of the years [a] to [b]: how many, their sum and the sum of their squares. [l] begins with year [t]. *)
let[@def] rec count_in (l : int list) (t : int) (a : int) (b : int) =
  match l with [] -> 0 | v :: later -> (if a <= t && t <= b && v <> gone then 1 else 0) + count_in later (t + 1) a b
let[@def] rec sum_in (l : int list) (t : int) (a : int) (b : int) =
  match l with [] -> 0 | v :: later -> (if a <= t && t <= b && v <> gone then v else 0) + sum_in later (t + 1) a b
let[@def] rec squares_in (l : int list) (t : int) (a : int) (b : int) =
  match l with [] -> 0Z | v :: later -> Bigint.add (if a <= t && t <= b && v <> gone then Bigint.mul (Bigint.of_int v) (Bigint.of_int v) else 0Z) (squares_in later (t + 1) a b)

let[@def] scale (p : pixel) : Zscore.scale =
  let n = Bigint.of_int (count_in p.index 1 p.start p.stop) in
  let s = Bigint.of_int (sum_in p.index 1 p.start p.stop) in
  let q = squares_in p.index 1 p.start p.stop in
  let d = Bigint.sub (Bigint.mul n q) (Bigint.mul s s) in
  if p.way <> 0 || n = 0Z || d = 0Z then { n; s; top = 0Z; bottom = 0Z }
  else if p.spread = 0 then { n; s; top = 1Z; bottom = d }
  else { n; s; top = Bigint.sub n 1Z; bottom = Bigint.mul n d }

(* An unknown year is 0, an event 1, a normal year 2, and one that is neither 3. *)
let[@def] kind (p : pixel) (z : Zscore.scale) (x : int) =
  if x = gone then 0
  else if p.way = 1 then (if p.edge < x then 1 else 2)
  else if p.way = 2 then (if x < p.edge then 1 else 2)
  else if p.way = 3 then (if p.edge < x then 1 else if - p.edge < x && x < p.edge then 2 else 3)
  else if not (Zscore.is_scale z) then 0
  else if Zscore.above z x p.edge then 1 else if Zscore.between z x p.edge then 2 else 3

let[@def] rec kinds (p : pixel) (z : Zscore.scale) (l : int list) : int list = match l with [] -> [] | x :: later -> kind p z x :: kinds p z later

(* The z that is returned, in thousandths. *)
let[@def] z_of (z : Zscore.scale) (x : int) = if x = gone || not (Zscore.is_scale z) then gone else Zscore.thousandths z x
let[@def] rec all_z (z : Zscore.scale) (l : int list) : int list = match l with [] -> [] | x :: later -> z_of z x :: all_z z later

(* {2 Step 2: forest} *)

(* Some year from [a] to [b] has trees. [l] begins with year [t]. *)
let[@def] rec tree_in (l : int list) (t : int) (a : int) (b : int) =
  match l with [] -> false | v :: later -> (v = 1 && a <= t && t <= b) || tree_in later (t + 1) a b

let[@def] forest (p : pixel) (t : int) =
  let late = if t + p.reach < p.last then t + p.reach else p.last in
  year p.tree t = 1
  || (if p.fill = 0 then tree_in p.tree 1 (t - p.reach) late else tree_in p.tree 1 (t - p.reach) (t - 1) && tree_in p.tree 1 (t + 1) late)

(* 1 for forest and 0 for none, for the years from [t] to the last. *)
let[@def] rec forests (p : pixel) (t : int) : int list = if 1 <= t && t <= p.last then (if forest p t then 1 else 0) :: forests p (t + 1) else []
[@@decreases let t : int = t in let n : int = p.last in if 1 <= t && t <= n then n - t + 1 else 0]

(* {2 Step 3: the forest period}  [f] has the forest of the years. *)

type period = { first : int; until : int }

(* The first year of those without a break that end with year [t]. *)
let[@def] rec back (f : int list) (t : int) = if 1 <= t && year f t = 1 then back f (t - 1) else t + 1
[@@decreases let t : int = t in if 1 <= t then t else 0]

let[@def] rec last_forest (f : int list) (t : int) = if t < 1 then 0 else if year f t = 1 then t else last_forest f (t - 1)
[@@decreases let t : int = t in if 1 <= t then t else 0]

let[@def] period (p : pixel) (f : int list) : period =
  let e = if p.latest = 0 then p.last else last_forest f p.last in
  if 1 <= e && year f e = 1 then { first = back f e; until = e } else { first = 0; until = 0 }

let[@def] inside (r : period) (t : int) = 1 <= r.first && r.first <= t && t <= r.until

let[@def] length_of (r : period) = if r.first = 0 then 0 else r.until - r.first + 1

(* {2 Step 4: the greenness of normal years}  [k] has the kinds of the years. *)

let[@def] is_base_year (p : pixel) (k : int list) (r : period) (t : int) =
  p.start <= t && t <= p.stop && year k t = 2 && year p.green t <> gone && (p.always = 1 || inside r t)

(* How many they are of the years up to [t], and their sum. *)
let[@def] rec base_count (p : pixel) (k : int list) (r : period) (t : int) = if 1 <= t then base_count p k r (t - 1) + (if is_base_year p k r t then 1 else 0) else 0
[@@decreases let t : int = t in if 1 <= t then t else 0]
let[@def] rec base_sum (p : pixel) (k : int list) (r : period) (t : int) = if 1 <= t then base_sum p k r (t - 1) + (if is_base_year p k r t then year p.green t else 0) else 0
[@@decreases let t : int = t in if 1 <= t then t else 0]

(* The baseline is [s] / [c]. *)
type base = { c : int; s : int }

let[@def] base (p : pixel) (k : int list) (r : period) : base = { c = base_count p k r p.years; s = base_sum p k r p.years }

let[@def] has_base (p : pixel) (b : base) = not (b.c < p.least || b.s = 0)

(* {2 Step 5: the state of a year} *)

let[@def] state (p : pixel) (k : int list) (r : period) (b : base) (t : int) =
  if not (inside r t) then 0
  else if year k t = 0 then 1
  else if year k t <> 1 then 2
  else if not (has_base p b) || year p.green t = gone || year p.green (t + 1) = gone then 3
  else 4

(* {2 Step 6: the figures of an event} *)

let[@def] size (d : int) = if d < 0 then - d else d
let[@def] sign (d : int) = if 0 <= d then 1 else -1
let[@def] larger (a : int) (b : int) = if a < b then b else a

let[@def] resistance (b : base) (g : int) = let d = g * b.c - b.s in let r = near (1000 * b.s) (larger (size d) b.c) in if sign d = 1 then r else - r
let[@def] resistance_class (b : base) (g : int) =
  let v = g * b.c in if 100 * v < 95 * b.s then 1 else if v < b.s then 2 else if 100 * v < 105 * b.s then 3 else 4

let[@def] resilience (b : base) (g : int) (h : int) =
  let d = g * b.c - b.s in let u = h * b.c - b.s in
  let r = near (1000 * larger (size d) b.c) (larger (size u) b.c) in if sign u = 1 then r else - r
let[@def] resilience_class (b : base) (g : int) (h : int) =
  let v = h * b.c in if 100 * v < 95 * b.s then (if h <= g then 1 else 2) else if v < b.s then 3 else if 100 * v < 105 * b.s then 4 else 5

(* What a year returns. [hold] and [again] are the classes of resistance and resilience. *)
type score = { state : int; resistance : int; resilience : int; hold : int; again : int }

let[@def] score (p : pixel) (k : int list) (r : period) (b : base) (t : int) : score =
  let state = state p k r b t in
  if state <> 4 then { state; resistance = gone; resilience = gone; hold = gone; again = gone }
  else
    let g = year p.green t in let h = year p.green (t + 1) in
    if resistance_class b g = 1 then { state; resistance = resistance b g; resilience = resilience b g h; hold = 1; again = resilience_class b g h }
    else { state; resistance = resistance b g; resilience = gone; hold = resistance_class b g; again = 0 }

(* The years from [t] to the last. *)
let[@def] rec scores (p : pixel) (k : int list) (r : period) (b : base) (t : int) : score list =
  if 1 <= t && t <= p.last then score p k r b t :: scores p k r b (t + 1) else []
[@@decreases let t : int = t in let n : int = p.last in if 1 <= t && t <= n then n - t + 1 else 0]

(* {2 Step 7: the mean classes} *)

let[@def] rec events (l : score list) = match l with [] -> 0 | s :: later -> (if s.state = 4 then 1 else 0) + events later
let[@def] rec holds (l : score list) = match l with [] -> 0 | s :: later -> (if s.state = 4 then s.hold else 0) + holds later
let[@def] rec losses (l : score list) = match l with [] -> 0 | s :: later -> (if s.state = 4 && s.again <> 0 then 1 else 0) + losses later
let[@def] rec returns (l : score list) = match l with [] -> 0 | s :: later -> (if s.state = 4 && s.again <> 0 then s.again else 0) + returns later

let[@def] mean_hold (l : score list) = if events l = 0 then gone else near (holds l) (events l)
let[@def] mean_again (l : score list) = if events l = 0 then gone else if losses l = 0 then 0 else near (returns l) (losses l)

(* {1 What a pixel returns} *)

type answer = {
  z : int list; woods : int list; forest_years : int; from_year : int; to_year : int; baseline : int; normal_years : int;
  scores : score list; hold_mean : int; again_mean : int }

(* The kinds of the years and what follows from them. The areas need nothing else of a pixel. *)
let[@def] kinds_of (p : pixel) : int list = kinds p (scale p) p.index
let[@def] scores_of (p : pixel) : score list = let k = kinds_of p in let r = period p (forests p 1) in scores p k r (base p k r) 1

let[@def] answer (p : pixel) : answer =
  let k = kinds_of p in
  let f = forests p 1 in
  let r = period p f in
  let b = base p k r in
  let l = scores p k r b 1 in
  { z = all_z (scale p) p.index; woods = f; forest_years = length_of r; from_year = r.first; to_year = r.until;
    baseline = (if has_base p b then near b.s b.c else gone); normal_years = b.c; scores = l; hold_mean = mean_hold l; again_mean = mean_again l }
