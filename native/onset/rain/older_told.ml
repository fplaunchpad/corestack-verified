(* The older onset a second time, on the numbers of the file.

   Of an accepted file number 1 is the percentage p, 2 whether the limit is a step, 3 whether bins have seven days, 4 whether the day of the rise itself
   is given out, 5 whether the season counts, and 6 and 7 are both how many years there are. The list of year y (0 is 1981) has its length at number
   8 + 366 y + y / 4, and the rain of day d of that year is d numbers behind. *)
open Numbers
open Sums
open Common_spec
open Older_spec
open Common_told

module Says = struct
  let[@def] home (y : int) = 8 + 366 * y + Int.Refined.div y 4
  let[@def] rain (b : bytes) (y : int) (d : int) = num b (home y + d)
  let[@def] seasons (b : bytes) = num b 6

  (* Day [d] counts in bin [i]: it is one of the seven days that end with day 7 i + 7, or day 7 i when bins have eight days. *)
  let[@def] in_bin (b : bytes) (i : int) (d : int) = 1 <= d && 7 * i <= d && d - 7 * i <= 7 && (d <> 7 * i || num b 3 = 0)
  type part = { b : bytes; y : int; i : int }
  let[@def] of_day : part @ total immutable -> (int -> int) @ total = fun k d -> if in_bin k.b k.i d then rain k.b k.y d else 0
  (* The rain of bin [i], over all days of the years from [y] on. The last year is the season. *)
  let[@def] rec course (b : bytes) (i : int) (y : int) : int =
    if 0 <= y && y < seasons b then (if y + 1 = seasons b && num b 5 = 0 then 0 else sum (of_day { b; y; i }) 0 366) + course b i (y + 1) else 0
  [@@decreases let y : int = y in let n : int = seasons b in if 0 <= y && y < n then n - y else 0]
  let[@def] rec courses (b : bytes) (i : int) : int list = if 0 <= i && i < 52 then course b i 0 :: courses b (i + 1) else []
  [@@decreases let i : int = i in if 0 <= i && i < 52 then 52 - i else 0]

  (* 100 times the limit is [l]. The bins are put in order, and [k] is a place in this order from 1 on. *)
  let[@def] is_limit (b : bytes) (l : Bigint.t) (k : int) (low : int) (high : int) =
    let all = courses b 0 in let p = num b 1 in
    if num b 2 = 1 then
      (* The first place with p percent of the 52 bins up to it. *)
      1 <= k && k <= 52 && 52 * p <= 100 * k && (k = 1 || 100 * (k - 1) < 52 * p) && at_place all k low && l = Bigint.mul 100Z (Bigint.of_int low)
    else
      (* p percent of the way from place 1 to place 52, on the line between two places. *)
      1 <= k && k <= 52 && 0 <= 51 * p - 100 * (k - 1) && 51 * p - 100 * (k - 1) < 100 && at_place all k low
      && (if k = 52 then l = Bigint.mul 100Z (Bigint.of_int low)
          else at_place all (k + 1) high
            && l = Bigint.add (Bigint.mul (Bigint.of_int (100 - (51 * p - 100 * (k - 1)))) (Bigint.of_int low)) (Bigint.mul (Bigint.of_int (51 * p - 100 * (k - 1))) (Bigint.of_int high)))

  type level = { of_ : bytes; l : Bigint.t }
  let[@def] reached : level @ total immutable -> (int -> bool) @ total = fun k i -> Bigint.( <= ) k.l (Bigint.mul 100Z (Bigint.of_int (course k.of_ i 0)))
  (* It rains more [k] days after the day [d] of the season than on the day before that. *)
  type start = { file : bytes; d : int }
  let[@def] rises : start @ total immutable -> (int -> bool) @ total = fun s k -> rain s.file (seasons s.file - 1) (s.d + k) < rain s.file (seasons s.file - 1) (s.d + k + 1)

  (* The four numbers: the first bin from 18 on that reaches the limit, else 18; the day; whether there is such a bin; whether the rain rises. *)
  let[@def] is_line (b : bytes) (l : Bigint.t) (i : int) (day : int) (passed : int) (rose : int) =
    let p = reached { of_ = b; l } in let q = rises { file = b; d = 7 * i } in let shift = if num b 4 = 1 then 1 else 0 in
    ((passed = 1 && i < 52 && is_first p 18 i) || (passed = 0 && i = 18 && none p 18 52))
    && ((rose = 1 && day - shift - 7 * i <= 5 && is_first q 1 (day - shift - 7 * i)) || (rose = 0 && none q 1 6 && day = 7 * i + 1))
end
open Says

(* {1 The places} *)

type accepted = {b : bytes | refused b (job_of b) === None}
let (parts @ total) (b : accepted) : {u : unit | let j = job_of b in j.percent = num b 1 && j.rank_step = num b 2 && j.seven = num b 3 && j.on_day = num b 4 && j.own = num b 5 && j.years = num b 6 && j.lists = num b 6
      && 1 <= num b 6 && num b 6 <= 120 && 0 <= num b 1 && num b 1 <= 100 && flag (num b 2) && flag (num b 3) && flag (num b 4) && flag (num b 5)
      && lengths_right b 8 0 (num b 6) && values_right b 8 0 (num b 6) && home 0 = 8 && seasons b = num b 6} =
  let j = job_of b in job_of_def b; refused_def b j; fits_def b j; home_def 0; seasons_def b

(* A leap year is every fourth from 1984 on, up to 2099. *)
let (next_home @ total) (y : {y : int | 0 <= y && y < 119}) : {u : unit | home (y + 1) = home y + 1 + days_in (1_981 + y) && 365 <= days_in (1_981 + y)} =
  home_def y; home_def (y + 1); days_in_def (1_981 + y); leap_def (1_981 + y)

let rec (values_at @ total) (b : bytes) (y : {y : int | 0 <= y}) (n : {n : int | n <= 120 && values_right b (home y) y n}) (z : {z : int | y <= z && z < n}) (d : {d : int | 1 <= d && d <= 365}) :
    {u : unit | 0 <= rain b z d && rain b z d <= 1_000_000_000_000} =
  values_right_def b (home y) y n; home_def y; days_in_def (1_981 + y); rain_def b z d;
  if y = z then Common.in_range b 0 1_000_000_000_000 (home y + 1) (home y + 1 + days_in (1_981 + y)) (home y + d) else begin next_home y; values_at b (y + 1) n z d end
[@@decreases let y : int = y in let z : int = z in z - y]
let rec (season_is @ total) (b : accepted) (y : {y : int | 0 <= y && y < num b 6}) : {u : unit | season_at (job_of b) (home y) y = home (num b 6 - 1)} =
  parts b; season_at_def (job_of b) (home y) y; if y + 1 < num b 6 then begin next_home y; season_is b (y + 1) end else ()
[@@decreases let y : int = y in let n : int = num b 6 in if y < n then n - y else 0]

(* {1 The bins} *)

let rec (sum_small @ total) : (f : (int -> int)) @ total -> (a : {a : int | 0 <= a}) -> (n : {n : int | a <= n && n <= 1_000}) ->
    (fact : ((i : {i : int | a <= i && i < n}) -> {u : unit | 0 <= f i && f i <= 1_000_000_000_000})) @ total -> {u : unit | 0 <= sum f a n && sum f a n <= 1_000_000_000_000 * (n - a)} =
  fun f a n fact -> sum_def f a n; if a < n then begin fact a; sum_small f (a + 1) n (fun i -> fact i) end else ()
[@@decreases let a : int = a in let n : int = n in n - a]

let (bin_is @ total) (b : accepted) (i : {i : int | 0 <= i && i < 52}) (y : {y : int | 0 <= y && y < num b 6}) :
    {u : unit | bin_of_year b (job_of b) (home y) i = sum (of_day { b; y; i }) 0 366 && 0 <= sum (of_day { b; y; i }) 0 366 && sum (of_day { b; y; i }) 0 366 <= 8_000_000_000_000} =
  let j = job_of b in parts b; bin_of_year_def b j (home y) i; bin_from_def j i; larger_def 1 (7 * i); bin_to_def i; home_def y; let k = { b; y; i } in let q = { file = b; at_ = home y } in flag_def (num b 3);
  let f = on_day q in let g = of_day k in let lo = bin_from j i in
  only f g lo (7 * i + 8) 366 (fun d -> of_day_def k d; in_bin_def b i d; on_day_def q d; rain_def b y d);
  sum_small f lo (7 * i + 8) (fun d -> on_day_def q d; rain_def b y d; values_at b 0 (num b 6) y d)

let rec (sums_are @ total) (b : accepted) (i : {i : int | 0 <= i && i < 52}) (y : {y : int | 0 <= y && y <= num b 6}) :
    {u : unit | (y = num b 6 || bin_sum b (job_of b) i (home y) y = course b i y) && 0 <= course b i y && course b i y <= 8_000_000_000_000 * (num b 6 - y)} =
  let j = job_of b in parts b; bin_sum_def b j i (home y) y; course_def b i y;
  if y < num b 6 then begin
    bin_is b i y; sums_are b i (y + 1); if y + 1 < num b 6 then next_home y else begin bin_sum_def b j i (home y + 1 + days_in (1_981 + y)) (y + 1); course_def b i (y + 1) end end else ()
[@@decreases let y : int = y in let n : int = num b 6 in if y < n then n - y else 0]

(* All of them are far from the largest number of the machine. *)
let[@def] rec are_fine (l : int list) (n : int) = match l with [] -> n = 0 | x :: later -> 0 < n && 0 <= x && x <= 960_000_000_000_000 && are_fine later (n - 1)
let rec (bins_are @ total) (b : accepted) (i : {i : int | 0 <= i && i <= 52}) : {u : unit | bins b (job_of b) i === courses b i && are_fine (courses b i) (52 - i)} =
  parts b; bins_def b (job_of b) i; courses_def b i; are_fine_def (courses b i) (52 - i); if i < 52 then begin sums_are b i 0; bins_are b (i + 1) end else ()
[@@decreases let i : int = i in 52 - i]

(* {1 The number at a place} *)

let[@def] rec has (l : int list) (v : int) = match l with [] -> false | x :: later -> x = v || has later v
(* [x] is in the list and below [v], and no other below [v] is larger. *)
let[@def] rec no_higher (l : int list) (v : int) (x : int) = match l with [] -> true | y :: later -> (v <= y || y <= x) && no_higher later v x
let rec (no_higher_up @ total) (l : int list) (v : int) (x : {x : int | no_higher l v x}) (z : {z : int | x <= z}) : {u : unit | no_higher l v z} =
  no_higher_def l v x; no_higher_def l v z; match l with [] -> () | _ :: later -> no_higher_up later v x z

let rec (counts @ total) (l : int list) (n : {n : int | 0 <= n && n <= 52 && are_fine l n}) (v : {v : int | 0 <= v && v <= 1_000_000_000_000_000}) :
    {u : unit | at_most l v = below l (v + 1) && 0 <= below l v && below l v <= n && 0 <= at_most l v && at_most l v <= n && (v < 960_000_000_000_001 || below l v = n)} =
  are_fine_def l n; at_most_def l v; below_def l (v + 1); below_def l v; match l with [] -> () | _ :: later -> counts later (n - 1) v
let rec (same_count @ total) (l : int list) (n : {n : int | 0 <= n && n <= 52 && are_fine l n}) (v : {v : int | 0 <= v && v <= 1_000_000_000_000_000}) (x : {x : int | x < v && no_higher l v x}) : {u : unit | at_most l x = below l v} =
  are_fine_def l n; at_most_def l x; below_def l v; no_higher_def l v x; match l with [] -> () | _ :: later -> same_count later (n - 1) v x
let rec (highest @ total) (l : int list) (n : {n : int | 0 <= n && n <= 52 && are_fine l n}) (v : {v : int | 0 <= v && v <= 1_000_000_000_000_000}) :
    {x : int | if below l v = 0 then x = -1 && no_higher l v x else x < v && 0 <= x && has l x && no_higher l v x} =
  are_fine_def l n; below_def l v;
  match l with
  | [] -> no_higher_def l v (-1); -1
  | y :: later ->
    let x = highest later (n - 1) v in counts later (n - 1) v; has_def l x; has_def l y; no_higher_def l v x; no_higher_def l v y;
    if v <= y || y <= x then x else begin no_higher_up later v x y; y end

let rec (placed_is @ total) (all : int list) (k : int) (l : int list) (x : int) :
    {u : unit | match placed all k l with None -> not (has l x) || at_most all x < k | Some v -> has l v && k <= at_most all v && (not (has l x) || at_most all x < k || v <= x)} =
  placed_def all k l; has_def l x;
  match l with
  | [] -> ()
  | y :: later -> placed_is all k later x; (match placed all k l with Some v -> has_def l v | None -> ())
let rec (fine_has @ total) (l : int list) (n : {n : int | are_fine l n}) (v : {v : int | has l v}) : {u : unit | 0 <= v && v <= 960_000_000_000_000} =
  are_fine_def l n; has_def l v; match l with [] -> () | x :: later -> if x = v then () else fine_has later (n - 1) v

(* There is a number at each place from 1 to 52, and it is the one that is meant. *)
let (order_told @ total) (l : {l : int list | are_fine l 52}) (k : {k : int | 1 <= k && k <= 52}) : {v : int | in_order l k = Bigint.of_int v && at_place l k v && 0 <= v && v <= 960_000_000_000_000} =
  in_order_def l k; let top = 1_000_000_000_000_000 in counts l 52 top; let x = highest l 52 top in same_count l 52 top x; placed_is l k l x;
  match placed l k l with
  | None -> 0
  | Some v ->
    fine_has l 52 v; counts l 52 v; at_place_def l k v; let y = highest l 52 v in
    if below l v = 0 then () else begin same_count l 52 v y; placed_is l k l y end;
    v

(* {1 The limit} *)

type amount = {v : int | 0 <= v && v <= 960_000_000_000_000}
type limit_told = { l : Bigint.t; k : int; low : amount; high : amount }
let (limit_is @ total) (b : accepted) : {t : limit_told | t.l = limit (job_of b) (courses b 0) && is_limit b t.l t.k t.low t.high} =
  let j = job_of b in parts b; let all = courses b 0 in bins_are b 0; limit_def j all; let p = num b 1 in
  if num b 2 = 1 then begin
    let q = up (52 * p) 100 in up_told (52 * p) 100; let k = larger 1 q in larger_def 1 q;
    let low = order_told all k in let l = limit j all in is_limit_def b l k low 0; { l; k; low; high = 0 } end
  else begin
    let h = 51 * p in let k = Int.Refined.div h 100 in let low = order_told all (k + 1) in let l = limit j all in
    if 51 <= k then begin is_limit_def b l (k + 1) low 0; { l; k = k + 1; low; high = 0 } end
    else begin
      let high = order_told all (k + 2) in is_limit_def b l (k + 1) low high;
      let mix (f : Bigint.t) (low : Bigint.t) (high : Bigint.t) : {u : unit | Bigint.add (Bigint.mul 100Z low) (Bigint.mul f (Bigint.sub high low)) = Bigint.add (Bigint.mul (Bigint.sub 100Z f) low) (Bigint.mul f high)} = () in
      mix (Bigint.of_int (h - 100 * k)) (Bigint.of_int low) (Bigint.of_int high); { l; k = k + 1; low; high } end end

(* {1 The bin and the day} *)

let rec (reaches_is @ total) (b : accepted) (l : Bigint.t) (i : {i : int | 0 <= i && i <= 52}) :
    {u : unit | let f = reaches l (courses b i) i in let from = larger 18 i in let p = reached { of_ = b; l } in if f = -1 then none p from 52 else i <= f && f < 52 && is_first p from f} =
  courses_def b i; let all = courses b i in reaches_def l all i; let p = reached { of_ = b; l } in larger_def 18 i; larger_def 18 (i + 1); none_def p 52 52;
  if i < 52 then begin
    reached_def { of_ = b; l } i; reaches_is b l (i + 1); let f = reaches l all i in
    if 18 <= i then begin
      is_first_def p i f; none_def p i i; is_first_def p (i + 1) f; if p i then () else if f = -1 then none_front p i 52 else none_front p i f end else () end else ()
[@@decreases let i : int = i in 52 - i]

let rec (rise_is @ total) (b : accepted) (d : {d : int | 0 <= d && d <= 357}) (k : {k : int | 1 <= k && k <= 6}) :
    {u : unit | let f = rise b (home (num b 6 - 1)) d k in let q = rises { file = b; d } in if f = 0 then none q k 6 else k <= f && f <= 5 && is_first q k f} =
  parts b; let at = home (num b 6 - 1) in rise_def b at d k; let s = { file = b; d } in let q = rises s in none_def q 6 6; home_def (num b 6 - 1);
  if k <= 5 then begin
    rises_def s k; rain_def b (num b 6 - 1) (d + k); rain_def b (num b 6 - 1) (d + k + 1); rise_is b d (k + 1); let f = rise b at d k in
    is_first_def q k f; none_def q k k; is_first_def q (k + 1) f; if q k then () else if f = 0 then none_front q k 6 else none_front q k f end else ()
[@@decreases let k : int = k in 6 - k]

(* {1 The one line of an accepted file} *)

type told = { t : limit_told; bin : int; day : int; passed : int; rose : int }
let (line_told @ total) (b : accepted) :
    {t : told | answer b === [Numbers [Bigint.of_int t.bin; Bigint.of_int t.day; Bigint.of_int t.passed; Bigint.of_int t.rose]] && is_limit b t.t.l t.t.k t.t.low t.t.high && is_line b t.t.l t.bin t.day t.passed t.rose} =
  let j = job_of b in parts b; answer_def b; bins_are b 0; let t = limit_is b in let l = courses b 0 in
  reaches_is b t.l 0; larger_def 18 0; let first = reaches t.l l 0 in season_is b 0;
  is_first_def (reached { of_ = b; l = t.l }) 18 first; let i = if first < 0 then 18 else first in
  let k = rise b (home (num b 6 - 1)) (7 * i) 1 in rise_is b (7 * i) 1; found_def j first k; flag_def (num b 4);
  let day = if k = 0 then 7 * i + 1 else if j.on_day = 1 then 7 * i + k + 1 else 7 * i + k in let passed = if first < 0 then 0 else 1 in let rose = if k = 0 then 0 else 1 in
  is_line_def b t.l i day passed rose; { t; bin = i; day; passed; rose }
