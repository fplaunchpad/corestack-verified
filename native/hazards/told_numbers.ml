(* The numbers of a line and of its answer: which number is what, in both directions. *)
open Spec
open Small_spec
open Questions
open Plain
open Agree_z
open Agree_years
open Told_small
open Told_pixel

(* {1 A question is read back from its numbers} *)

let[@def] listed (n : int) (l : int list) (rest : int list) : int list = n :: append l rest

let[@def] pixel_words (p : pixel) : int list =
  p.way :: p.edge :: p.spread :: p.start :: p.stop :: p.last :: p.reach :: p.fill :: p.latest :: p.always :: p.least
  :: listed p.years p.index (listed p.n_tree p.tree (listed p.n_green p.green []))

let[@def] words_of (q : question) : int list =
  match q with
  | Pixel p -> 1 :: pixel_words p
  | Water w -> 2 :: w.n_years :: listed w.n_rain w.rain (listed w.n_pet w.pet [])
  | Fires f -> 3 :: f.blank :: listed f.n_power f.power (listed f.n_days f.days [])

(* Each list has the length that stands before it. *)
let[@def] sizes_right (q : question) = match q with Pixel p -> pixel_sizes p | Water w -> water_sizes w | Fires f -> fires_sizes f

let rec (take_is @ total) (w : int list) (n : int) : {u : unit | match take w n with None -> true | Some (l, rest) -> w === append l rest && has_length l n} =
  take_def w n;
  match w with
  | [] -> append_def [] w; has_length_def [] n
  | v :: later -> if n = 0 then begin append_def [] w; has_length_def [] n end else begin
      take_is later (n - 1); match take later (n - 1) with None -> () | Some (l, rest) -> append_def (v :: l) rest; has_length_def (v :: l) n end

let rec (take_back @ total) (l : int list) (n : {n : int | has_length l n}) (rest : int list) : {u : unit | take (append l rest) n === Some (l, rest)} =
  append_def l rest; has_length_def l n; take_def (append l rest) n; match l with [] -> () | _ :: later -> take_back later (n - 1) rest

let (list_was @ total) (w : int list) : {u : unit | match list_in w with No_list -> true | Listed (n, l, rest) -> w === listed n l rest && has_length l n} =
  list_in_def w; match w with [] -> () | n :: later -> take_is later n; (match take later n with None -> () | Some (l, rest) -> listed_def n l rest)

let (list_back @ total) (l : int list) (n : {n : int | has_length l n}) (rest : int list) : {u : unit | list_in (listed n l rest) === Listed (n, l, rest)} =
  listed_def n l rest; list_in_def (listed n l rest); take_back l n rest

let (pixel_was @ total) (w : int list) : {u : unit | match read_pixel w with None -> true | Some p -> pixel_words p === w && pixel_sizes p} =
  read_pixel_def w;
  match w with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    list_was rest;
    (match list_in rest with No_list -> () | Listed (_, _, rest) -> list_was rest; match list_in rest with No_list -> () | Listed (_, _, rest) -> list_was rest);
    (match read_pixel w with None -> () | Some p -> pixel_words_def p; pixel_sizes_def p)
  | _ -> ()

let (pixel_back @ total) (p : {p : pixel | pixel_sizes p}) : {u : unit | read_pixel (pixel_words p) === Some p} =
  pixel_sizes_def p; pixel_words_def p; read_pixel_def (pixel_words p);
  let c = listed p.n_green p.green [] in let b = listed p.n_tree p.tree c in
  list_back p.green p.n_green []; list_back p.tree p.n_tree c; list_back p.index p.years b

let (two_were @ total) (w : int list) : {u : unit | match two_lists w with None -> true | Some (m, a, n, b) -> w === listed m a (listed n b []) && has_length a m && has_length b n} =
  two_lists_def w; list_was w; match list_in w with No_list -> () | Listed (_, _, rest) -> list_was rest

let (two_back @ total) (a : int list) (m : {m : int | has_length a m}) (b : int list) (n : {n : int | has_length b n}) : {u : unit | two_lists (listed m a (listed n b [])) === Some (m, a, n, b)} =
  let rest = listed n b [] in two_lists_def (listed m a rest); list_back a m rest; list_back b n []

(* What is read has the numbers of the line, *)
let (read_was @ total) (w : int list) : {u : unit | match read w with None -> true | Some q -> words_of q === w && sizes_right q} =
  read_def w;
  match read w with
  | None -> ()
  | Some q ->
    words_of_def q; sizes_right_def q;
    match w, q with
    | _ :: rest, Pixel _ -> pixel_was rest
    | _ :: _ :: rest, Water w -> two_were rest; water_sizes_def w
    | _ :: _ :: rest, Fires f -> two_were rest; fires_sizes_def f
    | _ -> ()

(* and a line with the numbers of a question is read as that. So a line is no question only when no question is written so. *)
let (read_back @ total) (q : {q : question | sizes_right q}) : {u : unit | read (words_of q) === Some q} =
  words_of_def q; sizes_right_def q; read_def (words_of q);
  match q with
  | Pixel p -> pixel_back p
  | Water w -> water_sizes_def w; two_back w.rain w.n_rain w.pet w.n_pet
  | Fires f -> fires_sizes_def f; two_back f.power f.n_power f.days f.n_days

(* {1 Which number is what} *)

let rec (value_append @ total) (a : int list) (n : {n : long | has_length a n}) (b : int list) (t : {t : int | 1 <= t && t <= 100_000}) :
    {u : unit | value (append a b) t = (if t <= n then value a t else value b (t - n))} =
  append_def a b; has_length_def a n; value_def (append a b) t; value_def a t; match a with [] -> () | _ :: later -> if t = 1 then () else value_append later (n - 1) b (t - 1)

let rec (length_append @ total) (a : int list) (n : {n : long | has_length a n}) (b : int list) (m : {m : int | 0 <= m && m <= 100_000 && has_length b m}) : {u : unit | has_length (append a b) (n + m)} =
  append_def a b; has_length_def a n; has_length_def (append a b) (n + m); match a with [] -> () | _ :: later -> length_append later (n - 1) b m

(* The value at place [t] of a list with its length before it, and of what follows. *)
let (value_listed @ total) (n : {n : long | true}) (l : {l : int list | has_length l n}) (rest : int list) (t : {t : int | 1 <= t && t <= 100_000}) :
    {u : unit | value (listed n l rest) t = (if t = 1 then n else if t <= n + 1 then value l (t - 1) else value rest (t - n - 1))} =
  listed_def n l rest; value_def (listed n l rest) t; if t = 1 then () else value_append l n rest (t - 1)

let[@def] tail (l : int list) : int list = match l with [] -> [] | _ :: later -> later

let (firsts @ total) (l : int list) : {u : unit | match l with
    | a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: _ -> value l 1 = a && value l 2 = b && value l 3 = c && value l 4 = d && value l 5 = e && value l 6 = f && value l 7 = g && value l 8 = h && value l 9 = i && value l 10 = j && value l 11 = k
    | _ -> true} = ghost_ (
  let step (l : int list) (k : {k : int | 1 <= k && k <= 11}) : {u : unit | match l with [] -> true | v :: later -> value l k = (if k = 1 then v else value later (k - 1))} = value_def l k in
  let l1 = tail l in let l2 = tail l1 in let l3 = tail l2 in let l4 = tail l3 in let l5 = tail l4 in let l6 = tail l5 in let l7 = tail l6 in let l8 = tail l7 in let l9 = tail l8 in let l10 = tail l9 in
  tail_def l; tail_def l1; tail_def l2; tail_def l3; tail_def l4; tail_def l5; tail_def l6; tail_def l7; tail_def l8; tail_def l9;
  let go (k : {k : int | 1 <= k && k <= 11}) : {u : unit | match l with
      | a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: m :: _ -> value l k = (match k with 1 -> a | 2 -> b | 3 -> c | 4 -> d | 5 -> e | 6 -> f | 7 -> g | 8 -> h | 9 -> i | 10 -> j | _ -> m)
      | _ -> true} = (
    step l k; (if 1 < k then step l1 (k - 1) else ()); (if 2 < k then step l2 (k - 2) else ()); (if 3 < k then step l3 (k - 3) else ()); (if 4 < k then step l4 (k - 4) else ());
    (if 5 < k then step l5 (k - 5) else ()); (if 6 < k then step l6 (k - 6) else ()); (if 7 < k then step l7 (k - 7) else ()); (if 8 < k then step l8 (k - 8) else ());
    (if 9 < k then step l9 (k - 9) else ()); if 10 < k then step l10 (k - 10) else ()) in
  go 1; go 2; go 3; go 4; go 5; go 6; go 7; go 8; go 9; go 10; go 11)

let (lengths @ total) (l : int list) (rest : int list) (n : {n : long | has_length rest n}) :
    {u : unit | match l with _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: r -> not (r === rest) || has_length l (n + 11) | _ -> true} = ghost_ (
  let step (l : int list) (k : {k : int | 1 <= k && k <= 2000}) : {u : unit | match l with [] -> true | _ :: later -> has_length l k = has_length later (k - 1)} = has_length_def l k in
  let l1 = tail l in let l2 = tail l1 in let l3 = tail l2 in let l4 = tail l3 in let l5 = tail l4 in let l6 = tail l5 in let l7 = tail l6 in let l8 = tail l7 in let l9 = tail l8 in let l10 = tail l9 in
  tail_def l; tail_def l1; tail_def l2; tail_def l3; tail_def l4; tail_def l5; tail_def l6; tail_def l7; tail_def l8; tail_def l9;
  has_length_def rest n;
  step l (n + 11); step l1 (n + 10); step l2 (n + 9); step l3 (n + 8); step l4 (n + 7); step l5 (n + 6); step l6 (n + 5); step l7 (n + 4); step l8 (n + 3); step l9 (n + 2); step l10 (n + 1))

(* The numbers of a pixel in its line, counted from 1 for the first argument. Year [t] of each list. *)
let[@def] stands (w : int list) (p : pixel) (t : int) =
  let y = p.years in
  value w 1 = p.way && value w 2 = p.edge && value w 3 = p.spread && value w 4 = p.start && value w 5 = p.stop && value w 6 = p.last && value w 7 = p.reach && value w 8 = p.fill
  && value w 9 = p.latest && value w 10 = p.always && value w 11 = p.least && value w 12 = y && value w (13 + y) = y && value w (14 + 2 * y) = y + 1
  && (t < 1 || y < t || (value w (12 + t) = value p.index t && value w (13 + y + t) = value p.tree t)) && (t < 1 || y + 1 < t || value w (14 + 2 * y + t) = value p.green t)
  && has_length w (15 + 3 * y)

let (pixel_stands @ total) (p : ready) (t : int) : {u : unit | stands (pixel_words p) p t} = ghost_ (
  ranges p; let w = pixel_words p in let y = p.years in stands_def w p t; pixel_words_def p;
  let c = listed (y + 1) p.green [] in let b = listed y p.tree c in let a = listed y p.index b in
  let _ : {u : unit | w === p.way :: p.edge :: p.spread :: p.start :: p.stop :: p.last :: p.reach :: p.fill :: p.latest :: p.always :: p.least :: a} = () in
  let early (i : {i : int | 1 <= i && i <= 1000}) : {u : unit | value w (11 + i) = value a i} = (
    let down (l : int list) (j : {j : int | 2 <= j && j <= 2000}) : {u : unit | match l with [] -> true | _ :: more -> value l j = value more (j - 1)} = value_def l j in
    let w1 = tail w in let w2 = tail w1 in let w3 = tail w2 in let w4 = tail w3 in let w5 = tail w4 in let w6 = tail w5 in let w7 = tail w6 in let w8 = tail w7 in let w9 = tail w8 in let w10 = tail w9 in
    tail_def w; tail_def w1; tail_def w2; tail_def w3; tail_def w4; tail_def w5; tail_def w6; tail_def w7; tail_def w8; tail_def w9;
    down w (11 + i); down w1 (10 + i); down w2 (9 + i); down w3 (8 + i); down w4 (7 + i); down w5 (6 + i); down w6 (5 + i); down w7 (4 + i); down w8 (3 + i); down w9 (2 + i); down w10 (1 + i)) in
  early 1; early (y + 2); early (2 * y + 3); firsts w;
  value_listed y p.index b 1; value_listed y p.index b (y + 2); value_listed y p.index b (2 * y + 3); value_listed y p.tree c 1; value_listed y p.tree c (y + 2); value_listed (y + 1) p.green [] 1;
  (if 1 <= t && t <= y then begin early (1 + t); early (y + 2 + t); value_listed y p.index b (1 + t); value_listed y p.index b (y + 2 + t); value_listed y p.tree c (1 + t) end else ());
  (if 1 <= t && t <= y + 1 then begin early (2 * y + 3 + t); value_listed y p.index b (2 * y + 3 + t); value_listed y p.tree c (y + 2 + t); value_listed (y + 1) p.green [] (1 + t) end else ());
  has_length_def [] 0; length_append p.green (y + 1) [] 0; listed_def (y + 1) p.green []; has_length_def c (y + 2);
  length_append p.tree y c (y + 2); listed_def y p.tree c; has_length_def b (2 * y + 3);
  length_append p.index y b (2 * y + 3); listed_def y p.index b; has_length_def a (3 * y + 4); lengths w a (3 * y + 4))

(* Two lists, each behind its length: value [t] of both. [r] has the numbers of a line from the third on. *)
let[@def] two_stand (r : int list) (n : int) (a : int list) (m : int) (b : int list) (t : int) =
  value r 1 = n && value r (n + 2) = m && (t < 1 || n < t || value r (1 + t) = value a t) && (t < 1 || m < t || value r (n + 2 + t) = value b t) && has_length r (n + m + 2)

let (two_places @ total) (n : {n : long | true}) (a : {a : int list | has_length a n}) (m : {m : long | true}) (b : {b : int list | has_length b m}) (t : int) :
    {u : unit | two_stand (listed n a (listed m b [])) n a m b t} = ghost_ (
  let rest = listed m b [] in let r = listed n a rest in two_stand_def r n a m b t;
  value_listed n a rest 1; value_listed n a rest (n + 2); value_listed m b [] 1;
  (if 1 <= t && t <= n then value_listed n a rest (1 + t) else ());
  (if 1 <= t && t <= m then begin value_listed n a rest (n + 2 + t); value_listed m b [] (1 + t) end else ());
  has_length_def [] 0; length_append b m [] 0; listed_def m b []; has_length_def rest (m + 1);
  length_append a n rest (m + 1); listed_def n a rest; has_length_def r (n + m + 2))

(* {1 The numbers of the answer} *)

let[@def] rec so_many (l : score list) (n : int) = match l with [] -> n = 0 | _ :: later -> 0 < n && so_many later (n - 1)

(* The five numbers of a year. *)
let[@def] part (s : score) (m : int) = match m with 1 -> s.state | 2 -> s.resistance | 3 -> s.resilience | 4 -> s.hold | _ -> s.again

type part_of = {m : int | 1 <= m && m <= 5}

let rec (score_places @ total) (l : score list) (n : {n : few | so_many l n}) (rest : int list) (k : {k : long | has_length rest k}) (t : {t : int | 1 <= t && t <= 1000}) (m : part_of) (i : {i : int | 1 <= i && i <= 1000}) :
    {u : unit | let w = score_numbers l rest in has_length w (5 * n + k) && value w (5 * n + i) = value rest i && (match nth_score l t with Some s -> value w (5 * (t - 1) + m) = part s m | None -> n < t)} = ghost_ (
  so_many_def l n; score_numbers_def l rest; nth_score_def l t;
  match l with
  | [] -> ()
  | s :: later ->
    let w = score_numbers l rest in let more = score_numbers later rest in
    let a5 = s.again :: more in let a4 = s.hold :: a5 in let a3 = s.resilience :: a4 in let a2 = s.resistance :: a3 in
    score_places later (n - 1) rest k (if t = 1 then 1 else t - 1) m i;
    let deep (j : {j : int | 1 <= j && j <= 100_000}) : {u : unit | value w (j + 5) = value more j} = value_def w (j + 5); value_def a2 (j + 4); value_def a3 (j + 3); value_def a4 (j + 2); value_def a5 (j + 1) in
    deep (5 * (n - 1) + i); (if 1 < t then deep (5 * (t - 2) + m) else ());
    let long_ = 5 * n + k in
    has_length_def w long_; has_length_def a2 (long_ - 1); has_length_def a3 (long_ - 2); has_length_def a4 (long_ - 3); has_length_def a5 (long_ - 4);
    part_def s m; value_def w m; value_def a2 (m - 1); value_def a3 (m - 2); value_def a4 (m - 3); value_def a5 (m - 4))

(* The numbers of an answer for [y] years of which [n] are judged. Year [t], and number [m] of it. *)
let[@def] answer_stands (w : int list) (a : answer) (y : int) (n : int) (t : int) (m : int) =
  (t < 1 || y < t || value w t = value a.z t) && (t < 1 || n < t || value w (y + t) = value a.woods t)
  && value w (y + n + 1) = a.forest_years && value w (y + n + 2) = a.from_year && value w (y + n + 3) = a.to_year && value w (y + n + 4) = a.baseline && value w (y + n + 5) = a.normal_years
  && (t < 1 || n < t || m < 1 || 5 < m || (match nth_score a.scores t with Some s -> value w (y + n + 5 * t + m) = part s m | None -> false))
  && value w (y + 6 * n + 6) = a.hold_mean && value w (y + 6 * n + 7) = a.again_mean && has_length w (y + 6 * n + 7)

let (answer_places @ total) (a : answer) (y : {y : few | has_length a.z y}) (n : {n : few | has_length a.woods n && so_many a.scores n}) (t : int) (m : int) : {u : unit | answer_stands (answer_numbers a) a y n t m} = ghost_ (
  let w = answer_numbers a in answer_stands_def w a y n t m; answer_numbers_def a;
  let means = [a.hold_mean; a.again_mean] in let scores = score_numbers a.scores means in
  let c = a.forest_years :: a.from_year :: a.to_year :: a.baseline :: a.normal_years :: scores in let b = append a.woods c in
  let _ : {u : unit | w === append a.z b} = () in
  let x = if 1 <= t && t <= 1000 then t else 1 in let i = if 1 <= m && m <= 5 then m else 1 in
  has_length_def means 2; has_length_def [a.again_mean] 1; has_length_def [] 0; value_def means 1; value_def means 2; value_def [a.again_mean] 1;
  score_places a.scores n means 2 x i 1; score_places a.scores n means 2 x i 2;
  let in_c (j : {j : int | 1 <= j && j <= 10_000}) : {u : unit | value w (y + n + j) = value c j} = value_append a.z y b (y + n + j); value_append a.woods n c (n + j) in
  let c1 = tail c in let c2 = tail c1 in let c3 = tail c2 in let c4 = tail c3 in
  tail_def c; tail_def c1; tail_def c2; tail_def c3;
  let after (j : {j : int | 1 <= j && j <= 9_000}) : {u : unit | value c (5 + j) = value scores j} = value_def c (5 + j); value_def c1 (4 + j); value_def c2 (3 + j); value_def c3 (2 + j); value_def c4 (1 + j) in
  in_c 1; in_c 2; in_c 3; in_c 4; in_c 5; value_def c 1; value_def c 2; value_def c1 1; value_def c 3; value_def c1 2; value_def c2 1; value_def c 4; value_def c1 3; value_def c2 2; value_def c3 1;
  value_def c 5; value_def c1 4; value_def c2 3; value_def c3 2; value_def c4 1;
  in_c (5 * n + 6); after (5 * n + 1); in_c (5 * n + 7); after (5 * n + 2);
  (if 1 <= t && t <= n then begin in_c (5 * t + i); after (5 * (t - 1) + i); value_append a.z y b (y + t); value_append a.woods n c t end else ());
  (if 1 <= t && t <= y then value_append a.z y b t else ());
  let k = 5 * n + 7 in
  has_length_def c k; has_length_def c1 (k - 1); has_length_def c2 (k - 2); has_length_def c3 (k - 3); has_length_def c4 (k - 4);
  length_append a.woods n c k; length_append a.z y b (n + k))

let rec (scores_many @ total) (p : ready) (from : {f : int | 1 <= f && f <= p.last + 1}) : {u : unit | so_many (scores_from p from) (p.last - from + 1)} = ghost_ (
  ranges p; scores_from_def p from; scores_def p (kinds_of p) (Agree_scores.term p) (Agree_scores.norm p) from; so_many_def (scores_from p from) (p.last - from + 1);
  if from <= p.last then begin scores_from_def p (from + 1); scores_many p (from + 1) end else ())
[@@decreases let f : int = from in let n : int = p.last in if f <= n then n - f + 1 else 0]

(* All of it for a pixel that is accepted. *)
let (pixel_answer @ total) (p : ready) (t : int) (m : int) (u : Bigint.t) (v : Bigint.t) :
    {w : unit | let a = answer p in pixel_says p a t u v && answer_stands (answer_numbers a) a p.years p.last t m} = ghost_ (
  ranges p; let a = answer p in pixel_told p t u v; pixel_says_def p a t u v;
  answer_def p; woods_def p; Agree_scores.term_def p; Agree_scores.norm_def p; scores_from_def p 1; scores_many p 1; answer_places a p.years p.last t m)
