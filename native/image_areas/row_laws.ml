(* What stands where in a row that is put together, and that question 1 is asked properly about such a row. *)
open File_spec
open Asked_spec
open Layout_laws

(* {1 Pieces} *)

let (cut_told @ total) (g : file) (from : {f : int | 0 <= f}) (n : {n : int | 0 <= n && n <= 576_460_752_303_423_487}) (k : int) : {u : unit | count (Cut (g, from, n)) = n && (not (0 <= k && k < n) || number (Cut (g, from, n)) k = number g (from + k))} =
  count_def (Cut (g, from, n)); bounded_def n; number_def (Cut (g, from, n)) k
(* The first [s] numbers of [q], then the row [mid], and then [m] numbers of [q] from [e] on. *)
let[@def] around (q : file) (s : int) (mid : file) (e : int) (m : int) : file = Joined (Cut (q, 0, s), Joined (mid, Cut (q, e, m)))
let (around_told @ total) (q : file) (s : {s : int | 0 <= s && s <= 10_000_000_000}) (mid : {mid : file | 0 <= count mid && count mid <= 10_000_000_000}) (e : {e : int | 0 <= e}) (m : {m : int | 0 <= m && m <= 10_000_000_000}) (k : int) :
    {u : unit | let f = around q s mid e m in let n = count mid in count f = s + n + m && extent f = 8 * (s + n + m)
      && number f k = (if k < 0 || s + n + m <= k then 0 else if k < s then number q k else if k < s + n then number mid (k - s) else number q (e + (k - s - n)))} =
  let a = Cut (q, 0, s) in let c = Cut (q, e, m) in let r = Joined (mid, c) in let f = Joined (a, r) in around_def q s mid e m;
  cut_told q 0 s k; let n = count mid in cut_told q e m (k - s - n); count_def r; count_def f; bounded_def (n + m); bounded_def (s + (n + m)); extent_def f; number_def f k; number_def r (k - s)

(* {1 Numbers that are the same} *)

let rec (fit_from @ total) (p : file) (a : int) (n : int) (low : int) (high : int) (gaps : bool) (right : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | fits (number p (a + i)) low high gaps}) @ total) : {u : unit | all_fit p a n low high gaps} =
  all_fit_def p a n low high gaps; if 0 < n then begin right (n - 1); fit_from p a (n - 1) low high gaps (fun i -> right i) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (run_same @ total) (p : file) (q : file) (a : int) (n : int) (same : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | number p (a + i) = number q (a + i)}) @ total) : {u : unit | run p a n === run q a n} =
  run_def p a n; run_def q a n; if 0 < n then begin same 0; run_same p q (a + 1) (n - 1) (fun i -> same (i + 1)) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
(* The lists of two rows with the same first numbers. *)
let rec (lists_same @ total) (p : file) (q : file) (j : {j : int | 0 <= j && j <= groups q && groups q <= 300 && groups p = groups q}) (same : ((k : {k : int | 0 <= k && k < 9 + groups q}) -> {u : unit | number p k = number q k}) @ total) :
    {u : unit | lengths_right p j = lengths_right q j && list_start p j = list_start q j} =
  lengths_right_def p j; lengths_right_def q j; list_start_def p j; list_start_def q j;
  if 0 < j then begin same (9 + (j - 1)); list_length_def p (j - 1); list_length_def q (j - 1); lists_same p q (j - 1) (fun k -> same k) end else ()
[@@decreases let j : int = j in if 0 < j then j else 0]

(* {1 Other classes}  [q] is a question 1 that is not refused, and [p] has the same numbers but for the classes. *)

let[@def] row_class (q : file) (k : int) : bool = classes_start q <= k && k < classes_start q + pixels q
let (starts_same @ total) (p : file) (q : {q : file | accepted q}) (same : ((k : {k : int | 0 <= k && k < count q}) -> {u : unit | count p = count q && extent p = extent q && (row_class q k || number p k = number q k)}) @ total) :
    {u : unit | pixels p = pixels q && groups p = groups q && images p = images q && lengths_right p (groups p) && weights_start p = weights_start q && classes_start p = classes_start q && 0 <= pixels q && 10 <= weights_start q && image_start p 0 = image_start q 0 && image_start p (images p) = image_start q (images q)
      && count q = image_start q (images q) && image_start q 0 = classes_start q + pixels q && classes_start q = weights_start q + pixels q && image_start q (images q) = image_start q 0 + times (images q) (pixels q) && 0 <= times (images q) (pixels q)} =
  accepted_told q; Account_laws.accepted_shaped q; Place_laws.shaped_told q; Place_laws.counts_told q; let c = row_class_def q in
  c 1; c 2; c 3; same 1; same 2; same 3; pixels_def p; pixels_def q; groups_def p; groups_def q; images_def p; images_def q; Place_laws.measured_told q;
  lists_same p q (groups q) (fun k -> row_class_def q k; same k); weights_start_def p; weights_start_def q; classes_start_def p; classes_start_def q; image_start_def p 0; image_start_def q 0; image_start_def p (images p); image_start_def q (images q); Place_laws.times_told 0 (pixels q)
let (accepted_too @ total) (p : file) (q : {q : file | accepted q}) (same : ((k : {k : int | 0 <= k && k < count q}) -> {u : unit | count p = count q && extent p = extent q && (row_class q k || number p k = number q k)}) @ total)
    (classes : {u : unit | all_fit p (classes_start q) (pixels q) 0 255 true}) : {u : unit | accepted p} =
  starts_same p q same; accepted_told q; accepted_def q; accepted_def p; groups_refusal_def p; counts_right_def q; counts_right_def p; limits_right_def q; limits_right_def p; Account_laws.accepted_shaped q; Place_laws.shaped_told q; Place_laws.measured_told q;
  let c = row_class_def q in c 0; c 4; c 5; c 6; c 7; c 8; same 0; same 4; same 5; same 6; same 7; same 8; let n = pixels q in let w = weights_start q in let f = 9 + groups q in let v = image_start q 0 in let all = times (images q) n in
  fit_from p w n 1 1_000_000_000_000 false (fun i -> row_class_def q (w + i); same (w + i); fit_at q w n 1 1_000_000_000_000 false i);
  fit_from p f (w - f) 0 255 false (fun i -> row_class_def q (f + i); same (f + i); fit_at q f (w - f) 0 255 false i);
  fit_from p v all (-10_000_000_000_000) 10_000_000_000_000 true (fun i -> row_class_def q (v + i); same (v + i); fit_at q v all (-10_000_000_000_000) 10_000_000_000_000 true i)
