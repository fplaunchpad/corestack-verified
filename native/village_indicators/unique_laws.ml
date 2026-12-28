(* The second statement fixes the numbers of an answer: two lists of numbers that it takes for one line are the same, and at most one reason of refusal
   fits a line. Nothing of the definition is used. *)
open Bigint
open Plain

(* {1 Lists by their places} *)

(* The numbers at the places from [i] up to and without [stop] are the same. *)
let[@def] rec same_from (a : t list) (b : t list) (i : t) (stop : t) : bool = stop <= i || (out a i = out b i && same_from a b (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let rec (size_0 @ total) (l : t list) : {u : unit | 0Z <= size l} = size_def l; match l with [] -> () | _ :: r -> size_0 r
let rec (shifted @ total) (x : t) (y : t) (a : t list) (b : t list) (i : {i : t | 0Z <= i}) (stop : {s : t | same_from (x :: a) (y :: b) (i + 1Z) (s + 1Z)}) : {u : unit | same_from a b i stop} =
  same_from_def (x :: a) (y :: b) (i + 1Z) (stop + 1Z); same_from_def a b i stop; out_def (x :: a) (i + 1Z); out_def (y :: b) (i + 1Z);
  if i < stop then shifted x y a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (same_list @ total) (a : t list) (b : {b : t list | size a = size b && same_from a b 0Z (size a)}) : {u : unit | a === b} =
  size_def a; size_def b; same_from_def a b 0Z (size a); out_def a 0Z; out_def b 0Z;
  match a, b with [], [] -> () | x :: a, y :: b -> size_0 a; size_0 b; shifted x y a b 0Z (size a); same_list a b | [], _ :: r -> size_0 r | _ :: r, [] -> size_0 r
let rec (longer @ total) (a : t list) (b : t list) (i : t) (stop : {s : t | i <= s && same_from a b i s && out a s = out b s}) : {u : unit | same_from a b i (stop + 1Z)} =
  same_from_def a b i stop; same_from_def a b i (stop + 1Z); same_from_def a b (stop + 1Z) (stop + 1Z); if i < stop then longer a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]

(* {1 Figures} *)

let (apart @ total) (r : t) (s : {s : t | r < s}) (q : {q : t | 0Z < q}) : {u : unit | r * q + q <= s * q} = let _ : {u : unit | s * q = r * q + (s - r) * q && q <= (s - r) * q} = () in ()
let (one_nearest @ total) (p : t) (q : t) (r : {r : t | is_nearest p q r}) (s : {s : t | is_nearest p q s}) : {u : unit | r = s} =
  is_nearest_def p q r; is_nearest_def p q s; if r < s then apart r s q else if s < r then apart s r q else ()
(* The two lists are the same in front of place [o], and then in front of [o + 2]. *)
let (one_figure @ total) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o}) (reason : t) (v : {v : t | is_figure a o reason v && is_figure b o reason v}) : {u : unit | same_from a b 0Z (o + 2Z)} =
  is_figure_def a o reason v; is_figure_def b o reason v; longer a b 0Z o; longer a b 0Z (o + 1Z)
let (one_quotient @ total) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o}) (reason : t) (p : t) (q : {q : t | is_quotient a o reason p q && is_quotient b o reason p q}) : {u : unit | same_from a b 0Z (o + 2Z)} =
  is_quotient_def a o reason p q; is_quotient_def b o reason p q; (if reason = 0Z then one_nearest p q (out a o) (out b o) else ()); longer a b 0Z o; longer a b 0Z (o + 1Z)

(* {1 Section 3} *)

(* Two figures of which each is reached and not passed are the same. *)
let rec (not_above @ total) (what : t) (is_any : bool) (y : view) (v : t) (w : t) (i : t) (stop : {s : t | some_has what is_any y v i s && not (some_above what is_any y w i s)}) : {u : unit | v <= w} =
  some_has_def what is_any y v i stop; some_above_def what is_any y w i stop;
  if i < stop then begin if 1Z <= number_at y.l i && village_why what (village_at y i) = 0Z && village_value what is_any (village_at y i) = v then () else not_above what is_any y v w (i + 1Z) stop end else ()
[@@decreases if i < stop then stop - i else 0Z]
let (one_of_four @ total) (what : t) (x : view) (y : view) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && figure_says what x y a o && figure_says what x y b o}) : {u : unit | same_from a b 0Z (o + 4Z)} =
  figure_says_def what x y a o; figure_says_def what x y b o; let i = home x + 2Z in let stop = home x + 2Z + seen x 0Z in let is_any = number_at x.l 1Z = 1Z in
  let v = out a o in let w = out b o in
  (if why x 0Z <> 0Z || count_all x.l i stop = 0Z then ()
   else if number_at x.l 2Z = 0Z then begin let z = village_at y (first_village x.l i stop) in is_figure_def a o (village_why what z) (village_value what is_any z); is_figure_def b o (village_why what z) (village_value what is_any z) end
   else if out a (o + 1Z) = 0Z then begin not_above what is_any y v w i stop; not_above what is_any y w v i stop end else ());
  longer a b 0Z o; longer a b 0Z (o + 1Z); longer a b 0Z (o + 2Z); longer a b 0Z (o + 3Z)
let rec (one_watersheds @ total) (l : t option list) (i : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && watersheds_say l i a o && watersheds_say l i b o}) : {u : unit | a === b} =
  watersheds_say_def l i a o; watersheds_say_def l i b o;
  if lists_from l <= i then same_list a b
  else begin
    let w = number_at l i in watershed_says_def l w a o; watershed_says_def l w b o;
    let x = { l; p = lists_from l; f = -1Z; key = w } in
    let d = { l; p = distances_from l; f = 4Z; key = 0Z } in let c = { l; p = animals_from l; f = 2Z; key = 0Z } in let g = { l; p = people_from l; f = 1Z; key = 0Z } in
    one_of_four 1Z x d a b o; one_of_four 2Z x d a b (o + 4Z); one_of_four 3Z x c a b (o + 8Z); one_of_four 4Z x g a b (o + 12Z); one_watersheds l (i + 1Z) a b (o + 16Z) end
[@@decreases if i < lists_from l then lists_from l - i else 0Z]

(* {1 Section 4} *)

let rec (one_sectors @ total) (l : t option list) (s : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && sectors_say l s a o && sectors_say l s b o}) : {u : unit | a === b} =
  sectors_say_def l s a o; sectors_say_def l s b o; let m = number_at l 4Z in let w = number_at l 2Z in
  if number_at l 1Z < s then begin one_figure a b o (why_features l) (lines_of_sector l 5Z m w (gone ())); same_list a b end
  else begin one_figure a b o (why_features l) (lines_of_sector l 5Z m w s); one_sectors l (s + 1Z) a b (o + 2Z) end
[@@decreases if number_at l 1Z < s then 0Z else number_at l 1Z - s + 1Z]
let rec (one_flags @ total) (l : t option list) (v : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && flags_say l v a o && flags_say l v b o}) : {u : unit | a === b} =
  flags_say_def l v a o; flags_say_def l v b o;
  if number_at l 2Z < v then one_sectors l 1Z a b o
  else begin let n = lines_of_key l 5Z (number_at l 4Z) v in one_figure a b o (why_features l) (if n = 0Z then 0Z else 1Z); one_figure a b (o + 2Z) (why_features l) n; one_flags l (v + 1Z) a b (o + 4Z) end
[@@decreases if number_at l 2Z < v then 0Z else number_at l 2Z - v + 1Z]

(* {1 Section 5} *)

let rec (one_heights @ total) (l : t option list) (v : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && heights_say l v a o && heights_say l v b o}) : {u : unit | a === b} =
  heights_say_def l v a o; heights_say_def l v b o; let w = number_at l 3Z in
  if w < v then same_list a b
  else begin
    let x = heights_at l v in let lo = seen x 0Z in let hi = seen x 1Z in let d = sum_weights l 1Z w in
    one_figure a b o (or_else (why x 1Z) (or_else (why x 0Z) (if hi < lo then 5Z else 0Z))) (hi - lo);
    one_quotient a b (o + 2Z) (or_else (why x 2Z) (mean_why l)) (d * seen x 2Z - sum_heights l 1Z w) d; one_heights l (v + 1Z) a b (o + 4Z) end
[@@decreases if number_at l 3Z < v then 0Z else number_at l 3Z - v + 1Z]

(* {1 Section 6} *)

(* What stands behind the first row comes after it. *)
let (order @ total) (r : triple) (s : triple) (t : triple) : {u : unit | not (comes_before r r) && not (comes_before r s && comes_before s r) && (not (comes_before r s && comes_before s t) || comes_before r t)} =
  comes_before_def r r; comes_before_def r s; comes_before_def s r; comes_before_def s t; comes_before_def r t
let rec (behind @ total) (r : triple) (rows : {l : triple list | in_order (r :: l)}) (s : {s : triple | has_row rows s.k s.v s.g}) : {u : unit | comes_before r s} =
  in_order_def (r :: rows); has_row_def rows s.k s.v s.g; match rows with [] -> () | x :: rest -> if x.k = s.k && x.v = s.v && x.g = s.g then () else begin in_order_def rows; behind x rest s; order r x s end
(* Two lists in order with the same rows are the same. *)
let rec (one_order @ total) (a : {a : triple list | in_order a}) (b : {b : triple list | in_order b}) (alike : (r : triple) -> {u : unit | has_row a r.k r.v r.g === has_row b r.k r.v r.g}) : {u : unit | a === b} =
  in_order_def a; in_order_def b;
  match a, b with
  | [], [] -> ()
  | r :: _, [] -> alike r; has_row_def a r.k r.v r.g; has_row_def b r.k r.v r.g
  | [], s :: _ -> alike s; has_row_def a s.k s.v s.g; has_row_def b s.k s.v s.g
  | r :: x, s :: y ->
    alike r; alike s; has_row_def a r.k r.v r.g; has_row_def b r.k r.v r.g; has_row_def a s.k s.v s.g; has_row_def b s.k s.v s.g; order r s r; order r r r; order s s s;
    (if has_row x s.k s.v s.g then behind r x s else ()); (if has_row y r.k r.v r.g then behind s y r else ());
    let tails (t : triple) : {u : unit | has_row x t.k t.v t.g === has_row y t.k t.v t.g} =
      alike t; has_row_def a t.k t.v t.g; has_row_def b t.k t.v t.g; (if has_row x t.k t.v t.g then begin behind r x t; order r t r; order r r r end else ()); if has_row y t.k t.v t.g then begin behind s y t; order s t s; order s s s end else () in
    one_order x y (fun t -> tails t)

let rec (right_at @ total) (l : t option list) (rows : {r : triple list | rows_right l r}) (r : {r : triple | has_row rows r.k r.v r.g}) : {u : unit | row_right l r} =
  rows_right_def l rows; has_row_def rows r.k r.v r.g; match rows with [] -> () | x :: rest -> if x.k = r.k && x.v = r.v && x.g = r.g then () else right_at l rest r
(* A row that is right stands in each answer. *)
let rec (from_source @ total) (l : t option list) (i : t) (rows : {r : triple list | source_is_in l i r}) (r : {r : triple | (r.k = 1Z || r.k = 2Z) && row_right l r && has_line l i r.v r.g}) : {u : unit | has_row rows r.k r.v r.g} =
  source_is_in_def l i rows; row_right_def l r; has_line_def l i r.v r.g; is_ours_def l r.v; if number_at l i = r.v && number_at l (i + 1Z) = r.g then () else from_source l (i + 2Z) rows r
[@@decreases if i < amount l then amount l - i else 0Z]
let rec (from_ours @ total) (l : t option list) (i : t) (rows : {r : triple list | ours_are_in l i r}) (r : {r : triple | r.k = 3Z && row_right l r && comes_again l r.v i (ours_end l)}) : {u : unit | has_row rows r.k r.v r.g} =
  ours_are_in_def l i rows; row_right_def l r; comes_again_def l r.v i (ours_end l); is_ours_def l r.v; if number_at l i = r.v then () else from_ours l (i + 1Z) rows r
[@@decreases if i < ours_end l then ours_end l - i else 0Z]
let[@def] rows_say (l : t option list) (rows : triple list) : bool = rows_right l rows && in_order rows && source_is_in l (source_from l) rows && ours_are_in l 2Z rows
let (stands_there @ total) (l : t option list) (a : {a : triple list | rows_say l a}) (b : {b : triple list | rows_say l b}) (r : triple) : {u : unit | not (has_row a r.k r.v r.g) || has_row b r.k r.v r.g} =
  rows_say_def l a; rows_say_def l b;
  if has_row a r.k r.v r.g then begin right_at l a r; row_right_def l r; if r.k = 3Z then begin is_ours_def l r.v; from_ours l 2Z b r end else from_source l (source_from l) b r end else ()
let rec (one_flat @ total) (a : {a : t list | in_threes a}) (b : {b : t list | in_threes b && triples a === triples b}) : {u : unit | a === b} =
  in_threes_def a; in_threes_def b; triples_def a; triples_def b; match a, b with _ :: _ :: _ :: x, _ :: _ :: _ :: y -> one_flat x y | _ -> ()
let (one_panchayats @ total) (l : t option list) (a : {a : t list | panchayats_say l a && out a 0Z = 0Z}) (b : {b : t list | panchayats_say l b && out b 0Z = 0Z}) : {u : unit | a === b} =
  panchayats_say_def l a; panchayats_say_def l b; out_def a 0Z; out_def b 0Z;
  match a, b with
  | _ :: _ :: _ :: x, _ :: _ :: _ :: y ->
    let p = triples x in let q = triples y in rows_say_def l p; rows_say_def l q; one_order p q (fun r -> stands_there l p q r; stands_there l q p r); one_flat x y
  | _ -> ()

(* {1 Every answer} *)

let (one_answer @ total) (l : t option list) (a : {a : t list | answer_says l a}) (b : {b : t list | answer_says l b}) : {u : unit | a === b} =
  answer_says_def l a; answer_says_def l b; same_from_def a b 0Z 0Z; longer a b 0Z 0Z; let kind = number_at l 0Z in
  if kind = 3Z then one_watersheds l 6Z a b 1Z
  else if kind = 4Z then one_flags l 1Z a b 1Z
  else if kind = 5Z then begin
    tehsil_says_def l a; tehsil_says_def l b; let w = number_at l 3Z in one_quotient a b 1Z (mean_why l) (sum_heights l 1Z w) (sum_weights l 1Z w); longer a b 0Z 3Z; longer a b 0Z 4Z; one_heights l 1Z a b 5Z end
  else one_panchayats l a b

(* At most one reason fits. *)
let rec (none_at @ total) (l : t option list) (from : t) (last : {n : t | none_holds l from n}) (k : {k : t | from <= k && k <= last}) : {u : unit | not (wrong l k)} =
  none_holds_def l from last; if k = from then () else none_at l (from + 1Z) last k
[@@decreases if from <= last then last + 1Z - from else 0Z]
let (one_reason @ total) (l : t option list) (v : {v : t | is_refused l v}) (w : {w : t | is_refused l w}) : {u : unit | v = w} =
  is_refused_def l v; is_refused_def l w; if v < w then none_at l 11Z (w - 1Z) v else if w < v then none_at l 11Z (v - 1Z) w else ()
(* And none fits an accepted line. *)
let (not_both @ total) (l : t option list) (v : {v : t | is_refused l v}) : {u : unit | not (is_accepted l)} = is_refused_def l v; is_accepted_def l; if is_accepted l then none_at l 11Z 13Z v else ()
