(* The conditions of the laws are met: by the pixels of each question that is not refused, and such questions there are of any size within the limits. *)
open Number_spec
open Group_spec
open Asked_spec
open List_laws
open Heart_laws

(* {1 The pixels of a question} *)

let rec (values_told @ total) (b : {b : bytes | Layout_laws.accepted b}) (g : group) (t : int) (i : int) :
    {u : unit | used_within g (big (number b 4)) (big (number b 5)) (pixels_from b t i)} =
  let u = big (number b 4) in let w = big (number b 5) in pixels_from_def b t i; used_within_def g u w (pixels_from b t i);
  if 0 <= i && i < pixels b then begin
    values_told b g t (i + 1); pixel_at_def b t i; let v = number b (image_start b t + i) in kept_def (number b 4) v (number b 5); big_def (number b 4); big_def (number b 5); within_def u (Bigint.of_int v) w end else ()
[@@decreases let i : int = i in let n : int = pixels b in if 0 <= i && i < n then n - i else 0]
(* Each mean of a question lies between its two limits in the unit of the answer. *)
let (means_in_the_limits @ total) (b : {b : bytes | Layout_laws.accepted b}) (j : int) (t : int) :
    {u : unit | let l = pixels_from b t 0 in let a = big (number b 7) in let c = big (number b 8) in match average (big (number b 6)) a c (size l) (tally_of (group_of b j) l) with
      | Pixel_spec.Number v -> Bigint.( <= ) (Pixel_spec.nearest (Bigint.mul (big (number b 4)) a) c) v && Bigint.( <= ) v (Pixel_spec.nearest (Bigint.mul (big (number b 5)) a) c) | _ -> true} =
  Group_laws.scale_told b; values_told b (group_of b j) t 0; Account_laws.fair_told b t 0; mean_within (group_of b j) (big (number b 4)) (big (number b 5)) (pixels_from b t 0) (big (number b 6)) (big (number b 7)) (big (number b 8))

(* A list of its own for each class from 0 to [n]. *)
let[@def] rec singles (n : int) : int list list = if 0 <= n && n <= 255 then [ n ] :: singles (n - 1) else []
[@@decreases let n : int = n in if 0 <= n && n <= 255 then n + 1 else 0]
let rec (in_singles @ total) (c : int) (n : {n : int | -1 <= n && n <= 255}) : {u : unit | among c (all_classes (singles n)) = (0 <= c && c <= n)} =
  singles_def n; all_classes_def (singles n); among_def c []; if 0 <= n then begin let r = all_classes (singles (n - 1)) in both_def [ n ] r; both_def [] r; among_def c (n :: r); in_singles c (n - 1) end else ()
[@@decreases let n : int = n in if 0 <= n then n + 1 else 0]
let rec (singles_separate @ total) (n : {n : int | -1 <= n && n <= 255}) : {u : unit | all_separate (singles n)} =
  singles_def n; all_separate_def (singles n); if 0 <= n then begin let r = all_classes (singles (n - 1)) in no_common_def [ n ] r; no_common_def [] r; in_singles n (n - 1); singles_separate (n - 1) end else ()
[@@decreases let n : int = n in if 0 <= n then n + 1 else 0]
let rec (classes_named @ total) (b : {b : bytes | Layout_laws.accepted b}) (t : int) (i : int) : {u : unit | all_named (all_classes (singles 255)) (pixels_from b t i)} =
  let a = all_classes (singles 255) in pixels_from_def b t i; all_named_def a (pixels_from b t i);
  if 0 <= i && i < pixels b then begin
    classes_named b t (i + 1); pixel_at_def b t i; Layout_laws.accepted_told b; Layout_laws.fit_at b (classes_start b) (pixels b) 0 255 true i; let c = number b (classes_start b + i) in fits_def c 0 255 true; there_def c; if c = Pixel_spec.missing then () else in_singles c 255 end else ()
[@@decreases let i : int = i in let n : int = pixels b in if 0 <= i && i < n then n - i else 0]
(* With one group for each class the groups and the pixels without a class are the area, for each question. *)
let (classes_fill_the_area @ total) (b : {b : bytes | Layout_laws.accepted b}) (t : int) : {u : unit | let l = pixels_from b t 0 in Bigint.equal (Bigint.add (sum_of_groups (singles 255) l) (weights (without_class l))) (weights l)} =
  singles_separate 255; classes_named b t 0; groups_fill_the_area (singles 255) (pixels_from b t 0)

(* {1 Another order}  Two neighbours change places, anywhere in a list. *)

let (same_self @ total) (p : pixel) : {u : unit | same_pixel p p} = same_pixel_def p p; same_kind_def p.kind p.kind; same_number_def p.value p.value
let rec (swapped @ total) (x : pixel list) (p : pixel) (r : pixel) (y : pixel list) : {u : unit | same_pixels (join x (p :: r :: y)) (join x (r :: p :: y))} =
  let a = join x (p :: r :: y) in let b = join x (r :: p :: y) in join_def x (p :: r :: y); join_def x (r :: p :: y); same_pixels_def a b; same_self p; same_self r;
  match x with
  | f :: later -> same_self f; taken_out_def f b; swapped later p r y
  | [] ->
    let rec (alike @ total) (l : pixel list) : {u : unit | same_pixels l l} = same_pixels_def l l; (match l with [] -> () | f :: later -> same_self f; taken_out_def f l; alike later) in
    alike y; taken_out_def p b; taken_out_def p (p :: y); same_pixel_def p r; same_kind_def p.kind r.kind; same_number_def p.value r.value; same_pixels_def (r :: y) (r :: y); same_pixels_def (r :: y) (p :: y); taken_out_def r (r :: y); taken_out_def r (p :: y)

(* {1 Questions of any size}  Vox has no characters with a given number, so [letter] gives them: one for each number of a byte. [t] is an array of the length of the
   file, of which nothing is left. *)

type sizes = { n : int; g : int; t : int }
let[@def] within_limits (s : sizes) : bool = 0 <= s.n && s.n <= 10_000_000 && 1 <= s.g && s.g <= 300 && 0 <= s.t && s.t <= 1_000 && Bigint.( <= ) (Bigint.mul (big s.t) (big s.n)) 1_000_000_000Z
(* Each group has a list with the class 0 alone. All pixels have the weight 1 and the class 0, and all values are 0. The limits are 0 and 0, [least] is 0 and the scale 1 / 1. *)
let[@def] group_number (s : sizes) (k : int) : int =
  if k = 0 then 1 else if k = 1 then s.n else if k = 2 then s.g else if k = 3 then s.t else if k = 7 || k = 8 then 1 else if 9 <= k && k < 9 + s.g then 1 else if 9 + 2 * s.g <= k && k < 9 + 2 * s.g + s.n then 1 else 0
(* The pixels are at the point, of the only class that is wanted, and as high as the point. *)
let[@def] ring_number (n : int) (r : int) (k : int) : int = if k = 0 then 2 else if k = 1 then n else if k = 2 then r else if k = 3 || k = 7 || k = 8 || k = 10 then 1 else 0
let[@def] which (rings : bool) (s : sizes) (k : int) : int = if rings then ring_number s.n s.g k else group_number s k
let[@def] byte_of (v : int) (m : int) : int =
  if m = 0 then Int.Refined.rem v 256 else if m = 1 then Int.Refined.rem (Int.Refined.div v 256) 256 else if m = 2 then Int.Refined.rem (Int.Refined.div v 65_536) 256 else if m = 3 then Int.Refined.div v 16_777_216 else 0
let[@def] says (rings : bool) (s : sizes) (i : int) (c : char) : bool = Maps_spec.code_of c = byte_of (which rings s (Int.Refined.div i 8)) (Int.Refined.rem i 8)
let (which_range @ total) (rings : bool) (s : {s : sizes | 0 <= s.n && s.n <= 10_000_000 && 1 <= s.g && s.g <= 300 && 0 <= s.t && s.t <= 1_000}) (k : int) : {u : unit | 0 <= which rings s k && which rings s k <= 10_000_000} =
  which_def rings s k; ring_number_def s.n s.g k; group_number_def s k
let (made @ total) (rings : bool) (s : {s : sizes | 0 <= s.n && s.n <= 10_000_000 && 1 <= s.g && s.g <= 300 && 0 <= s.t && s.t <= 1_000}) (count_ : {c : int | 0 <= c && c <= 2_000_000_000}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total)
    (t : {t : bytes | Iarray.length t = 8 * count_}) : {b : bytes | Iarray.length b = 8 * count_ && Fill.every (says rings s) b 0 (8 * count_)} =
  Fill.tabulate (says rings s) (8 * count_) (fun i -> let v = which rings s (Int.Refined.div i 8) in ghost_ (which_range rings s (Int.Refined.div i 8); byte_of_def v (Int.Refined.rem i 8));
    let c = letter (byte_of v (Int.Refined.rem i 8)) in ghost_ (says_def rings s i c); c) t
let (byte_told @ total) (rings : bool) (s : {s : sizes | 0 <= s.n && s.n <= 10_000_000 && 1 <= s.g && s.g <= 300 && 0 <= s.t && s.t <= 1_000}) (count_ : {c : int | 0 <= c && c <= 2_000_000_000}) (b : {b : bytes | Iarray.length b = 8 * count_ && Fill.every (says rings s) b 0 (8 * count_)})
    (k : {k : int | 0 <= k && k < count_}) (m : {m : int | 0 <= m && m <= 7}) : {u : unit | at b (8 * k + m) = byte_of (which rings s k) m} =
  let i = 8 * k + m in Fill.every_at (says rings s) b i 0 (8 * count_); Vox_iarray.at_get b i; says_def rings s i (Iarray.Refined.get b i); at_def b i; which_range rings s k; byte_of_def (which rings s k) m;
  let q = Int.Refined.div i 8 in let r = Int.Refined.rem i 8 in let _ : {u : unit | q = k && r = m} = () in ()
let (made_number @ total) (rings : bool) (s : {s : sizes | 0 <= s.n && s.n <= 10_000_000 && 1 <= s.g && s.g <= 300 && 0 <= s.t && s.t <= 1_000}) (count_ : {c : int | 0 <= c && c <= 2_000_000_000}) (b : {b : bytes | Iarray.length b = 8 * count_ && Fill.every (says rings s) b 0 (8 * count_)})
    (k : {k : int | 0 <= k && k < count_}) : {u : unit | number b k = which rings s k && count b = count_} =
  let f = byte_told rings s count_ b k in f 0; f 1; f 2; f 3; f 4; f 5; f 6; f 7; count_def b; number_def b k; eight_def b (8 * k); let v = which rings s k in which_range rings s k;
  let g = byte_of_def v in g 0; g 1; g 2; g 3; g 4; g 5; g 6; g 7
let rec (made_fits @ total) (rings : bool) (s : {s : sizes | 0 <= s.n && s.n <= 10_000_000 && 1 <= s.g && s.g <= 300 && 0 <= s.t && s.t <= 1_000}) (count_ : {c : int | 0 <= c && c <= 2_000_000_000}) (b : {b : bytes | Iarray.length b = 8 * count_ && Fill.every (says rings s) b 0 (8 * count_)})
    (from : {a : int | 0 <= a}) (n : {n : int | n <= count_ && from <= count_ - n}) (low : int) (high : int) (gaps : bool)
    (right : ((k : {k : int | from <= k && k < from + n}) -> {u : unit | low <= which rings s k && which rings s k <= high}) @ total) : {u : unit | all_fit b from n low high gaps} =
  all_fit_def b from n low high gaps; if 0 < n then begin let k = from + n - 1 in right k; made_number rings s count_ b k; fits_def (number b k) low high gaps; made_fits rings s count_ b from (n - 1) low high gaps (fun k -> right k) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] group_file (s : sizes) : int = 9 + 2 * s.g + 2 * s.n + times s.t s.n
let (any_question_about_groups @ total) (s : {s : sizes | within_limits s}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total) (t : {t : bytes | Iarray.length t = 8 * group_file s}) :
    {b : bytes | Layout_laws.accepted b && pixels b = s.n && groups b = s.g && images b = s.t} =
  within_limits_def s; ghost_ (group_file_def s; big_def s.t; big_def s.n; times_def s.t s.n);
  let count_ = group_file s in let b = made false s count_ letter t in
  ghost_ (
    let (is @ total) (k : {k : int | 0 <= k && k < count_}) : {u : unit | number b k = group_number s k && count b = count_} = made_number false s count_ b k; which_def false s k in
    is 0; is 1; is 2; is 3; is 4; is 5; is 6; is 7; is 8; let g = group_number_def s in g 0; g 1; g 2; g 3; g 4; g 5; g 6; g 7; g 8; pixels_def b; groups_def b; images_def b; counts_right_def b;
    let rec (lists @ total) (j : {j : int | 0 <= j && j <= s.g}) : {u : unit | lengths_right b j && list_start b j = 9 + s.g + j} =
      lengths_right_def b j; list_start_def b j; if 0 < j then begin is (9 + j - 1); group_number_def s (9 + j - 1); list_length_def b (j - 1); lists (j - 1) end else () [@@decreases let j : int = j in j] in
    lists s.g; weights_start_def b; classes_start_def b; image_start_def b (images b); image_start_def b 0; Place_laws.times_told 0 s.n; Place_laws.times_told s.t s.n; let w = 9 + 2 * s.g in
    made_fits false s count_ b w s.n 1 1_000_000_000_000 false (fun k -> which_def false s k; group_number_def s k); made_fits false s count_ b (w + s.n) s.n 0 255 true (fun k -> which_def false s k; group_number_def s k); made_fits false s count_ b (9 + s.g) s.g 0 255 false (fun k -> which_def false s k; group_number_def s k);
    made_fits false s count_ b (w + 2 * s.n) (times s.t s.n) (-10_000_000_000_000) 10_000_000_000_000 true (fun k -> which_def false s k; group_number_def s k);
    limits_right_def b; fits_def 0 (-10_000_000_000_000) 10_000_000_000_000 false; fits_def 0 0 1_000_000 false; fits_def 1 1 1_000_000_000 false; fits_def 1 1 1_000_000_000_000 false; groups_refusal_def b; Layout_laws.accepted_def b);
  b
let (any_question_about_rings @ total) (n : {n : int | 0 <= n && n <= 10_000_000}) (r : {r : int | 1 <= r && r <= 255}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total) (t : {t : bytes | Iarray.length t = 8 * (12 + 4 * n)}) :
    {b : bytes | Ring_code.accepted b && pixels b = n && number b 2 = r} =
  let s = { n; g = r; t = 0 } in let count_ = 12 + 4 * n in let b = made true s count_ letter t in
  ghost_ (
    let (is @ total) (k : {k : int | 0 <= k && k < count_}) : {u : unit | number b k = ring_number n r k && count b = count_} = made_number true s count_ b k; which_def true s k in
    is 0; is 1; is 2; is 3; is 4; is 5; is 6; is 7; is 8; is 9; is 10; let g = ring_number_def n r in g 0; g 1; g 2; g 3; g 4; g 5; g 6; g 7; g 8; g 9; g 10; pixels_def b; asked_for_def b; spots_start_def b;
    made_fits true s count_ b 12 n (-180_000_000_000) 180_000_000_000 false (fun k -> which_def true s k; ring_number_def n r k); made_fits true s count_ b (12 + n) n (-60_000_000_000) 60_000_000_000 false (fun k -> which_def true s k; ring_number_def n r k); made_fits true s count_ b (12 + 2 * n) n 0 255 true (fun k -> which_def true s k; ring_number_def n r k);
    made_fits true s count_ b 11 1 0 255 false (fun k -> which_def true s k; ring_number_def n r k); made_fits true s count_ b (12 + 3 * n) n (-100_000) 1_000_000 true (fun k -> which_def true s k; ring_number_def n r k);
    is_east_def 0; fits_def 0 (-180_000_000_000) 180_000_000_000 false; fits_def 0 (-60_000_000_000) 60_000_000_000 false; fits_def 1 1 112_000_000 false; fits_def 0 0 10_000_000 false; fits_def 1 1 10_000_000 false; fits_def 0 (-100_000) 1_000_000 true;
    rings_refusal_def b; Ring_code.accepted_def b);
  b
