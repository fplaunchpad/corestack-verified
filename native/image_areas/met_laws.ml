(* The conditions of the laws are met: by the pixels of each question that is not refused, and such questions there are of any size within the limits. *)
open File_spec
open Group_spec
open Asked_spec
open List_laws
open Heart_laws

(* {1 The pixels of a question} *)

let rec (values_told @ total) (b : {b : file | Layout_laws.accepted b}) (g : group) (t : int) (i : int) :
    {u : unit | used_within g (big (number b 4)) (big (number b 5)) (pixels_from b t i)} =
  let u = big (number b 4) in let w = big (number b 5) in pixels_from_def b t i; used_within_def g u w (pixels_from b t i);
  if 0 <= i && i < pixels b then begin
    values_told b g t (i + 1); pixel_at_def b t i; let v = number b (image_start b t + i) in kept_def (number b 4) v (number b 5); big_def (number b 4); big_def (number b 5); within_def u (Bigint.of_int v) w end else ()
[@@decreases let i : int = i in let n : int = pixels b in if 0 <= i && i < n then n - i else 0]
(* Each mean of a question lies between its two limits in the unit of the answer. *)
let (means_in_the_limits @ total) (b : {b : file | Layout_laws.accepted b}) (j : int) (t : int) :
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
let rec (classes_named @ total) (b : {b : file | Layout_laws.accepted b}) (t : int) (i : int) : {u : unit | all_named (all_classes (singles 255)) (pixels_from b t i)} =
  let a = all_classes (singles 255) in pixels_from_def b t i; all_named_def a (pixels_from b t i);
  if 0 <= i && i < pixels b then begin
    classes_named b t (i + 1); pixel_at_def b t i; Layout_laws.accepted_told b; Layout_laws.fit_at b (classes_start b) (pixels b) 0 255 true i; let c = number b (classes_start b + i) in fits_def c 0 255 true; there_def c; if c = Pixel_spec.missing then () else in_singles c 255 end else ()
[@@decreases let i : int = i in let n : int = pixels b in if 0 <= i && i < n then n - i else 0]
(* With one group for each class the groups and the pixels without a class are the area, for each question. *)
let (classes_fill_the_area @ total) (b : {b : file | Layout_laws.accepted b}) (t : int) : {u : unit | let l = pixels_from b t 0 in Bigint.equal (Bigint.add (sum_of_groups (singles 255) l) (weights (without_class l))) (weights l)} =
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
   file, of which nothing is left. [c] is the number of class maps, and [r] that of the rings. *)

type sizes = { n : int; g : int; t : int; c : int; r : int }
let[@def] within_limits (s : sizes) : bool =
  0 <= s.n && s.n <= 10_000_000 && 1 <= s.g && s.g <= 300 && 0 <= s.t && s.t <= 1_000 && Bigint.( <= ) (Bigint.mul (big s.t) (big s.n)) 1_000_000_000Z && 1 <= s.c && s.c <= 1_000 && Bigint.( <= ) (Bigint.mul (big s.c) (big s.n)) 1_000_000_000Z && 1 <= s.r && s.r <= 255
(* Each group has a list with the class 0 alone. All pixels have the weight 1 and the class 0, and all values are 0. The limits are 0 and 0, [least] is 0 and the scale 1 / 1. *)
let[@def] group_number (s : sizes) (k : int) : int =
  if k = 0 then 1 else if k = 1 then s.n else if k = 2 then s.g else if k = 3 then s.t else if k = 7 || k = 8 then 1 else if 9 <= k && k < 9 + s.g then 1 else if 9 + 2 * s.g <= k && k < 9 + 2 * s.g + s.n then 1 else 0
(* The pixels are at the point, of the only class that is wanted, and as high as the point. *)
let[@def] ring_number (n : int) (r : int) (k : int) : int = if k = 0 then 2 else if k = 1 then n else if k = 2 then r else if k = 3 || k = 7 || k = 8 || k = 10 then 1 else 0
(* Each image has the first class map. *)
let[@def] series_number (s : sizes) (k : int) : int =
  if k = 0 then 3 else if k = 1 then s.c else if k = 2 || k = 3 then 1 else if 13 + 2 * s.g + 2 * s.n + (times s.c s.n - s.n) + times s.t s.n <= k then 1 else group_number s (k - 4)
let[@def] both_number (s : sizes) (k : int) : int = if k = 0 then 4 else if k < 13 + 4 * s.n then ring_number s.n s.r (k - 1) else group_number s (k - (13 + 4 * s.n))
let[@def] which (kind : int) (s : sizes) (k : int) : int = if kind = 1 then group_number s k else if kind = 2 then ring_number s.n s.r k else if kind = 3 then series_number s k else both_number s k
let[@def] byte_of (v : int) (m : int) : int =
  if m = 0 then Int.Refined.rem v 256 else if m = 1 then Int.Refined.rem (Int.Refined.div v 256) 256 else if m = 2 then Int.Refined.rem (Int.Refined.div v 65_536) 256 else if m = 3 then Int.Refined.div v 16_777_216 else 0
let[@def] says (kind : int) (s : sizes) (i : int) (c : char) : bool = Maps_spec.code_of c = byte_of (which kind s (Int.Refined.div i 8)) (Int.Refined.rem i 8)
let (which_range @ total) (kind : int) (s : {s : sizes | within_limits s}) (k : int) : {u : unit | 0 <= which kind s k && which kind s k <= 10_000_000} =
  within_limits_def s; which_def kind s k; ring_number_def s.n s.r k; group_number_def s k; series_number_def s k; group_number_def s (k - 4); both_number_def s k; ring_number_def s.n s.r (k - 1); group_number_def s (k - (13 + 4 * s.n))
let (made @ total) (kind : int) (s : {s : sizes | within_limits s}) (count_ : {c : int | 0 <= c && c <= 4_000_000_000}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total)
    (t : {t : Number_spec.bytes | Iarray.length t = 8 * count_}) : {b : Number_spec.bytes | Iarray.length b = 8 * count_ && Fill.every (says kind s) b 0 (8 * count_)} =
  Fill.tabulate (says kind s) (8 * count_) (fun i -> let v = which kind s (Int.Refined.div i 8) in ghost_ (which_range kind s (Int.Refined.div i 8); byte_of_def v (Int.Refined.rem i 8));
    let c = letter (byte_of v (Int.Refined.rem i 8)) in ghost_ (says_def kind s i c); c) t
let (byte_told @ total) (kind : int) (s : {s : sizes | within_limits s}) (count_ : {c : int | 0 <= c && c <= 4_000_000_000}) (b : {b : Number_spec.bytes | Iarray.length b = 8 * count_ && Fill.every (says kind s) b 0 (8 * count_)})
    (k : {k : int | 0 <= k && k < count_}) (m : {m : int | 0 <= m && m <= 7}) : {u : unit | Number_spec.at b (8 * k + m) = byte_of (which kind s k) m} =
  let i = 8 * k + m in Fill.every_at (says kind s) b i 0 (8 * count_); Vox_iarray.at_get b i; says_def kind s i (Iarray.Refined.get b i); Number_spec.at_def b i; which_range kind s k; byte_of_def (which kind s k) m;
  let q = Int.Refined.div i 8 in let r = Int.Refined.rem i 8 in let _ : {u : unit | q = k && r = m} = () in ()
let (made_number @ total) (kind : int) (s : {s : sizes | within_limits s}) (count_ : {c : int | 0 <= c && c <= 4_000_000_000}) (b : {b : Number_spec.bytes | Iarray.length b = 8 * count_ && Fill.every (says kind s) b 0 (8 * count_)})
    (k : {k : int | 0 <= k && k < count_}) : {u : unit | let f = Stored b in number f k = which kind s k && count f = count_ && extent f = 8 * count_} =
  let f = byte_told kind s count_ b k in f 0; f 1; f 2; f 3; f 4; f 5; f 6; f 7; let row = Stored b in number_def row k; count_def row; extent_def row; Number_spec.count_def b; Number_spec.number_def b k; Number_spec.eight_def b (8 * k); let v = which kind s k in which_range kind s k;
  let g = byte_of_def v in g 0; g 1; g 2; g 3; g 4; g 5; g 6; g 7

(* A row [f] whose numbers from [from] on are those of question 1 of these sizes. [f] has [more] numbers of the class maps behind the first. *)
let (group_sizes @ total) (s : {s : sizes | within_limits s}) (f : file) (same : ((k : {k : int | 0 <= k && k < 9 + 2 * s.g + s.n}) -> {u : unit | number f k = group_number s k}) @ total) :
    {u : unit | pixels f = s.n && groups f = s.g && images f = s.t && counts_right f && lengths_right f s.g && weights_start f = 9 + 2 * s.g && number f 0 = 1} =
  within_limits_def s; let g = group_number_def s in g 0; g 1; g 2; g 3; same 0; same 1; same 2; same 3; pixels_def f; groups_def f; images_def f; counts_right_def f;
  let rec (lists @ total) (j : {j : int | 0 <= j && j <= s.g}) : {u : unit | lengths_right f j && list_start f j = 9 + s.g + j} =
    lengths_right_def f j; list_start_def f j; if 0 < j then begin same (9 + j - 1); group_number_def s (9 + j - 1); list_length_def f (j - 1); lists (j - 1) end else () [@@decreases let j : int = j in j] in
  lists s.g; weights_start_def f
let (group_accepted @ total) (s : {s : sizes | within_limits s}) (f : {f : file | count f = 9 + 2 * s.g + 2 * s.n + times s.t s.n && extent f = 8 * count f})
    (same : ((k : {k : int | 0 <= k && k < count f}) -> {u : unit | number f k = group_number s k || (fits (number f k) 0 255 true && 9 + 2 * s.g + s.n <= k && k < 9 + 2 * s.g + 2 * s.n)}) @ total) : {u : unit | Layout_laws.accepted f && pixels f = s.n && groups f = s.g && images f = s.t} =
  within_limits_def s; Place_laws.times_told 0 s.n; big_def s.t; big_def s.n; Place_laws.times_told s.t s.n; group_sizes s f (fun k -> same k); let g = group_number_def s in same 4; same 5; same 6; same 7; same 8; g 4; g 5; g 6; g 7; g 8; let w = 9 + 2 * s.g in let all = times s.t s.n in
  classes_start_def f; image_start_def f (images f); image_start_def f 0;
  Row_laws.fit_from f w s.n 1 1_000_000_000_000 false (fun i -> same (w + i); group_number_def s (w + i); fits_def (number f (w + i)) 1 1_000_000_000_000 false);
  Row_laws.fit_from f (w + s.n) s.n 0 255 true (fun i -> same (w + s.n + i); group_number_def s (w + s.n + i); fits_def (number f (w + s.n + i)) 0 255 true);
  Row_laws.fit_from f (9 + s.g) s.g 0 255 false (fun i -> same (9 + s.g + i); group_number_def s (9 + s.g + i); fits_def (number f (9 + s.g + i)) 0 255 false);
  Row_laws.fit_from f (w + 2 * s.n) all (-10_000_000_000_000) 10_000_000_000_000 true (fun i -> same (w + 2 * s.n + i); group_number_def s (w + 2 * s.n + i); fits_def (number f (w + 2 * s.n + i)) (-10_000_000_000_000) 10_000_000_000_000 true);
  limits_right_def f; fits_def 0 (-10_000_000_000_000) 10_000_000_000_000 false; fits_def 0 0 1_000_000 false; fits_def 1 1 1_000_000_000 false; fits_def 1 1 1_000_000_000_000 false; groups_refusal_def f; Layout_laws.accepted_def f
let (ring_accepted @ total) (s : {s : sizes | within_limits s}) (f : {f : file | count f = 12 + 4 * s.n && extent f = 8 * count f}) (same : ((k : {k : int | 0 <= k && k < count f}) -> {u : unit | number f k = ring_number s.n s.r k}) @ total) :
    {u : unit | Ring_code.accepted f && pixels f = s.n && number f 2 = s.r} =
  within_limits_def s; let n = s.n in let g = ring_number_def n s.r in g 0; g 1; g 2; g 3; g 4; g 5; g 6; g 7; g 8; g 9; g 10; same 0; same 1; same 2; same 3; same 4; same 5; same 6; same 7; same 8; same 9; same 10; pixels_def f; asked_for_def f; spots_start_def f;
  let (zero @ total) (a : {a : int | 11 <= a && a <= count f}) (m : {m : int | 0 <= m && m <= count f - a}) (low : {v : int | v <= 0}) (high : {v : int | 0 <= v}) (gaps : bool) : {u : unit | all_fit f a m low high gaps} =
    Row_laws.fit_from f a m low high gaps (fun i -> same (a + i); ring_number_def n s.r (a + i); fits_def (number f (a + i)) low high gaps) in
  zero 12 n (-180_000_000_000) 180_000_000_000 false; zero (12 + n) n (-60_000_000_000) 60_000_000_000 false; zero (12 + 2 * n) n 0 255 true; zero 11 1 0 255 false; zero (12 + 3 * n) n (-100_000) 1_000_000 true;
  is_east_def 0; fits_def 0 (-180_000_000_000) 180_000_000_000 false; fits_def 0 (-60_000_000_000) 60_000_000_000 false; fits_def 1 1 112_000_000 false; fits_def 0 0 10_000_000 false; fits_def 1 1 10_000_000 false; fits_def 0 (-100_000) 1_000_000 true;
  rings_refusal_def f; Ring_code.accepted_def f

(* A code of question 2 is a class for question 1. *)
let (code_class @ total) (r : {r : file | Ring_code.accepted r}) (i : {i : int | 0 <= i && i < pixels r}) : {u : unit | fits (nth (Made_spec.as_classes (codes_from r 0)) i) 0 255 true} =
  Ring_laws.accepted_told r; Ring_laws.shaped_told r; Made_code.class_told r 0 i; Ring_laws.point_told r; let c = point_of r in let p = spot_at r i in Ring_spec.code_def c p; let f = Ring_spec.code c p in Made_spec.as_class_def f; Ring_code.distance_above c p; the_disc c (Ring_spec.distance c p); Circle_laws.is_point_def c;
  fits_def (Made_spec.as_class f) 0 255 true

(* How many numbers a file of a kind has. *)
let[@def] long_file (kind : int) (s : sizes) : int =
  let group = 9 + 2 * s.g + 2 * s.n + times s.t s.n in if kind = 1 then group else if kind = 2 then 12 + 4 * s.n else if kind = 3 then 4 + group + (times s.c s.n - s.n) + s.t else 13 + 4 * s.n + (group - s.n)
let (long_told @ total) (kind : int) (s : {s : sizes | within_limits s}) : {u : unit | 9 <= long_file kind s && long_file kind s <= 4_000_000_000 && s.n <= times s.c s.n && times s.c s.n <= 1_000_000_000 && 0 <= times s.t s.n && times s.t s.n <= 1_000_000_000} =
  within_limits_def s; long_file_def kind s; big_def s.t; big_def s.n; big_def s.c; Place_laws.times_told s.t s.n; Place_laws.times_told s.c s.n; Place_laws.times_less 1 s.c s.n; Place_laws.one_time s.n
let (any_question_about_groups @ total) (s : {s : sizes | within_limits s}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total) (t : {t : Number_spec.bytes | Iarray.length t = 8 * long_file 1 s}) :
    {b : Number_spec.bytes | let f = Stored b in Layout_laws.accepted f && pixels f = s.n && groups f = s.g && images f = s.t} =
  ghost_ (within_limits_def s; long_told 1 s; long_file_def 1 s); let count_ = long_file 1 s in let b = made 1 s count_ letter t in ghost_ (made_number 1 s count_ b 0; group_accepted s (Stored b) (fun k -> made_number 1 s count_ b k; which_def 1 s k)); b
let (any_question_about_rings @ total) (s : {s : sizes | within_limits s}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total) (t : {t : Number_spec.bytes | Iarray.length t = 8 * long_file 2 s}) :
    {b : Number_spec.bytes | let f = Stored b in Ring_code.accepted f && pixels f = s.n && number f 2 = s.r} =
  ghost_ (within_limits_def s; long_told 2 s; long_file_def 2 s); let count_ = long_file 2 s in let b = made 2 s count_ letter t in ghost_ (made_number 2 s count_ b 0; ring_accepted s (Stored b) (fun k -> made_number 2 s count_ b k; which_def 2 s k)); b
let (any_series @ total) (s : {s : sizes | within_limits s}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total) (t : {t : Number_spec.bytes | Iarray.length t = 8 * long_file 3 s}) :
    {b : Number_spec.bytes | let f = Stored b in let q = Made_spec.inner f in Series_laws.accepted_series f && pixels q = s.n && groups q = s.g && images q = s.t && Made_spec.maps f = s.c} =
  ghost_ (within_limits_def s; long_told 3 s; long_file_def 3 s); let count_ = long_file 3 s in let b = made 3 s count_ letter t in
  ghost_ (
    let f = Stored b in let q = Made_spec.inner f in let n = s.n in let all = times s.c n in let v = times s.t n in let start = 9 + 2 * s.g + n in
    let (is @ total) (k : {k : int | 0 <= k && k < count_}) : {u : unit | number f k = series_number s k && count f = count_ && extent f = 8 * count_} = made_number 3 s count_ b k; which_def 3 s k in
    let (is_inner @ total) (k : {k : int | 0 <= k && k < count_ - 4}) : {u : unit | number q k = (if start + all + v <= k then 1 else group_number s k)} = is (4 + k); series_number_def s (4 + k); Series_laws.inner_told f k in
    is 0; is 1; is 2; is 3; is 4; series_number_def s 0; series_number_def s 1; series_number_def s 2; series_number_def s 3; Series_laws.inner_told f 0; group_sizes s q (fun k -> is_inner k); is_inner 0; group_number_def s 0; big_def s.c; big_def n;
    Series_laws.sized_def f; Made_spec.maps_start_def f; Made_spec.names_start_def f; Series_laws.in_shape_def f; Series_laws.map_numbers f 0 0; Place_laws.times_told 0 n; let p = Made_spec.with_map f 0 in
    group_accepted s p (fun k -> Series_laws.map_numbers f 0 k; group_number_def s k; (if k < start then is_inner k else if k < start + n then begin is_inner k; () end else begin let j = start + all + (k - start - n) in is_inner j; group_number_def s j end));
    Row_laws.fit_from q start all 0 255 true (fun i -> is_inner (start + i); group_number_def s (start + i); fits_def (number q (start + i)) 0 255 true);
    Row_laws.fit_from q (start + all + v) s.t 1 s.c false (fun i -> is_inner (start + all + v + i); fits_def (number q (start + all + v + i)) 1 s.c false);
    Layout_laws.accepted_def p; fits_def 1 1 1_000_000_000 false; fits_def 1 1 1_000_000_000_000 false; Made_spec.series_refusal_def f; Series_laws.accepted_series_def f);
  b
let (any_question_about_both @ total) (s : {s : sizes | within_limits s}) (letter : ((v : {v : int | 0 <= v && v <= 255}) -> {c : char | Maps_spec.code_of c = v}) @ total) (t : {t : Number_spec.bytes | Iarray.length t = 8 * long_file 4 s}) :
    {b : Number_spec.bytes | let f = Stored b in let q = Made_spec.behind_rings f in Both_laws.accepted_both f && pixels q = s.n && groups q = s.g && images q = s.t && number f 3 = s.r} =
  ghost_ (within_limits_def s; long_told 4 s; long_file_def 4 s); let count_ = long_file 4 s in let b = made 4 s count_ letter t in
  ghost_ (
    let f = Stored b in let r = Made_spec.ring_row f in let q = Made_spec.behind_rings f in let n = s.n in let v = times s.t n in let start = 9 + 2 * s.g + n in let long_ = 12 + 4 * n in
    let (is @ total) (k : {k : int | 0 <= k && k < count_}) : {u : unit | number f k = both_number s k && count f = count_ && extent f = 8 * count_} = made_number 4 s count_ b k; which_def 4 s k in
    is 0; is 1; is 2; is 3; is 4; both_number_def s 0; both_number_def s 1; both_number_def s 2; both_number_def s 3; both_number_def s 4; let o = ring_number_def n s.r in o 0; o 1; o 2; o 3; Both_laws.parts_told f;
    let a = Cut (f, 1, count_ - 1) in Row_laws.cut_told f 1 (count_ - 1) 1; Row_laws.cut_told f 1 (count_ - 1) 3; pixels_def a; asked_for_def a; spots_start_def a; Made_spec.ring_long_def a; Made_spec.ring_row_def f; Row_laws.cut_told f 1 long_ 0; extent_def r;
    ring_accepted s r (fun k -> is (1 + k); both_number_def s (1 + k); Row_laws.cut_told f 1 long_ k);
    let from = 1 + long_ in let rest = count_ - from in Made_spec.behind_rings_def f;
    let (is_group @ total) (k : {k : int | 0 <= k && k < rest}) : {u : unit | number q k = group_number s k} = is (from + k); both_number_def s (from + k); Row_laws.cut_told f from rest k in
    is_group 0; group_number_def s 0; group_sizes s q (fun k -> is_group k); Ring_laws.accepted_told r; Ring_laws.shaped_told r; Ring_code.accepted_def r; Both_laws.fitting_def f; Both_laws.row_told f;
    let g = Made_spec.with_codes f in let l = Made_spec.as_classes (codes_from r 0) in Both_laws.codes_long r 0; count_def (Given l); Made_spec.with_codes_def f; Row_laws.around_def q start (Given l) start v; Row_laws.around_told q start (Given l) start v 0;
    group_accepted s g (fun k -> Row_laws.around_told q start (Given l) start v k; group_number_def s k; (if k < start then is_group k else if k < start + n then begin code_class r (k - start); number_def (Given l) (k - start) end else begin is_group (k - n); group_number_def s (k - n) end));
    Layout_laws.accepted_def g; Made_spec.both_refusal_def f; Both_laws.accepted_both_def f);
  b
