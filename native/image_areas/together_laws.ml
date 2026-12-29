(* What a reader of questions 3 and 4 would expect: their figures are those of question 1, and the classes of question 4 are the answer of question 2. *)
open File_spec
open Group_spec
open Asked_spec
open Made_spec

(* {1 Rings with their groups} *)

(* Question 4 has the answer of question 1 to the row in which the classes are the answer of question 2, and all other numbers are those of the file. *)
let (rings_then_groups @ total) (b : {b : file | Both_laws.accepted_both b && number b 0 = 4}) :
    {u : unit | let r = ring_row b in let q = behind_rings b in let g = with_codes b in let n = pixels r in fields b === fields g && fields r === Pixel_spec.Number 0Z :: codes_from r 0 && pixels g = n && pixels q = n && weights_start g = weights_start q && classes_start g = weights_start q + n && count g = count q + n} =
  let r = ring_row b in let q = behind_rings b in let g = with_codes b in Both_laws.both_accepted b; Both_laws.accepted_both_def b; let d = asks_def in d b 1 9; d b 2 11; d b 3 13; d b 4 12; d r 1 9; d r 2 11; d g 1 9; refusal_def b; refusal_def r; refusal_def g; fields_def b; fields_def r; fields_def g;
  Layout_laws.accepted_def g; Ring_code.accepted_def r; Both_laws.fitting_def b; Both_laws.row_told b; Both_laws.parts_told b; Place_laws.measured_told q; Place_laws.counts_told q; Place_laws.times_told (images q) (pixels q); File_laws.extent_told b; counts_right_def q; Place_laws.measured_def q;
  let s = weights_start q + pixels q in let v = times (images q) (pixels q) in let l = as_classes (codes_from r 0) in Ring_laws.accepted_told r; Ring_laws.shaped_told r; Both_laws.codes_long r 0; count_def (Given l); with_codes_def b; Row_laws.around_def q s (Given l) s v;
  let t = Row_laws.around_told q s (Given l) s v in t 1; t 2; t 3; pixels_def g; groups_def g; images_def g; pixels_def q; groups_def q; images_def q;
  Row_laws.lists_same g q (groups q) (fun k -> Row_laws.around_told q s (Given l) s v k); weights_start_def g; weights_start_def q; classes_start_def g
let (its_numbers @ total) (b : {b : file | Both_laws.accepted_both b && number b 0 = 4}) (k : int) :
    {u : unit | let r = ring_row b in let q = behind_rings b in let g = with_codes b in let s = classes_start g in let n = pixels r in
      number g k = (if s <= k && k < s + n then as_class (Ring_spec.code (point_of r) (spot_at r (k - s))) else number q (if k < s then k else k - n))} =
  let r = ring_row b in let q = behind_rings b in rings_then_groups b; Both_laws.both_accepted b; Both_laws.fitting_def b; Both_laws.row_told b; Both_laws.parts_told b; Place_laws.measured_told q; Place_laws.counts_told q; Place_laws.times_told (images q) (pixels q); File_laws.extent_told b;
  let s = weights_start q + pixels q in let v = times (images q) (pixels q) in let l = as_classes (codes_from r 0) in Ring_laws.accepted_told r; Ring_laws.shaped_told r; Both_laws.codes_long r 0; count_def (Given l); with_codes_def b; Row_laws.around_def q s (Given l) s v; Row_laws.around_told q s (Given l) s v k;
  number_def q k; number_def q (k - pixels r); if s <= k && k < s + pixels r then begin number_def (Given l) (k - s); Made_code.class_told r 0 (k - s) end else ()

(* {1 A series} *)

(* Figure [k] of a list. *)
let[@def] rec figure (l : Pixel_spec.field list) (k : int) : Pixel_spec.field option = match l with [] -> None | f :: later -> if k = 0 then Some f else figure later (k - 1)
let (five_first @ total) (v : Pixel_spec.field) (w : Pixel_spec.field) (x : Pixel_spec.field) (y : Pixel_spec.field) (z : Pixel_spec.field) (rest : Pixel_spec.field list) (k : {k : int | 0 <= k}) :
    {u : unit | figure (v :: w :: x :: y :: z :: rest) k === (if k = 0 then Some v else if k = 1 then Some w else if k = 2 then Some x else if k = 3 then Some y else if k = 4 then Some z else figure rest (k - 5))} =
  figure_def (v :: w :: x :: y :: z :: rest) k; figure_def (w :: x :: y :: z :: rest) (k - 1); figure_def (x :: y :: z :: rest) (k - 2); figure_def (y :: z :: rest) (k - 3); figure_def (z :: rest) (k - 4)
(* The five figures of group [j] in image [t] of a question 1. *)
let[@def] five (p : file) (j : int) (t : int) : Pixel_spec.field list = image_fields (big (number p 6)) (big (number p 7)) (big (number p 8)) (big (pixels p)) (tally_of (group_of p j) (pixels_from p t 0)) []
let (five_told @ total) (p : file) (j : int) (t : int) (rest : Pixel_spec.field list) (k : {k : int | 0 <= k}) :
    {u : unit | figure (image_fields (big (number p 6)) (big (number p 7)) (big (number p 8)) (big (pixels p)) (tally_of (group_of p j) (pixels_from p t 0)) rest) k === (if k < 5 then figure (five p j t) k else figure rest (k - 5))} =
  let least = big (number p 6) in let a = big (number p 7) in let b = big (number p 8) in let n = big (pixels p) in let u = tally_of (group_of p j) (pixels_from p t 0) in five_def p j t; image_fields_def least a b n u rest; image_fields_def least a b n u [];
  match five p j t with [ v; w; x; y; z ] -> five_first v w x y z rest k; five_first v w x y z [] k | _ -> ()
let rec (in_images @ total) (p : file) (j : int) (from : {f : int | 0 <= f && f <= images p}) (t : {t : int | from <= t && t < images p && images p <= 1_000}) (e : {e : int | 0 <= e && e < 5}) (rest : Pixel_spec.field list) :
    {u : unit | figure (images_answer p j from rest) (5 * (t - from) + e) === figure (five p j t) e} =
  images_answer_def p j from rest; let k = 5 * (t - from) + e in five_told p j from (images_answer p j (from + 1) rest) k; if from < t then in_images p j (from + 1) t e rest else ()
[@@decreases let t : int = t in let from : int = from in if from < t then t - from else 0]
let rec (behind_images @ total) (p : file) (j : int) (from : {f : int | 0 <= f && f <= images p && images p <= 1_000}) (k : {k : int | 5 * (images p - from) <= k}) (rest : Pixel_spec.field list) :
    {u : unit | figure (images_answer p j from rest) k === figure rest (k - 5 * (images p - from))} =
  images_answer_def p j from rest; if from < images p then begin five_told p j from (images_answer p j (from + 1) rest) k; behind_images p j (from + 1) (k - 5) rest end else ()
[@@decreases let n : int = images p in let from : int = from in if from < n then n - from else 0]
let rec (in_all_images @ total) (p : {p : file | 0 <= images p && images p <= 1_000 && 1 <= groups p && groups p <= 300}) (from : {f : int | 0 <= f}) (more : {m : int | 0 <= m && m < groups p - from}) (t : {t : int | 0 <= t && t < images p}) (e : {e : int | 0 <= e && e < 5}) :
    {u : unit | figure (all_images p from) (5 * (times more (images p) + t) + e) === figure (five p (from + more) t) e} =
  all_images_def p from; let n = images p in let rest = all_images p (from + 1) in
  Place_laws.times_told more n; Place_laws.one_time n;
  if more = 0 then in_images p from 0 t e rest
  else begin Place_laws.times_less 1 more n; let k = 5 * (times more n + t) + e in behind_images p from 0 k rest; in_all_images p (from + 1) (more - 1) t e end
[@@decreases let more : int = more in if 0 < more then more else 0]
let rec (in_image_groups @ total) (p : {p : file | 1 <= groups p && groups p <= 300}) (t : int) (from : {f : int | 0 <= f}) (j : {j : int | from <= j && j < groups p}) (e : {e : int | 0 <= e && e < 5}) (rest : Pixel_spec.field list) :
    {u : unit | figure (image_groups p t from rest) (5 * (j - from) + e) === figure (five p j t) e} =
  image_groups_def p t from rest; let k = 5 * (j - from) + e in five_told p from t (image_groups p t (from + 1) rest) k; if from < j then in_image_groups p t (from + 1) j e rest else ()
[@@decreases let j : int = j in let from : int = from in if from < j then j - from else 0]
(* The figures of image [t] in a series are the figures that question 1 gives for this image with the class map that the image names. *)
let (series_is_question_1 @ total) (b : {b : file | Series_laws.accepted_series b}) (t : {t : int | 0 <= t && t < images (inner b)}) (j : {j : int | 0 <= j && j < groups (inner b)}) (e : {e : int | 0 <= e && e < 5}) (rest : Pixel_spec.field list) :
    {u : unit | let p = with_map b (map_of b t) in Layout_laws.accepted p && images p = images (inner b) && figure (image_groups p t 0 rest) (5 * j + e) === figure (all_images p 0) (5 * (times j (images p) + t) + e)} =
  Series_laws.name_told b t; let c = map_of b t in Series_laws.row_told b c; let p = with_map b c in Series_laws.series_accepted b; Series_laws.shape_told b; Series_laws.sized_told b; Series_laws.map_starts b c; in_image_groups p t 0 j e rest; in_all_images p 0 j t e
(* All class maps are about the same area. *)
let rec (same_area @ total) (b : {b : file | Series_laws.accepted_series b}) (c : {c : int | 0 <= c && c < maps b}) (d : {d : int | 0 <= d && d < maps b}) (i : {i : int | 0 <= i}) :
    {u : unit | Bigint.equal (weights (pixels_from (with_map b c) (-1) i)) (weights (pixels_from (with_map b d) (-1) i))} =
  Series_laws.series_accepted b; Series_laws.shape_told b; Series_laws.sized_told b; Series_laws.map_starts b c; Series_laws.map_starts b d; let p = with_map b c in let o = with_map b d in pixels_from_def p (-1) i; pixels_from_def o (-1) i; weights_def (pixels_from p (-1) i); weights_def (pixels_from o (-1) i);
  if i < pixels p then begin pixel_at_def p (-1) i; pixel_at_def o (-1) i; let k = weights_start p + i in Series_laws.map_numbers b c k; Series_laws.map_numbers b d k; same_area b c d (i + 1) end else ()
[@@decreases let i : int = i in let n : int = pixels (inner b) in if 0 <= i && i < n then n - i else 0]

(* {1 The class maps of a series}  Where the figures of a map stand in the answer, and that they are those of question 1 about this map. *)

let[@def] map_long (g : int) : int = 1 + 4 * g
(* The place of the first figure of class map [c], counted from 0, when there are [g] groups. Before it stand the 0, n and W. *)
let[@def] map_place (g : int) (c : int) : int = 3 + times c (map_long g)
let (four_first @ total) (v : Pixel_spec.field) (w : Pixel_spec.field) (x : Pixel_spec.field) (y : Pixel_spec.field) (rest : Pixel_spec.field list) (k : {k : int | 0 <= k}) :
    {u : unit | figure (v :: w :: x :: y :: rest) k === (if k = 0 then Some v else if k = 1 then Some w else if k = 2 then Some x else if k = 3 then Some y else figure rest (k - 4))} =
  figure_def (v :: w :: x :: y :: rest) k; figure_def (w :: x :: y :: rest) (k - 1); figure_def (x :: y :: rest) (k - 2); figure_def (y :: rest) (k - 3)
(* m, S and the share of group [j] in a question 1. *)
let[@def] three (p : file) (j : int) : Pixel_spec.field list = let l = pixels_from p (-1) 0 in group_fields (big (pixels p)) (weights l) (tally_of (group_of p j) l) []
let[@def] sum_of (p : file) (j : int) : Bigint.t = (tally_of (group_of p j) (pixels_from p (-1) 0)).s
let (three_told @ total) (p : file) (j : int) (rest : Pixel_spec.field list) (k : {k : int | 0 <= k}) :
    {u : unit | let l = pixels_from p (-1) 0 in figure (group_fields (big (pixels p)) (weights l) (tally_of (group_of p j) l) rest) k === (if k < 3 then figure (three p j) k else figure rest (k - 3)) && figure (three p j) 1 === Some (Pixel_spec.Number (sum_of p j))} =
  let l = pixels_from p (-1) 0 in let n = big (pixels p) in let w = weights l in let u = tally_of (group_of p j) l in three_def p j; sum_of_def p j; group_fields_def n w u rest; group_fields_def n w u [];
  match three p j with
  | [ x; y; z ] ->
    let more = [ x; y; z ] in figure_def (x :: y :: z :: rest) k; figure_def (y :: z :: rest) (k - 1); figure_def (z :: rest) (k - 2);
    figure_def more k; figure_def [ y; z ] (k - 1); figure_def [ z ] (k - 2); figure_def more 1; figure_def [ y; z ] 0
  | _ -> ()
let rec (in_groups @ total) (p : {p : file | groups p <= 300}) (whole : {w : Bigint.t | w === weights (pixels_from p (-1) 0)}) (from : {f : int | 0 <= f}) (j : {j : int | from <= j && j < groups p}) (e : {e : int | 0 <= e && e < 3}) (rest : Pixel_spec.field list) :
    {u : unit | figure (groups_answer p whole from rest) (3 * (j - from) + e) === figure (three p j) e} =
  groups_answer_def p whole from rest; three_told p from (groups_answer p whole (from + 1) rest) (3 * (j - from) + e); if from < j then in_groups p whole (from + 1) j e rest else ()
[@@decreases let j : int = j in let from : int = from in if from < j then j - from else 0]
let[@def] fourth (b : file) (p : file) (j : int) (e : int) : Pixel_spec.field option = if e < 3 then figure (three p j) e else Some (Pixel_spec.Number (in_unit b (sum_of p j)))
let (four_told @ total) (b : file) (p : {p : file | groups p <= 300}) (j : {j : int | 0 <= j && j < groups p}) (rest : Pixel_spec.field list) (k : {k : int | 0 <= k}) :
    {u : unit | figure (map_groups b p j rest) k === (if k < 4 then fourth b p j k else figure (map_groups b p (j + 1) rest) (k - 4))} =
  map_groups_def b p j rest; let more = map_groups b p (j + 1) rest in let s = Pixel_spec.Number (in_unit b (sum_of p j)) in sum_of_def p j; three_told p j (s :: more) k; fourth_def b p j k; figure_def (s :: more) (k - 3)
let rec (in_map @ total) (b : file) (p : {p : file | groups p <= 300}) (from : {f : int | 0 <= f}) (j : {j : int | from <= j && j < groups p}) (e : {e : int | 0 <= e && e < 4}) (rest : Pixel_spec.field list) :
    {u : unit | figure (map_groups b p from rest) (4 * (j - from) + e) === fourth b p j e} =
  four_told b p from rest (4 * (j - from) + e); if from < j then in_map b p (from + 1) j e rest else ()
[@@decreases let j : int = j in let from : int = from in if from < j then j - from else 0]
let rec (behind_map @ total) (b : file) (p : {p : file | groups p <= 300}) (from : {f : int | 0 <= f && f <= groups p}) (k : {k : int | 4 * (groups p - from) <= k}) (rest : Pixel_spec.field list) :
    {u : unit | figure (map_groups b p from rest) k === figure rest (k - 4 * (groups p - from))} =
  if from < groups p then begin four_told b p from rest k; behind_map b p (from + 1) (k - 4) rest end else map_groups_def b p from rest
[@@decreases let n : int = groups p in let from : int = from in if from < n then n - from else 0]
let[@def] open_of (p : file) : Bigint.t = weights (without_class (pixels_from p (-1) 0))
(* Figure [k] of class map [c]: the weight without a class, and then four for each group. *)
let rec (in_maps @ total) (b : {b : file | Series_laws.accepted_series b}) (from : {f : int | 0 <= f}) (c : {c : int | from <= c && c < maps b}) (j : {j : int | 0 <= j && j < groups (inner b)}) (e : {e : int | 0 <= e && e < 4}) (rest : Pixel_spec.field list) :
    {u : unit | let p = with_map b c in let at = times (c - from) (map_long (groups (inner b))) in
      figure (all_maps b from rest) at === Some (Pixel_spec.Number (open_of p)) && figure (all_maps b from rest) (at + 1 + 4 * j + e) === fourth b p j e} =
  Series_laws.series_accepted b; Series_laws.shape_told b; Series_laws.sized_told b; Series_laws.map_starts b from; Series_laws.map_starts b c;
  let g = groups (inner b) in let w = map_long g in map_long_def g; let at = times (c - from) w in all_maps_def b from rest; let p = with_map b from in let later = all_maps b (from + 1) rest in let own = map_groups b p 0 later in open_of_def p;
  let l = Pixel_spec.Number (open_of p) :: own in figure_def l at; figure_def l (at + 1 + 4 * j + e); Place_laws.times_told (c - from) w; Place_laws.one_time w; times_def 0 w;
  if from < c then begin Place_laws.times_less 1 (c - from) w; behind_map b p 0 (at - 1) later; behind_map b p 0 (at + 4 * j + e) later; in_maps b (from + 1) c j e rest end else in_map b p 0 j e later
[@@decreases let c : int = c in let from : int = from in if from < c then c - from else 0]
let rec (same_size @ total) (b : {b : file | Series_laws.accepted_series b}) (c : {c : int | 0 <= c && c < maps b}) (i : {i : int | 0 <= i}) :
    {u : unit | size (pixels_from (with_map b c) (-1) i) === size (pixels_from (with_map b 0) (-1) i)} =
  Series_laws.series_accepted b; Series_laws.shape_told b; Series_laws.sized_told b; Series_laws.map_starts b c; Series_laws.map_starts b 0; let p = with_map b c in let o = with_map b 0 in pixels_from_def p (-1) i; pixels_from_def o (-1) i; size_def (pixels_from p (-1) i); size_def (pixels_from o (-1) i);
  if i < pixels p then same_size b c (i + 1) else ()
[@@decreases let i : int = i in let n : int = pixels (inner b) in if 0 <= i && i < n then n - i else 0]
(* The answers from their front: behind the 0 and the area stand the groups, and behind the 0, n and W of a series its class maps. *)
let (answer_told @ total) (p : {p : file | Layout_laws.accepted p}) (k : {k : int | 0 <= k}) :
    {u : unit | let l = pixels_from p (-1) 0 in figure (fields p) k === (if k = 0 then Some (Pixel_spec.Number 0Z) else if k = 1 then Some (Pixel_spec.Number (size l)) else if k = 2 then Some (Pixel_spec.Number (weights l)) else if k = 3 then Some (Pixel_spec.Number (open_of p))
      else figure (groups_answer p (weights l) 0 (all_images p 0)) (k - 4))} =
  Layout_laws.accepted_def p; asks_def p 1 9; refusal_def p; fields_def p; groups_fields_def p; let l = pixels_from p (-1) 0 in let more = groups_answer p (weights l) 0 (all_images p 0) in area_fields_def l more; open_of_def p;
  four_first (Pixel_spec.Number 0Z) (Pixel_spec.Number (size l)) (Pixel_spec.Number (weights l)) (Pixel_spec.Number (open_of p)) more k
let (series_told @ total) (b : {b : file | Series_laws.accepted_series b && number b 0 = 3}) (k : {k : int | 0 <= k}) :
    {u : unit | let l = pixels_from (with_map b 0) (-1) 0 in figure (fields b) k === (if k = 0 then Some (Pixel_spec.Number 0Z) else if k = 1 then Some (Pixel_spec.Number (size l)) else if k = 2 then Some (Pixel_spec.Number (weights l)) else figure (all_maps b 0 (series b 0)) (k - 3))} =
  Series_laws.accepted_series_def b; Series_laws.series_accepted b; Series_laws.shape_told b; Series_laws.sized_told b; Series_laws.inner_told b 0; asks_def b 1 9; asks_def b 2 11; asks_def b 3 13; refusal_def b; fields_def b; series_fields_def b;
  let l = pixels_from (with_map b 0) (-1) 0 in let more = all_maps b 0 (series b 0) in
  figure_def (Pixel_spec.Number 0Z :: Pixel_spec.Number (size l) :: Pixel_spec.Number (weights l) :: more) k; figure_def (Pixel_spec.Number (size l) :: Pixel_spec.Number (weights l) :: more) (k - 1); figure_def (Pixel_spec.Number (weights l) :: more) (k - 2)
(* In the answer to a series, also to one without an image: n, W and, for each class map, the weight without a class and the m, S and share of each group are what question 1
   answers about this map. S' is the exact S in the other unit, rounded once. *)
let (maps_are_question_1 @ total) (b : {b : file | Series_laws.accepted_series b && number b 0 = 3}) (c : {c : int | 0 <= c && c < maps b}) (j : {j : int | 0 <= j && j < groups (inner b)}) (e : {e : int | 0 <= e && e < 3}) :
    {u : unit | let p = with_map b c in let g = groups (inner b) in let at = map_place g c in let s = sum_of p j in Layout_laws.accepted p && figure (fields p) 0 === Some (Pixel_spec.Number 0Z) && figure (fields b) 0 === Some (Pixel_spec.Number 0Z)
      && figure (fields b) 1 === figure (fields p) 1 && figure (fields b) 2 === figure (fields p) 2 && figure (fields b) at === figure (fields p) 3
      && figure (fields b) (at + 1 + 4 * j + e) === figure (fields p) (4 + 3 * j + e)
      && figure (fields p) (4 + 3 * j + 1) === Some (Pixel_spec.Number s) && figure (fields b) (at + 1 + 4 * j + 3) === Some (Pixel_spec.Number (in_unit b s))} =
  Series_laws.series_accepted b; Series_laws.shape_told b; Series_laws.sized_told b; Series_laws.map_starts b c; Series_laws.map_starts b 0; Series_laws.row_told b c; Series_laws.row_told b 0; let p = with_map b c in let g = groups (inner b) in map_long_def g; let w = map_long g in let at = map_place g c in map_place_def g c; Place_laws.times_told c w;
  let l = pixels_from p (-1) 0 in let more = all_images p 0 in answer_told p 0; answer_told p 1; answer_told p 2; answer_told p 3; answer_told p (4 + 3 * j + e); answer_told p (4 + 3 * j + 1); in_groups p (weights l) 0 j e more; in_groups p (weights l) 0 j 1 more; three_told p j [] 1;
  series_told b 0; series_told b 1; series_told b 2; series_told b at; series_told b (at + 1 + 4 * j + e); series_told b (at + 1 + 4 * j + 3); in_maps b 0 c j e (series b 0); in_maps b 0 c j 3 (series b 0); fourth_def b p j e; fourth_def b p j 3; same_size b c 0; same_area b c 0 0
