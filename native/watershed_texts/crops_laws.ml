(* Section 17, entry 304: the answer of crops_spec.ml is right by crops_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Crops_spec
open Plain
open Rows_plain
open Grid_plain
open Crops_plain
open Place_laws
open Rows_laws
open Grid_laws

(* {1 A year} *)

let (kept_is @ total) (l : word list) (p : t) (r : t) (c : {c : cell | is_at l p c}) (y : cell) (o : {o : t | is_at l o y && (r <> 0Z || (c.why = 0Z && y.why = 0Z))}) :
    {u : unit | let e = { x = kept r c; y } in gap_of e = r && (r <> 0Z || (num e.x = number_at l p && num e.y = number_at l o))} =
  let e = { x = kept r c; y } in kept_def r c; missing_def r; gap_of_def e; num_is l p c; num_is l o y
let (field_is @ total) (l : word list) (p : t) (y : t) (a : {a : cell | is_at l (p + 6Z * y - 4Z) a}) (b : {b : cell | is_at l (p + 6Z * y - 2Z) b}) (c : {c : cell | is_at l (p + 6Z * y) c}) (d : {d : cell | is_at l p d}) :
    {u : unit | let f = field_at l p y in let r = first_missing [ a; b; c; d ] in let e1 = { x = kept r a; y = d } in let e2 = { x = kept r b; y = d } in let e3 = { x = kept r c; y = d } in
      gap_of e1 = f.no_field && gap_of e2 = f.no_field && gap_of e3 = f.no_field && (f.no_field <> 0Z || (num e1.x = f.once_ && num e2.x = f.twice && num e3.x = f.thrice && num d = f.all_land))} =
  let q = p + 6Z * y in field_at_def l p y; let r = first_missing [ a; b; c; d ] in first_missing_def [ a; b; c; d ]; first_missing_def [ b; c; d ]; first_missing_def [ c; d ]; first_missing_def [ d ]; first_missing_def [];
  num_is l (q - 4Z) a; num_is l (q - 2Z) b; num_is l q c; num_is l p d; or_else_def (why l q) (why l p); or_else_def (why l (q - 2Z)) (or_else (why l q) (why l p)); or_else_def (why l (q - 4Z)) (or_else (why l (q - 2Z)) (or_else (why l q) (why l p)));
  kept_is l (q - 4Z) r a d p; kept_is l (q - 2Z) r b d p; kept_is l q r c d p
let[@def transparent] pairs_sum (e : pair list) (what : t) (f : field list) : bool = used_pairs e = used_fields f && first_gap_of e = first_no_field f && x_sum e = land_total what f && y_sum e = land_total 0Z f && (match e, f with [], [] -> true | _ :: _, _ :: _ -> true | _ -> false)
let rec (fields_are @ total) (l : word list) (p : t) (y : t) (n : t) (a : {a : cell list | in_column l (p + 6Z * y - 4Z) (crops_size l) n a}) (b : {b : cell list | in_column l (p + 6Z * y - 2Z) (crops_size l) n b})
    (c : {c : cell list | in_column l (p + 6Z * y) (crops_size l) n c}) (d : {d : cell list | in_column l p (crops_size l) n d}) :
    {u : unit | let e = crops_of a b c d in let f = fields l p y n in pairs_sum e.one 1Z f && pairs_sum e.two 2Z f && pairs_sum e.three 3Z f && 0Z <= used_fields f} =
  let s = crops_size l in let q = p + 6Z * y in in_column_def l (q - 4Z) s n a; in_column_def l (q - 2Z) s n b; in_column_def l q s n c; in_column_def l p s n d; crops_of_def a b c d; let f = fields l p y n in fields_def l p y n;
  let e = crops_of a b c d in used_pairs_def e.one; used_pairs_def e.two; used_pairs_def e.three; first_gap_of_def e.one; first_gap_of_def e.two; first_gap_of_def e.three; x_sum_def e.one; x_sum_def e.two; x_sum_def e.three; y_sum_def e.one; y_sum_def e.two; y_sum_def e.three;
  used_fields_def f; first_no_field_def f; land_total_def 0Z f; land_total_def 1Z f; land_total_def 2Z f; land_total_def 3Z f; one_if_def true; one_if_def false; flag_def true; flag_def false;
  match a, b, c, d with
  | a0 :: a, b0 :: b, c0 :: c, d0 :: d ->
    let h = field_at l p y in field_is l p y a0 b0 c0 d0; land_of_def 0Z h; land_of_def 1Z h; land_of_def 2Z h; land_of_def 3Z h; let p' = p + s in fields_are l p' y (n - 1Z) a b c d; or_else_def h.no_field (first_no_field (fields l p' y (n - 1Z)))
  | _ -> ()
let (crop_share_put @ total) (gaps : t) (e : pair list) (what : t) (f : {f : field list | pairs_sum e what f && 0Z <= used_fields f}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put (crop_share gaps e) r) (Figure (fields_reason gaps f, 1_000_000Z * land_total what f, land_total 0Z f) :: items) && (ratio_of gaps e).lack = fields_reason gaps f && (fields_reason gaps f <> 0Z || 0Z < land_total 0Z f)} =
  crop_share_def gaps e; ratio_of_def gaps e; let w = why_pairs gaps e in answered_is w (0Z < y_sum e) (x_sum e) (y_sum e); why_pairs_def gaps e; fields_reason_def gaps f; let all = land_total 0Z f in no_answer_if_def (all <= 0Z); or_else_def w (no_answer_if (all <= 0Z));
  rounded_put 1_000_000Z (ratio_of gaps e) (fields_reason gaps f) (land_total what f) all r items

type crop_line = { l : word list; c : cell list; w : t; y : t; size : t }
let[@def] is_crops (q : crop_line) : bool @ ghost = ghost_ (
  let l = q.l in stand l 9Z q.c && q.w = number_at l 2Z && q.y = number_at l 3Z && 1Z <= q.y && 1Z <= q.w && q.size = 1Z + 3Z * q.y && count q.c = q.size * q.w)
let (crop_sizes @ total) (q : {q : crop_line | is_crops q}) : {u : unit | crops_size q.l = 2Z * q.size && q.size <= count q.c && count q.c = q.size + q.size * (q.w - 1Z)} =
  is_crops_def q; crops_size_def q.l; watershed_size_def q.l 1Z 3Z; one_less q.size q.w; not_less q.size (q.w - 1Z)
let rec (crop_years_put @ total) (q : {q : crop_line | is_crops q}) (y : {y : t | 1Z <= y}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put_crop_years (number_at q.l 4Z) q.size q.w q.y y q.c r) (crop_items q.l y items)} =
  is_crops_def q; crop_sizes q; let l = q.l in let gaps = number_at l 4Z in put_crop_years_def gaps q.size q.w q.y y q.c r; crop_items_def l y items;
  if q.y < y then () else begin
    crop_years_put q (y + 1Z) r items; let b = 3Z * (y - 1Z) in let c1 = pick (b + 1Z) q.size q.w q.c in let c2 = pick (b + 2Z) q.size q.w q.c in let c3 = pick (b + 3Z) q.size q.w q.c in
    pick_stands l 9Z (b + 1Z) q.size q.w q.c; pick_stands l 9Z (b + 2Z) q.size q.w q.c; pick_stands l 9Z (b + 3Z) q.size q.w q.c;
    let land_ = pick 0Z q.size q.w q.c in pick_stands l 9Z 0Z q.size q.w q.c; fields_are l 9Z y q.w c1 c2 c3 land_;
    let e = crops_of c1 c2 c3 land_ in let f = fields l 9Z y q.w in let all = land_total 0Z f in let why_ = fields_reason gaps f in
    let r4 = put_crop_years gaps q.size q.w q.y (y + 1Z) q.c r in let i4 = crop_items l (y + 1Z) items in crop_share_put gaps e.one 1Z f r4 i4; rest_of_def gaps e; unused_land_def f; let rest = rest_of gaps e in
    rounded_put 1_000_000Z rest why_ (unused_land f) all r4 i4; let r3 = put (rounded 1_000_000Z rest) r4 in let i3 = Figure (why_, 1_000_000Z * unused_land f, all) :: i4 in crop_share_put gaps e.three 3Z f r3 i3;
    let r2 = put (crop_share gaps e.three) r3 in let i2 = Figure (why_, 1_000_000Z * land_total 3Z f, all) :: i3 in crop_share_put gaps e.two 2Z f r2 i2;
    crop_share_put gaps e.one 1Z f (put (crop_share gaps e.two) r2) (Figure (why_, 1_000_000Z * land_total 2Z f, all) :: i2) end
[@@decreases if q.y < y then 0Z else q.y - y + 1Z]

(* {1 The classes} *)

let (grade_is @ total) (l : word list) (p : t) (two : {c : cell list | in_column l (p + 4Z) 6Z (number_at l 3Z) c}) (land_ : {c : cell | is_at l p c && 0Z <= p}) :
    {u : unit | let g = grade_at l p in class_of (number_at l 5Z) (number_at l 6Z) (ratio_of (number_at l 4Z) (all_with two land_)) === over g.no_grade g.grade} =
  let r = two_crops l p in two_crops_def l p; x_at_def r 1Z; all_with_is l r 1Z two land_; let e = all_with two land_ in let gaps = number_at l 4Z in ratio_is l r gaps e; let f = ratio_of gaps e in
  let low = number_at l 5Z in let high = number_at l 6Z in class_of_def low high f; grade_at_def l p; let g = grade_at l p in
  over_def g.no_grade g.grade; over_def f.lack (if 1_000_000Z * f.top <= low * f.under then 1Z else if high * f.under <= 1_000_000Z * f.top then 3Z else 2Z); missing_def g.no_grade
let[@def transparent] classes_here (l : word list) (n : t) (c : cell list) : cell list = classes_of (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 3Z) n c
let rec (classes_are @ total) (l : {l : word list | 1Z <= number_at l 3Z}) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = (1Z + 3Z * number_at l 3Z) * n}) :
    {u : unit | let k = classes_here l n c in let g = grades l p n in knowns k = graded g && 0Z <= graded g && first_missing k = first_no_grade g && (first_missing k <> 0Z || graded g = n) && count k = n && is_written (put_classes k) (grade_items g)
      && Group_spec.hits 1Z 1Z k = with_grade 1Z g && Group_spec.hits 1Z 2Z k = with_grade 2Z g && Group_spec.hits 1Z 3Z k = with_grade 3Z g} =
  let years = number_at l 3Z in let size = 1Z + 3Z * years in let gaps = number_at l 4Z in let low = number_at l 5Z in let high = number_at l 6Z in let k = classes_here l n c in classes_of_def gaps low high years n c; let g = grades l p n in grades_def l p n;
  knowns_def k; graded_def g; first_missing_def k; first_no_grade_def g; count_def k; put_classes_def k; grade_items_def g; is_written_def [] []; crops_size_def l; watershed_size_def l 1Z 3Z;
  Group_spec.hits_def 1Z 1Z k; Group_spec.hits_def 1Z 2Z k; Group_spec.hits_def 1Z 3Z k; with_grade_def 1Z g; with_grade_def 2Z g; with_grade_def 3Z g; one_if_def true; one_if_def false; flag_def true; flag_def false;
  if n = 0Z then () else begin
    one_less size n; not_less size (n - 1Z); parted l p c size; let later = cells_behind size c in let p' = p + 2Z * size in classes_are l p' (n - 1Z) later;
    let land_ = Latest_spec.cell_in c 1Z in Latest_spec.cell_in_def c 1Z; stand_def l p c; count_def c; pick_stands l p 2Z 3Z years c; let two = pick 2Z 3Z years c in grade_is l p two land_; let h = grade_at l p in
    let x = over h.no_grade h.grade in over_def h.no_grade h.grade; missing_def h.no_grade; known_def h.grade; or_else_def h.no_grade (first_no_grade (grades l p' (n - 1Z))); holds_def 1Z h.grade 1Z; holds_def 1Z h.grade 2Z; holds_def 1Z h.grade 3Z;
    whole_put h.no_grade h.grade x (put_classes (classes_here l (n - 1Z) later)) (grade_items (grades l p' (n - 1Z))) end
[@@decreases n]
let (crops_put @ total) (q : {q : crop_line | is_crops q}) :
    {u : unit | let l = q.l in is_written (put_crops (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) q.size q.w q.y q.c) (all_crop_items l)} =
  is_crops_def q; let l = q.l in let gaps = number_at l 4Z in let low = number_at l 5Z in let high = number_at l 6Z in let c = number_at l 7Z in let d = number_at l 8Z in put_crops_def gaps low high c d q.size q.w q.y q.c; all_crop_items_def l;
  classes_are l 9Z q.w q.c; let k = classes_here l q.w q.c in let g = grades l 9Z q.w in let r4 = put_classes k in let i4 = grade_items g in crop_years_put q 1Z r4 i4; let r3 = put_crop_years gaps q.size q.w q.y 1Z q.c r4 in let i3 = crop_items l 1Z i4 in
  let n1 = with_grade 1Z g in let n2 = with_grade 2Z g in let n3 = with_grade 3Z g in number_put n3 r3 i3; number_put n2 (Some n3 :: r3) (Number n3 :: i3); number_put n1 (Some n2 :: Some n3 :: r3) (Number n2 :: Number n3 :: i3);
  gap_reason_def gaps k; count_def k; shared_class_def c d k; common_grade_def l g; has_quorum_def l 1Z g; has_quorum_def l 2Z g; has_quorum_def l 3Z g; let m = graded g in Group_spec.is_enough_def 0Z n1 m c d; Group_spec.is_enough_def 0Z n2 m c d; Group_spec.is_enough_def 0Z n3 m c d;
  whole_put (gap_reason gaps k) (common_grade l g) (over (gap_reason gaps k) (shared_class c d k)) (Some n1 :: Some n2 :: Some n3 :: r3) (Number n1 :: Number n2 :: Number n3 :: i3)

let (crops_told @ total) (l : word list) : {u : unit | let a = crops_reply l in settled (grid_question l 9Z 1Z 3Z) (crops_argument l) (yearly_size l) (crops_range l) (crops_says l a) a} =
  let a = crops_reply l in settled_def (grid_question l 9Z 1Z 3Z) (crops_argument l) (yearly_size l) (crops_range l) (crops_says l a) a;
  crops_reply_def l; grid_question_def l 9Z 1Z 3Z; crops_argument_def l; yearly_size_def l; crops_range_def l; crops_says_def l a; answer_is a; watershed_size_def l 1Z 3Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 9Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 1Z 3Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z;
    argument_is l 4Z 0Z 1Z; argument_is l 5Z 0Z 1_000_000Z; argument_is l 6Z 0Z 1_000_000Z; argument_is l 8Z 1Z 1_000Z; argument_is l 7Z 0Z (number_at l 8Z);
    if grid_question l 9Z 1Z 3Z && not (crops_argument l) && not (yearly_size l) then begin
      let size = 1Z + 3Z * y in not_less size w; let cells = cells_of rest in cells_are l 9Z (size * w) 0Z 100_000_000_000_000Z;
      if crops_range l then () else begin
        let q = { l; c = cells; w; y; size } in is_crops_def q; crops_put q; size_def a; size_up (tail a 1Z); written_shows a 1Z (all_crop_items l) end end
    else ()
  | _ -> ()
let (crops_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && crops_says l a}) (b : {b : t option list | gives b 0Z 0Z && crops_says l b}) : {u : unit | a === b} =
  crops_says_def l a; crops_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (all_crop_items l)
