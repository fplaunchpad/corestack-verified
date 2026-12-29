(* Section 17, entry 313: the answer of landform_spec.ml is right by landform_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Landform_spec
open Plain
open Rows_plain
open Grid_plain
open Landform_plain
open Place_laws
open Rows_laws
open Grid_laws

let (mean_share_is @ total) (l : word list) (k : t) (c : {c : cell list | in_column l (8Z + 2Z * k) 14Z (number_at l 2Z) c}) (areas : {a : cell list | in_column l 8Z 14Z (number_at l 2Z) a}) (b : t option list) (items : {i : item list | is_written b i}) :
    {u : unit | is_written (put (rounded 1Z (mean_share (number_at l 4Z) (number_at l 5Z) c areas)) b) (form_item l k :: items)} =
  let gaps = number_at l 4Z in let weigh = number_at l 5Z in mean_share_def gaps weigh c areas; let r = form_shares l k in form_shares_def l k; form_item_def l k; x_at_def r 1Z; y_at_def r 1Z;
  let e = if weigh = 1Z then beside c areas else single c in (if weigh = 1Z then beside_is l r 1Z c areas else single_is l r 1Z c); mean_is l r gaps e;
  rounded_put 1Z (mean_of gaps e) (or_else (row_why l r gaps) (no_answer_if (weights l r 1Z <= 0Z))) (products l r 1Z) (weights l r 1Z) b items
let (landform_put @ total) (l : {l : word list | 1Z <= number_at l 2Z}) (c : {c : cell list | let w = number_at l 2Z in reads l 6Z c && count c = 7Z * w && column_fits 0Z 100Z 0Z 1Z 1Z 7Z w c && is_area 1Z 1Z 1Z 7Z w c && is_share 2Z 7Z w c
      && is_share 3Z 7Z w c && is_share 4Z 7Z w c && is_share 5Z 7Z w c && is_share 6Z 7Z w c}) :
    {u : unit | let codes = single (pick 0Z 7Z (number_at l 2Z) c) in let f = frequent_of (number_at l 4Z) codes in is_written (put_landform (number_at l 4Z) (number_at l 5Z) (number_at l 2Z) c) (form_items l f.top) && f.lack = form_reason l
      && (f.lack <> 0Z || is_frequent l (form_codes l) f.top)} =
  let w = number_at l 2Z in let gaps = number_at l 4Z in let weigh = number_at l 5Z in put_landform_def gaps weigh w c; is_area_def 1Z 1Z 1Z 7Z w c; let high = 1_000_000Z in
  is_share_def 2Z 7Z w c; is_share_def 3Z 7Z w c; is_share_def 4Z 7Z w c; is_share_def 5Z 7Z w c; is_share_def 6Z 7Z w c;
  whole_column l 6Z 0Z 7Z w c 0Z 100Z; whole_column l 6Z 1Z 7Z w c 0Z 100_000_000_000_000Z; whole_column l 6Z 2Z 7Z w c 0Z high; whole_column l 6Z 3Z 7Z w c 0Z high; whole_column l 6Z 4Z 7Z w c 0Z high; whole_column l 6Z 5Z 7Z w c 0Z high; whole_column l 6Z 6Z 7Z w c 0Z high;
  let r = form_codes l in form_codes_def l; x_at_def r 1Z; let first = pick 0Z 7Z w c in single_is l r 1Z first; let codes = single first in let areas = pick 1Z 7Z w c in frequent_is l r gaps codes; form_reason_def l; let f = frequent_of gaps codes in let v = f.top in
  form_items_def l v; values_are l r 1Z codes; same_is l r 1Z v 1Z (values codes); sums_are l r 1Z codes; let many = if f.lack <> 0Z then 0Z else same_as v (values codes) in let k = used_pairs codes in
  is_written_def [] []; number_put k [] []; number_put many [ Some k ] [ Number k ]; let b6 = [ Some many; Some k ] in let i6 = [ Number many; Number k ] in
  let c5 = pick 6Z 7Z w c in mean_share_is l 5Z c5 areas b6 i6; let b5 = put (rounded 1Z (mean_share gaps weigh c5 areas)) b6 in let i5 = form_item l 5Z :: i6 in
  let c4 = pick 5Z 7Z w c in mean_share_is l 4Z c4 areas b5 i5; let b4 = put (rounded 1Z (mean_share gaps weigh c4 areas)) b5 in let i4 = form_item l 4Z :: i5 in
  let c3 = pick 4Z 7Z w c in mean_share_is l 3Z c3 areas b4 i4; let b3 = put (rounded 1Z (mean_share gaps weigh c3 areas)) b4 in let i3 = form_item l 3Z :: i4 in
  let c2 = pick 3Z 7Z w c in mean_share_is l 2Z c2 areas b3 i3; let b2 = put (rounded 1Z (mean_share gaps weigh c2 areas)) b3 in let i2 = form_item l 2Z :: i3 in
  let c1 = pick 2Z 7Z w c in mean_share_is l 1Z c1 areas b2 i2; rounded_put 1Z f (form_reason l) v 1Z (put (rounded 1Z (mean_share gaps weigh c1 areas)) b2) (form_item l 1Z :: i2)

(* The code that is shown is the one at place 1, or there is none and it does not matter which one is said. *)
let (code_free @ total) (l : word list) (a : t option list) (v : t) (w : {w : t | shows a 1Z (form_items l v) && form_reason l <> 0Z}) : {u : unit | shows a 1Z (form_items l w)} =
  form_items_def l v; form_items_def l w; shows_def a 1Z (form_items l v); shows_def a 1Z (form_items l w); is_quotient_def a 1Z (form_reason l) v 1Z; is_quotient_def a 1Z (form_reason l) w 1Z
let (code_shown @ total) (l : word list) (a : t option list) (v : {v : t | shows a 1Z (form_items l v)}) : {u : unit | shows a 1Z (form_items l (value a 1Z)) && (form_reason l <> 0Z || value a 1Z = v)} =
  form_items_def l v; shows_def a 1Z (form_items l v); is_quotient_def a 1Z (form_reason l) v 1Z; value_def a 1Z;
  if form_reason l = 0Z then (match out a 1Z with Some x -> is_nearest_def v 1Z x | None -> ()) else code_free l a v (value a 1Z)

let (landform_told @ total) (l : word list) : {u : unit | let a = landform_reply l in settled (grid_question l 6Z 7Z 0Z) (landform_argument l) (once_size l) (landform_range l) (landform_says l a) a} =
  let a = landform_reply l in settled_def (grid_question l 6Z 7Z 0Z) (landform_argument l) (once_size l) (landform_range l) (landform_says l a) a;
  landform_reply_def l; grid_question_def l 6Z 7Z 0Z; landform_argument_def l; once_size_def l; landform_range_def l; landform_says_def l a; answer_is a; watershed_size_def l 7Z 0Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 6Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 7Z 0Z w y rest; has_no_years_def w y; outside_def 1Z w 100_000Z; argument_is l 4Z 0Z 1Z; argument_is l 5Z 0Z 1Z;
    if grid_question l 6Z 7Z 0Z && not (landform_argument l) && not (once_size l) then begin
      let c = cells_of rest in reads_all l 6Z (7Z * w); let high = 1_000_000Z in is_area_def 1Z 1Z 1Z 7Z w c; bad_areas_def l 8Z 2Z 1Z 14Z;
      is_share_def 2Z 7Z w c; is_share_def 3Z 7Z w c; is_share_def 4Z 7Z w c; is_share_def 5Z 7Z w c; is_share_def 6Z 7Z w c; bad_shares_def l 10Z 14Z; bad_shares_def l 12Z 14Z; bad_shares_def l 14Z 14Z; bad_shares_def l 16Z 14Z; bad_shares_def l 18Z 14Z;
      column_is l 6Z 0Z 1Z 1Z 7Z w c 0Z 100Z; column_is l 6Z 1Z 1Z 1Z 7Z w c 0Z 100_000_000_000_000Z; column_is l 6Z 2Z 1Z 1Z 7Z w c 0Z high; column_is l 6Z 3Z 1Z 1Z 7Z w c 0Z high; column_is l 6Z 4Z 1Z 1Z 7Z w c 0Z high; column_is l 6Z 5Z 1Z 1Z 7Z w c 0Z high;
      column_is l 6Z 6Z 1Z 1Z 7Z w c 0Z high;
      if landform_range l then () else begin
        landform_put l c; size_def a; size_up (tail a 1Z); let v = (frequent_of (number_at l 4Z) (single (pick 0Z 7Z w c))).top in written_shows a 1Z (form_items l v); code_shown l a v end end
    else ()
  | _ -> ()
let (landform_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && landform_says l a}) (b : {b : t option list | gives b 0Z 0Z && landform_says l b}) : {u : unit | a === b} =
  landform_says_def l a; landform_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; let v = value a 1Z in let w = value b 1Z in
  (if form_reason l = 0Z then one_frequent l (form_codes l) v w else code_free l b w v); one_shown a b 1Z (form_items l v)
