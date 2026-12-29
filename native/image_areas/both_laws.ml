(* Question 4: the codes of the definition are the classes of the second statement, and the rest is what is known of questions 1 and 2. *)
open File_spec
open Asked_spec
open Made_spec
open Plain
open Plain_groups
open Plain_made
open Layout_laws
open Place_laws
open Figure_laws
open Row_laws

(* {1 The two questions in the file} *)

let (parts_told @ total) (b : {b : file | 12 <= count b}) :
    {u : unit | let r = ring_row b in let q = behind_rings b in rings_part b === r && groups_part b === q && r === Cut (b, 1, count r) && q === Cut (b, 1 + count r, count b - (1 + count r)) && count r = ring_needs b && 11 <= count r && count r <= 40_000_267 && number r 0 = number b 1 && pixels r = number b 2 && count q = (if count b < 1 + count r then 0 else count b - 1 - count r) && 0 <= count q} =
  File_laws.count_told b; File_laws.extent_told b; let all = count b - 1 in let a = Cut (b, 1, all) in cut_told b 1 all 1; cut_told b 1 all 3; pixels_def a; asked_for_def a; spots_start_def a; ring_long_def a;
  near_def 0; near_def 1; near_def 256; near_def 10_000_000; outside_told b 2 0 10_000_000; outside_told b 4 1 256; ring_needs_def b; let m = ring_long a in as_int_def (Bigint.add (Bigint.add 11Z (whole b 4)) (Bigint.mul 4Z (whole b 2))); ring_row_def b; rings_part_def b;
  let r = ring_row b in cut_told b 1 m 0; cut_told b 1 m 1; pixels_def r; behind_rings_def b; groups_part_def b; let from = 1 + m in count_def (Cut (b, from, count b - from)); bounded_def (count b - from)

(* {1 The codes} *)

let rec (codes_long @ total) (r : {r : file | 0 <= pixels r && pixels r <= 10_000_000}) (i : {i : int | 0 <= i && i <= pixels r}) : {u : unit | long (as_classes (codes_from r i)) = pixels r - i} =
  codes_from_def r i; as_classes_def (codes_from r i); long_def (as_classes (codes_from r i)); if i < pixels r then codes_long r (i + 1) else ()
[@@decreases let i : int = i in let n : int = pixels r in if 0 <= i && i < n then n - i else 0]
let (mark_told @ total) (r : {r : file | Ring_code.accepted r}) (i : {i : int | 0 <= i && i < pixels r}) : {u : unit | as_class (Ring_spec.code (point_of r) (spot_at r i)) = mark r i} =
  let f = Ring_spec.code (point_of r) (spot_at r i) in Ring_laws.code_is r i f; Plain_rings.code_says_def r i f; mark_def r i; as_class_def f; no_value_def (); as_int_def (no_value ()); Tally_code.missing_is (); let k = Plain_rings.ring_number r i in is_nothing_def f; is_number_def f 0Z; is_number_def f (Bigint.of_int k)
let rec (marks_told @ total) (r : {r : file | Ring_code.accepted r}) (i : {i : int | 0 <= i}) : {u : unit | as_classes (codes_from r i) === marks r i} =
  Ring_laws.accepted_told r; Ring_laws.shaped_told r; codes_from_def r i; as_classes_def (codes_from r i); marks_def r i; if i < pixels r then begin mark_told r i; marks_told r (i + 1) end else ()
[@@decreases let i : int = i in let n : int = pixels r in if 0 <= i && i < n then n - i else 0]

(* {1 The row for question 1} *)

let[@def] fitting (b : file) : bool =
  let r = ring_row b in let q = behind_rings b in 12 <= count b && number b 1 = 2 && Plain_rings.many r = pixels r && rings_refusal r = 0 && 10 + count r <= count b && counts_right q && 9 + groups q <= count q && lengths_right q (groups q)
    && pixels q = pixels r && extent b = 8 * (1 + count r + weights_start q + pixels q + times (images q) (pixels q))
let (row_told @ total) (b : {b : file | fitting b}) :
    {u : unit | let r = ring_row b in let q = behind_rings b in let g = with_codes b in Ring_code.accepted r && measured q && marked b === g && 9 <= count g && number g 0 = number q 0} =
  fitting_def b; parts_told b; let r = ring_row b in let q = behind_rings b in Ring_code.accepted_def r; counted_def q; measured_def q; measured_told q; counts_told q; times_told (images q) (pixels q); File_laws.extent_told b;
  codes_long r 0; marks_told r 0; let s = weights_start q + pixels q in let v = times (images q) (pixels q) in let l = as_classes (codes_from r 0) in count_def (Given l); around_def q s (Given l) s v; around_told q s (Given l) s v 0; with_codes_def b; marked_def b
let (reason_told @ total) (b : {b : file | 12 <= count b && number b 1 = 2}) : {u : unit | Bigint.equal (both_reason b) (Bigint.of_int (both_refusal b))} =
  parts_told b; both_reason_def b; both_refusal_def b; let r = ring_row b in let q = behind_rings b in Refusal_laws.rings_told r; File_laws.number_is q 0;
  if 10 + count r <= count b && number q 0 = 1 && rings_refusal r = 0 then begin
    Ring_code.accepted_def r; Ring_laws.accepted_told r; Ring_laws.shaped_told r; wrong_count_told q; counted_def q;
    if counts_right q then begin
      counts_told q; near_def 0; near_def 10_000_000; File_laws.number_is b 2;
      if 9 + groups q <= count q then begin
        wrong_list_told q (groups q);
        if lengths_right q (groups q) then begin
          measured_def q; needed_told q; measured_told q; times_told (images q) (pixels q); image_start_def q (images q); File_laws.extent_told b; fitting_def b;
          if fitting b then begin row_told b; Refusal_laws.groups_told (with_codes b) end else () end else () end else () end else () end
  else ()

(* {1 A question that is not refused} *)

let[@def] accepted_both (b : file) : bool = 12 <= count b && number b 1 = 2 && both_refusal b = 0
let (both_accepted @ total) (b : {b : file | accepted_both b}) : {u : unit | let r = ring_row b in let q = behind_rings b in let g = with_codes b in fitting b && Ring_code.accepted r && Layout_laws.accepted g && marked b === g && number q 0 = 1} =
  accepted_both_def b; both_refusal_def b; parts_told b; let r = ring_row b in Ring_code.accepted_def r; Ring_laws.accepted_told r; Ring_laws.shaped_told r; fitting_def b; row_told b; Layout_laws.accepted_def (with_codes b)
let (both_told @ total) (b : {b : file | accepted_both b}) : {u : unit | figures_say (marked b) (groups_fields (with_codes b))} = both_accepted b; Group_laws.figures_told (with_codes b)
let (one_both @ total) (b : {b : file | accepted_both b}) (a : {a : Pixel_spec.field list | figures_say (marked b) a}) : {u : unit | a === groups_fields (with_codes b)} = both_accepted b; Group_laws.one_figures (with_codes b) a
