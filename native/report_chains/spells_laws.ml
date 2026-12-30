(* Section 3: the answer of spells_spec.ml is right by spells_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Steps_spec
open Spells_spec
open Plain
open Rows_plain
open Grid_plain
open Marked_plain
open Spells_plain
open Place_laws
open Rows_laws
open Grid_laws
open Marked_laws
open Steps_laws

let[@def transparent] wanted_in (l : word list) : wanted =
  { gaps = number_at l 4Z; unknown = number_at l 5Z; weeks = number_at l 6Z; edge = number_at l 7Z; later = number_at l 8Z; often = number_at l 9Z; spell = number_at l 10Z; among = number_at l 11Z }

(* {1 The test of a year} *)

let (test_is @ total) (l : word list) (q : t) (above : t) (a : {c : cell | is_at l q c}) (b : {c : cell | is_at l (q + 2Z) c}) :
    {u : unit | let x = tested above (number_at l 6Z) (whole_of [ a; b ]) in x === over (weeks_gap l q) (flag (is_drought l q above)) && x.why = weeks_gap l q} =
  num_is l q a; num_is l (q + 2Z) b; whole_is a [ b ]; first_missing_def [ a; b ]; first_missing_def [ b ]; first_missing_def []; sum_def [ a; b ]; sum_def [ b ]; sum_def []; weeks_gap_def l q; or_else_def (why l q) (why l (q + 2Z));
  let g = weeks_gap l q in let v = sum [ a; b ] in over_def g v; missing_def g; known_def v; let w = whole_of [ a; b ] in num_def w; tested_def above (number_at l 6Z) w; is_drought_def l q above;
  let b = (if above = 1Z then number_at l 6Z < num w else number_at l 6Z <= num w) in one_if_def b; flag_def (is_drought l q above); over_def g (one_if b); known_def (one_if b); let f = flag (is_drought l q above) in over_def g f; known_def f
let rec (tests_are @ total) (l : word list) (q : t) (n : {n : t | 0Z <= n}) (a : {c : cell list | in_column l q 6Z n c}) (b : {c : cell list | in_column l (q + 2Z) 6Z n c}) :
    {u : unit | are_parts (single (all_tested (number_at l 7Z) (number_at l 6Z) (weeks_in a b))) (drought_years l q n)} =
  let above = number_at l 7Z in let limit = number_at l 6Z in let w = weeks_in a b in let s = all_tested above limit w in weeks_in_def a b; all_tested_def above limit w; single_def s; drought_years_def l q n; are_parts_def (single s) (drought_years l q n);
  in_column_def l q 6Z n a; in_column_def l (q + 2Z) 6Z n b;
  match a, b with
  | x :: a, y :: b -> test_is l q above x y; known_def 1Z; num_def (known 1Z); part_is (weeks_gap l q) (is_drought l q above) (known 1Z) 1Z; or_else_def (weeks_gap l q) 0Z; tests_are l (q + 6Z) (n - 1Z) a b
  | _ -> ()
[@@decreases n]

(* {1 The signs of a watershed} *)

let rec (ones @ total) (c : cell list) : {u : unit | let e = single c in product_sum e = x_sum e && y_sum e = used_pairs e} =
  let e = single c in single_def c; product_sum_def e; x_sum_def e; y_sum_def e; used_pairs_def e; match c with [] -> () | x :: more -> ones more; known_def 1Z; num_def (known 1Z); one_if_def (gap_of { x; y = known 1Z } = 0Z)
let (either_is @ total) (unknown : t) (c : condition) (d : condition) (s : {s : cell | is_state_of unknown c s}) (s' : {s : cell | is_state_of unknown d s}) : {u : unit | either s s' === over (any_reason unknown c d) (flag (is_true c || is_true d))} =
  is_state_of_def unknown c s; is_state_of_def unknown d s'; either_def s s'; any_reason_def unknown c d; is_true_def c; is_true_def d; exactly_def s; exactly_def s'; let x = as_value (exactly s) in let y = as_value (exactly s') in as_value_def (exactly s); as_value_def (exactly s');
  let one = { Pattern_spec.up = 1Z; down = 1Z } in Pattern_spec.of_any_def 5Z one [ x; y ]; Pattern_spec.some_holds_def 5Z one [ x; y ]; Pattern_spec.some_holds_def 5Z one [ y ]; Pattern_spec.some_holds_def 5Z one [];
  Pattern_spec.first_unknown_def [ x; y ]; Pattern_spec.first_unknown_def [ y ]; Pattern_spec.first_unknown_def []; num_def s; num_def s'; or_else_def c.open_ d.open_;
  Pattern_spec.compares_def 5Z { Pattern_spec.up = num s; down = 1Z } one; Pattern_spec.compares_def 5Z { Pattern_spec.up = num s'; down = 1Z } one; holds_def 5Z (num s) 1Z; holds_def 5Z (num s') 1Z;
  let rc = if unknown = 1Z then 0Z else c.open_ in let rd = if unknown = 1Z then 0Z else d.open_ in over_def rc (flag (is_true c)); over_def rd (flag (is_true d)); missing_def rc; missing_def rd; known_def (flag (is_true c)); known_def (flag (is_true d));
  flag_def true; flag_def false; let r = any_reason unknown c d in over_def r (flag (is_true c || is_true d)); missing_def r; known_def 0Z; known_def 1Z; let f = Pattern_spec.first_unknown [ x; y ] in over_def f 0Z; missing_def f

let[@def] are_signs_of (l : word list) (p : t) (s : signs) : bool @ ghost = ghost_ (
  s.both_ === over (two_reason l p) (flag (has_two l p)) && s.one_ === over (one_reason l p) (flag (has_one l p)) && s.seen_ = used_parts (droughts l p)
  && s.count_.lack = droughts_reason l p && s.count_.top = marked_area (droughts l p) && s.count_.under = 1Z
  && s.spells_.lack = spells_reason l p && (s.spells_.lack <> 0Z || (s.spells_.top = spells_sum l p && s.spells_.under = spells_years l p)))
let (signs_is @ total) (l : {l : word list | 1Z <= number_at l 3Z}) (p : t) (a : {c : cell list | in_column l (p + 2Z) 6Z (number_at l 3Z) c}) (b : {c : cell list | in_column l (p + 4Z) 6Z (number_at l 3Z) c})
    (d : {c : cell list | in_column l (p + 6Z) 6Z (number_at l 3Z) c}) : {u : unit | are_signs_of l p (signs_of (wanted_in l) a b d)} =
  let q = wanted_in l in let s = signs_of q a b d in signs_of_def q a b d; are_signs_of_def l p s; let y = number_at l 3Z in let gaps = q.gaps in
  droughts_def l p; droughts_reason_def l p; tests_are l (p + 2Z) y a b; let tests = single (all_tested q.edge q.weeks (weeks_in a b)) in let m = droughts l p in parts_sum tests m; total_is_ gaps tests m;
  let r = dry_spells l p in dry_spells_def l p; x_at_def r 1Z; single_is l r 1Z d; let e = single d in ones d; sums_are l r 1Z e; why_is l r gaps e; mean_of_def gaps e; let w = why_pairs gaps e in answered_is w (0Z < y_sum e) (product_sum e) (y_sum e);
  no_answer_if_def (not (0Z < y_sum e)); or_else_def w (no_answer_if (not (0Z < y_sum e))); spells_reason_def l p; spells_sum_def l p; spells_years_def l p;
  let c1 = is_frequent_ l p in let c2 = is_long l p in is_frequent__def l p; is_long_def l p; let f = total_of gaps tests in let g = mean_of gaps e in satisfies_def 5Z (f.top * 1Z) (q.often * f.under); satisfies_def 5Z (g.top * 1Z) (q.spell * g.under);
  judged_is q.unknown 5Z q.often 1Z f c1; judged_is q.unknown 5Z q.spell 1Z g c2; let s1 = judged q.unknown 5Z q.often 1Z f in let s2 = judged q.unknown 5Z q.spell 1Z g in
  both_is q.unknown c1 c2 s1 s2; either_is q.unknown c1 c2 s1 s2; two_reason_def l p; has_two_def l p; one_reason_def l p; has_one_def l p

(* {1 All watersheds} *)

let[@def] rec are_signs (l : word list) (p : t) (n : t) (s : signs list) : bool @ ghost = ghost_ (match s with [] -> n <= 0Z | x :: more -> 1Z <= n && are_signs_of l p x && are_signs l (p + spells_size l) (n - 1Z) more)
let[@def] spells_fit (y : t) (n : t) (c : cell list) : bool @ ghost = ghost_ (
  let s = 1Z + 3Z * y in let high = 100_000_000_000_000Z in
  1Z <= y && count c = s * n && column_fits 0Z high 0Z 1Z 1Z s n c && column_fits 0Z 100Z 1Z 3Z y s n c && column_fits 0Z 100Z 2Z 3Z y s n c && column_fits 0Z high 3Z 3Z y s n c)
let rec (signs_are @ total) (l : word list) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n}) (c : {c : cell list | reads l p c && spells_fit (number_at l 3Z) n c}) : {u : unit | are_signs l p n (all_signs (wanted_in l) (number_at l 3Z) n c)} =
  let y = number_at l 3Z in let q = wanted_in l in let high = 100_000_000_000_000Z in let s = 1Z + 3Z * y in spells_fit_def y n c; all_signs_def q y n c; are_signs_def l p n (all_signs q y n c); spells_size_def l; watershed_size_def l 1Z 3Z;
  column_fits_def 0Z high 0Z 1Z 1Z s n c; column_fits_def 0Z 100Z 1Z 3Z y s n c; column_fits_def 0Z 100Z 2Z 3Z y s n c; column_fits_def 0Z high 3Z 3Z y s n c;
  if n = 0Z then () else begin
    one_less s n; not_less s (n - 1Z); pick_is l p 1Z 3Z y c 0Z 100Z; pick_is l p 2Z 3Z y c 0Z 100Z; pick_is l p 3Z 3Z y c 0Z high; signs_is l p (pick 1Z 3Z y c) (pick 2Z 3Z y c) (pick 3Z 3Z y c);
    behind_reads l p s c; let later = cells_behind s c in spells_fit_def y (n - 1Z) later; signs_are l (p + 2Z * s) (n - 1Z) later end
[@@decreases n]
let rec (boths_are @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (s : {s : signs list | are_signs l p n s}) (areas : {a : cell list | in_column l p (spells_size l) n a && are_cells 0Z 100_000_000_000_000Z a}) :
    {u : unit | are_parts (beside (boths s) areas) (two_parts l p n)} =
  let b = boths s in boths_def s; beside_def b areas; are_signs_def l p n s; in_column_def l p (spells_size l) n areas; are_cells_def 0Z 100_000_000_000_000Z areas; two_parts_def l p n; are_parts_def (beside b areas) (two_parts l p n);
  match s, areas with
  | x :: s, y :: areas -> are_signs_of_def l p x; num_is l p y; is_cell_def 0Z 100_000_000_000_000Z y; num_def y; part_is (two_reason l p) (has_two l p) y (number_at l p); boths_are l (p + spells_size l) (n - 1Z) s areas
  | _ -> ()
[@@decreases n]

(* {1 A year of all watersheds} *)

let rec (looked_are @ total) (l : word list) (j : t) (p : t) (n : {n : t | 0Z <= n}) (s : {s : signs list | are_signs l p n s}) (a : {c : cell list | in_column l (year_place p j) (spells_size l) n c})
    (b : {c : cell list | in_column l (year_place p j + 2Z) (spells_size l) n c}) (areas : {a : cell list | in_column l p (spells_size l) n a && are_cells 0Z 100_000_000_000_000Z a}) :
    {u : unit | are_parts (looked_at (number_at l 11Z) s (all_tested (number_at l 8Z) (number_at l 6Z) (weeks_in a b)) areas) (year_parts l j p n)} =
  let among = number_at l 11Z in let above = number_at l 8Z in let limit = number_at l 6Z in let size = spells_size l in let q = year_place p j in year_place_def p j; year_place_def (p + size) j;
  let w = weeks_in a b in let tests = all_tested above limit w in weeks_in_def a b; all_tested_def above limit w; looked_at_def among s tests areas; are_signs_def l p n s; in_column_def l p size n areas; in_column_def l q size n a; in_column_def l (q + 2Z) size n b;
  are_cells_def 0Z 100_000_000_000_000Z areas; year_parts_def l j p n; are_parts_def (looked_at among s tests areas) (year_parts l j p n);
  match s, a, b, areas with
  | x :: s, a1 :: a, b1 :: b, y :: areas ->
    looked_are l j (p + size) (n - 1Z) s a b areas; are_signs_of_def l p x; test_is l q above a1 b1; num_is l p y; is_cell_def 0Z 100_000_000_000_000Z y; num_def y; is_out_def l p; year_lack_def l p j;
    let r = one_reason l p in let g = weeks_gap l q in let m = is_drought l q above in let area = number_at l p in over_def r (flag (has_one l p)); missing_def r; known_def (flag (has_one l p)); num_def x.one_; flag_def true; flag_def false;
    part_is g m y area; part_is r m y area; over_def r (flag m); or_else_def r (or_else g y.why); or_else_def r y.why; or_else_def 0Z (or_else g y.why);
    is_part_def { x = missing r; y } { lack_ = year_lack l p j; marked = m; area }; is_part_def { x = missing r; y } { lack_ = or_else r y.why; marked = m; area }
  | _ -> ()
[@@decreases n]
let[@def] spells_ready (l : word list) (c : cell list) : bool @ ghost = ghost_ (0Z <= number_at l 2Z && reads l 12Z c && spells_fit (number_at l 3Z) (number_at l 2Z) c)
let (areas_ready @ total) (l : word list) (c : {c : cell list | spells_ready l c}) :
    {u : unit | let a = pick 0Z (1Z + 3Z * number_at l 3Z) (number_at l 2Z) c in in_column l 12Z (spells_size l) (number_at l 2Z) a && are_cells 0Z 100_000_000_000_000Z a} =
  spells_ready_def l c; let y = number_at l 3Z in let n = number_at l 2Z in spells_fit_def y n c; spells_size_def l; watershed_size_def l 1Z 3Z; whole_column l 12Z 0Z (1Z + 3Z * y) n c 0Z 100_000_000_000_000Z
let (year_is @ total) (l : word list) (c : {c : cell list | spells_ready l c}) (s : {s : signs list | are_signs l 12Z (number_at l 2Z) s}) (j : {j : t | 1Z <= j && j <= number_at l 3Z}) :
    {u : unit | are_parts (in_year (wanted_in l) (1Z + 3Z * number_at l 3Z) (number_at l 2Z) j s c) (in_year_ l j)} =
  areas_ready l c; spells_ready_def l c; let y = number_at l 3Z in let n = number_at l 2Z in let size = 1Z + 3Z * y in spells_fit_def y n c; spells_size_def l; watershed_size_def l 1Z 3Z; in_year_def (wanted_in l) size n j s c; in_year__def l j; year_place_def 12Z j;
  let at = 3Z * j - 2Z in one_column 0Z 100Z 1Z 3Z y size n c (j - 1Z) at; one_column 0Z 100Z 2Z 3Z y size n c (j - 1Z) (at + 1Z); whole_column l 12Z at size n c 0Z 100Z; whole_column l 12Z (at + 1Z) size n c 0Z 100Z;
  looked_are l j 12Z n s (pick at size n c) (pick (at + 1Z) size n c) (pick 0Z size n c)

(* {1 The answer} *)

let rec (shares_put @ total) (l : word list) (c : {c : cell list | spells_ready l c}) (s : {s : signs list | are_signs l 12Z (number_at l 2Z) s}) (j : {j : t | 1Z <= j}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put_shares (number_at l 4Z) (all_years (wanted_in l) (1Z + 3Z * number_at l 3Z) (number_at l 2Z) j (number_at l 3Z) s c) r) (share_items l j items)} =
  let q = wanted_in l in let y = number_at l 3Z in let n = number_at l 2Z in let size = 1Z + 3Z * y in let all = all_years q size n j y s c in all_years_def q size n j y s c; put_shares_def q.gaps all r; share_items_def l j items;
  if y < j then () else begin
    year_is l c s j; shares_put l c s (j + 1Z) r items; year_item_def l j; share_put q.gaps (in_year q size n j s c) (in_year_ l j) (put_shares q.gaps (all_years q size n (j + 1Z) y s c) r) (share_items l (j + 1Z) items) end
[@@decreases if number_at l 3Z < j then 0Z else number_at l 3Z - j + 1Z]
let rec (counts_put @ total) (l : word list) (c : {c : cell list | spells_ready l c}) (s : {s : signs list | are_signs l 12Z (number_at l 2Z) s}) (j : {j : t | 1Z <= j}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put_counts (all_years (wanted_in l) (1Z + 3Z * number_at l 3Z) (number_at l 2Z) j (number_at l 3Z) s c) r) (count_items l j items)} =
  let q = wanted_in l in let y = number_at l 3Z in let n = number_at l 2Z in let size = 1Z + 3Z * y in let all = all_years q size n j y s c in all_years_def q size n j y s c; put_counts_def all r; count_items_def l j items;
  if y < j then () else begin
    year_is l c s j; counts_put l c s (j + 1Z) r items; let m = in_year_ l j in parts_sum (in_year q size n j s c) m; number_put (used_parts m) (put_counts (all_years q size n (j + 1Z) y s c) r) (count_items l (j + 1Z) items) end
[@@decreases if number_at l 3Z < j then 0Z else number_at l 3Z - j + 1Z]
let rec (signs_put @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (s : {s : signs list | are_signs l p n s}) : {u : unit | is_written (put_signs s) (sign_items l p n)} =
  are_signs_def l p n s; put_signs_def s; sign_items_def l p n; is_written_def [] [];
  match s with
  | [] -> ()
  | x :: more ->
    are_signs_of_def l p x; signs_put l (p + spells_size l) (n - 1Z) more; let g = spells_reason l p in let v = spells_sum l p in let k = spells_years l p in over_def g v; over_def g k; over_def g x.spells_.top; over_def g x.spells_.under;
    let r0 = put_signs more in let i0 = sign_items l (p + spells_size l) (n - 1Z) in whole_put g k (over g x.spells_.under) r0 i0;
    let r1 = put (over g x.spells_.under) r0 in let i1 = Figure (g, k, 1Z) :: i0 in whole_put g v (over g x.spells_.top) r1 i1;
    let r2 = put (over g x.spells_.top) r1 in let i2 = Figure (g, v, 1Z) :: i1 in let m = droughts l p in number_put x.seen_ r2 i2;
    let r3 = Some x.seen_ :: r2 in let i3 = Number (used_parts m) :: i2 in rounded_put 1Z x.count_ (droughts_reason l p) (marked_area m) 1Z r3 i3;
    let r4 = put (rounded 1Z x.count_) r3 in let i4 = Figure (droughts_reason l p, marked_area m, 1Z) :: i3 in whole_put (one_reason l p) (flag (has_one l p)) x.one_ r4 i4;
    whole_put (two_reason l p) (flag (has_two l p)) x.both_ (put x.one_ r4) (Figure (one_reason l p, flag (has_one l p), 1Z) :: i4)
[@@decreases n]
let (spells_put @ total) (l : word list) (c : {c : cell list | spells_ready l c}) : {u : unit | is_written (put_spells (wanted_in l) (number_at l 3Z) (number_at l 2Z) c) (spells_items l)} =
  let q = wanted_in l in let y = number_at l 3Z in let n = number_at l 2Z in let size = 1Z + 3Z * y in put_spells_def q y n c; spells_items_def l; areas_ready l c; spells_ready_def l c;
  let s = all_signs q y n c in signs_are l 12Z n c; let each = all_years q size n 1Z y s c in let areas = pick 0Z size n c in boths_are l 12Z n s areas;
  let r0 = put_signs s in let i0 = sign_items l 12Z n in signs_put l 12Z n s; counts_put l c s 1Z r0 i0; let r1 = put_counts each r0 in let i1 = count_items l 1Z i0 in shares_put l c s 1Z r1 i1;
  marked_put q.gaps (boths s) areas (two_parts l 12Z n) (put_shares q.gaps each r1) (share_items l 1Z i1)

let (spells_told @ total) (l : word list) : {u : unit | let a = spells_reply l in settled (grid_question l 12Z 1Z 3Z) (spells_argument l) (yearly_size l) (spells_range l) (spells_says l a) a} =
  let a = spells_reply l in settled_def (grid_question l 12Z 1Z 3Z) (spells_argument l) (yearly_size l) (spells_range l) (spells_says l a) a;
  spells_reply_def l; grid_question_def l 12Z 1Z 3Z; spells_argument_def l; yearly_size_def l; spells_range_def l; spells_says_def l a; answer_is a; watershed_size_def l 1Z 3Z; spells_size_def l;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z; step l 9Z; step l 10Z; step l 11Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 12Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 1Z 3Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z;
    argument_is l 4Z 0Z 1Z; argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 100Z; argument_is l 7Z 0Z 1Z; argument_is l 8Z 0Z 1Z; argument_is l 9Z 0Z 100Z; argument_is l 10Z 0Z 100_000_000_000_000Z; argument_is l 11Z 0Z 1Z;
    if grid_question l 12Z 1Z 3Z && not (spells_argument l) && not (yearly_size l) then begin
      let s = 1Z + 3Z * y in not_less s w; one_less s w; let cells = cells_of rest in let high = 100_000_000_000_000Z in reads_all l 12Z (s * w);
      is_area_def 0Z 1Z 1Z s w cells; is_area_def 3Z 3Z y s w cells; bad_areas_def l 12Z 2Z 1Z (2Z * s); bad_areas_def l 18Z 6Z y (2Z * s);
      column_is l 12Z 0Z 1Z 1Z s w cells 0Z high; column_is l 12Z 1Z 3Z y s w cells 0Z 100Z; column_is l 12Z 2Z 3Z y s w cells 0Z 100Z; column_is l 12Z 3Z 3Z y s w cells 0Z high;
      if spells_range l then () else begin spells_fit_def y w cells; spells_ready_def l cells; spells_put l cells; size_def a; size_up (tail a 1Z); tail_step a 0Z; written_shows a 1Z (spells_items l) end end
    else ()
  | _ -> ()
let (spells_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && spells_says l a}) (b : {b : t option list | gives b 0Z 0Z && spells_says l b}) : {u : unit | a === b} =
  spells_says_def l a; spells_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (spells_items l)
