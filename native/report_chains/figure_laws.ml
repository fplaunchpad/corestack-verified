(* What a reader takes for granted of the final figures, proved of every right answer by the places of its numbers. *)
open Bigint
open Word_spec
open Plain
open Grid_plain
open Marked_plain
open Slopes_plain
open Spells_plain
open Fish_plain
open Rule_plain
open Figure_plain

(* {1 Fractions and places} *)

let (more_of @ total) (q : {q : t | 0Z <= q}) (a : t) (b : {b : t | a <= b}) : {u : unit | a * q <= b * q && q * a <= q * b} = ()
(* A fraction between two whole numbers is given as a number between them. *)
let (nearest_lies @ total) (top : t) (under : {q : t | 0Z < q}) (v : {v : t | is_nearest top under v}) (low : {x : t | x * under <= top}) (high : {x : t | top <= x * under}) : {u : unit | low <= v && v <= high} =
  is_nearest_def top under v; if v < low then more_of under v (low - 1Z) else if high < v then more_of under (high + 1Z) v else ()
let (figure_lies @ total) (a : t option list) (o : t) (r : t) (top : t) (under : {q : t | is_quotient a o r top q && (r <> 0Z || 0Z < q)}) (low : {x : t | r <> 0Z || x * under <= top}) (high : {x : t | r <> 0Z || top <= x * under}) : {u : unit | lies a o low high} =
  is_quotient_def a o r top under; lies_def a o low high; match out a o with Some v -> nearest_lies top under v low high | None -> ()
let (first_item @ total) (a : t option list) (o : t) (r : t) (top : t) (under : t) (rest : {i : item list | shows a o (Figure (r, top, under) :: i)}) : {u : unit | is_quotient a o r top under && shows a (o + 2Z) rest} = shows_def a o (Figure (r, top, under) :: rest)
(* A whole number is given as it is. *)
let (whole_item @ total) (a : t option list) (o : t) (r : t) (v : t) (rest : {i : item list | shows a o (Figure (r, v, 1Z) :: i)}) : {u : unit | shows a (o + 2Z) rest && (if r = 0Z then out a o === Some v else out a o === None)} =
  first_item a o r v 1Z rest; is_quotient_def a o r v 1Z; match out a o with Some w -> nearest_lies v 1Z w v v | None -> ()
let (number_item @ total) (a : t option list) (o : t) (v : t) (rest : {i : item list | shows a o (Number v :: i)}) : {u : unit | shows a (o + 1Z) rest} = shows_def a o (Number v :: rest)

(* {1 Areas} *)

let (area_fits @ total) (l : word list) (p : t) (size : t) (n : {n : t | 1Z <= n && not (bad_in_watersheds l p 2Z 1Z size n 0Z 100_000_000_000_000Z)}) :
    {u : unit | (why l p <> 0Z || 0Z <= number_at l p) && not (bad_in_watersheds l (p + size) 2Z 1Z size (n - 1Z) 0Z 100_000_000_000_000Z)} =
  let high = 100_000_000_000_000Z in bad_in_watersheds_def l p 2Z 1Z size n 0Z high; bad_column_def l p 2Z 1Z 0Z high; bad_cell_def l p 0Z high; bad_argument_def l p 0Z high; outside_def 0Z (number_at l p) high; why_def l p;
  is_mark_def l p; is_number_def l p; number_at_def l p
let[@def] parts_fit (m : part list) (all : t) : bool @ ghost = ghost_ (0Z <= marked_area m && marked_area m <= used_area m && used_area m <= all)
let rec (fish_area @ total) (l : word list) (p : t) (n : {n : t | not (bad_in_watersheds l p 2Z 1Z (fish_size l) n 0Z 100_000_000_000_000Z)}) : {u : unit | parts_fit (good_parts l p n) (known_land l p (fish_size l) n)} =
  let m = good_parts l p n in let size = fish_size l in good_parts_def l p n; known_land_def l p size n; parts_fit_def m (known_land l p size n); marked_area_def m; used_area_def m;
  if n <= 0Z then () else begin area_fits l p size n; or_else_def (fish_reason l p) (why l p); fish_area l (p + size) (n - 1Z); parts_fit_def (good_parts l (p + size) (n - 1Z)) (known_land l (p + size) size (n - 1Z)) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (two_area @ total) (l : word list) (p : t) (n : {n : t | not (bad_in_watersheds l p 2Z 1Z (spells_size l) n 0Z 100_000_000_000_000Z)}) : {u : unit | parts_fit (two_parts l p n) (known_land l p (spells_size l) n)} =
  let m = two_parts l p n in let size = spells_size l in two_parts_def l p n; known_land_def l p size n; parts_fit_def m (known_land l p size n); marked_area_def m; used_area_def m;
  if n <= 0Z then () else begin area_fits l p size n; or_else_def (two_reason l p) (why l p); two_area l (p + size) (n - 1Z); parts_fit_def (two_parts l (p + size) (n - 1Z)) (known_land l (p + size) size (n - 1Z)) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (year_area @ total) (l : word list) (j : t) (p : t) (n : {n : t | not (bad_in_watersheds l p 2Z 1Z (spells_size l) n 0Z 100_000_000_000_000Z)}) : {u : unit | parts_fit (year_parts l j p n) (known_land l p (spells_size l) n)} =
  let m = year_parts l j p n in let size = spells_size l in year_parts_def l j p n; known_land_def l p size n; parts_fit_def m (known_land l p size n); marked_area_def m; used_area_def m;
  if n <= 0Z then () else begin
    area_fits l p size n; year_lack_def l p j; let r = or_else (weeks_gap l (year_place p j)) (why l p) in or_else_def (weeks_gap l (year_place p j)) (why l p); or_else_def (if number_at l 11Z = 1Z then one_reason l p else 0Z) r;
    year_area l j (p + size) (n - 1Z); parts_fit_def (year_parts l j (p + size) (n - 1Z)) (known_land l (p + size) size (n - 1Z)) end
[@@decreases if n <= 0Z then 0Z else n]
(* The share of the marked area in the one that is used. *)
let (share_lies @ total) (a : t option list) (o : t) (r : t) (all : t) (m : {m : part list | parts_fit m all && is_quotient a o (or_else r (no_answer_if (used_area m <= 0Z))) (1_000_000Z * marked_area m) (used_area m)}) : {u : unit | lies a o 0Z 1_000_000Z} =
  parts_fit_def m all; no_answer_if_def (used_area m <= 0Z); or_else_def r (no_answer_if (used_area m <= 0Z)); figure_lies a o (or_else r (no_answer_if (used_area m <= 0Z))) (1_000_000Z * marked_area m) (used_area m) 0Z 1_000_000Z

(* {1 Section 4}  [i] counts the watersheds from 0 on. *)

let (says_figures @ total) (l : word list) (a : {a : t option list | right l a && gives a 0Z 0Z}) : {u : unit | is_number l 0Z && is_number l 1Z && right_in (number_at l 0Z) (number_at l 1Z) l a} = right_def l a; alone_def a 2Z; gives_def a 0Z 0Z; gives_def a 0Z 2Z
let (settled_so @ total) (question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) (a : {a : t option list | gives a 0Z 0Z && settled question argument length range says a}) : {u : unit | question && not argument && not length && not range && says} =
  settled_def question argument length range says a; alone_def a 2Z; alone_def a 11Z; alone_def a 12Z; alone_def a 13Z; gives_def a 0Z 0Z; gives_def a 0Z 2Z; gives_def a 0Z 11Z; gives_def a 0Z 12Z; gives_def a 0Z 13Z
let[@def transparent] is_fish (l : word list) (a : t option list) : bool = number_at l 0Z = 4Z && right l a && gives a 0Z 0Z
let (fish_shown @ total) (l : word list) (a : {a : t option list | is_fish l a}) : {u : unit | not (bad_in_watersheds l 10Z 2Z 1Z (fish_size l) (number_at l 2Z) 0Z 100_000_000_000_000Z) && shows a 1Z (fish_items l)} =
  says_figures l a; right_in_def (number_at l 0Z) (number_at l 1Z) l a; alone_def a 2Z; gives_def a 0Z 0Z; gives_def a 0Z 2Z;
  settled_so (grid_question l 10Z 1Z 3Z) (fish_argument l) (yearly_size l) (fish_range l) (fish_says l a) a; fish_range_def l; fish_says_def l a; bad_areas_def l 10Z 2Z 1Z (fish_size l)
let (fish_figures @ total) (l : word list) (a : {a : t option list | is_fish l a}) : {u : unit | lies a 1Z 0Z 1_000_000Z && lies a 3Z 0Z (known_land l 10Z (fish_size l) (number_at l 2Z))} =
  fish_shown l a; fish_items_def l; let w = number_at l 2Z in let m = good_parts l 10Z w in let all = known_land l 10Z (fish_size l) w in fish_area l 10Z w; let r = parts_reason (number_at l 4Z) m in
  let rest = score_items l 10Z w (Number (used_parts m) :: water_items l 10Z w) in first_item a 1Z (or_else r (no_answer_if (used_area m <= 0Z))) (1_000_000Z * marked_area m) (used_area m) (Figure (r, marked_area m, 1Z) :: rest); share_lies a 1Z r all m;
  whole_item a 3Z r (marked_area m) rest; parts_fit_def m all; lies_def a 3Z 0Z all
let (score_fits @ total) (l : word list) (p : t) : {u : unit | fish_reason l p <> 0Z || (if is_good l p then fish_score l p = 100Z else fish_score l p <> 100Z)} = is_good_def l p; fish_score_def l p
let rec (scores_fit @ total) (l : word list) (a : t option list) (p : t) (n : t) (rest : item list) (o : {o : t | shows a o (score_items l p n rest)}) (i : {i : t | 0Z <= i && i < n}) : {u : unit | marks_it a (o + 4Z * i) 100Z (o + 4Z * i + 2Z)} =
  score_items_def l p n rest; let more = score_items l (p + fish_size l) (n - 1Z) rest in let r = fish_reason l p in whole_item a o r (fish_score l p) (Figure (r, flag (is_good l p), 1Z) :: more); whole_item a (o + 2Z) r (flag (is_good l p)) more;
  if i = 0Z then begin score_fits l p; flag_def (is_good l p); marks_it_def a (o + 4Z * i) 100Z (o + 4Z * i + 2Z) end else scores_fit l a (p + fish_size l) (n - 1Z) rest (o + 4Z) (i - 1Z)
[@@decreases i]
let (flag_by_score @ total) (l : word list) (a : {a : t option list | is_fish l a}) (i : {i : t | 0Z <= i && i < number_at l 2Z}) : {u : unit | marks_it a (5Z + 4Z * i) 100Z (7Z + 4Z * i)} =
  fish_shown l a; fish_items_def l; let w = number_at l 2Z in let m = good_parts l 10Z w in let r = parts_reason (number_at l 4Z) m in let tail = Number (used_parts m) :: water_items l 10Z w in let rest = score_items l 10Z w tail in
  first_item a 1Z (or_else r (no_answer_if (used_area m <= 0Z))) (1_000_000Z * marked_area m) (used_area m) (Figure (r, marked_area m, 1Z) :: rest); first_item a 3Z r (marked_area m) 1Z rest; scores_fit l a 10Z w tail 5Z i

(* {1 Section 3} *)

let[@def transparent] is_spells (l : word list) (a : t option list) : bool = number_at l 0Z = 3Z && right l a && gives a 0Z 0Z
let[@def transparent] behind_shares (l : word list) : item list = count_items l 1Z (sign_items l 12Z (number_at l 2Z))
let (spells_shown @ total) (l : word list) (a : {a : t option list | is_spells l a}) :
    {u : unit | let w = number_at l 2Z in let size = spells_size l in not (bad_in_watersheds l 12Z 2Z 1Z size w 0Z 100_000_000_000_000Z) && 1Z <= number_at l 3Z && lies a 1Z 0Z (known_land l 12Z size w) && lies a 3Z 0Z 1_000_000Z && shows a 5Z (share_items l 1Z (behind_shares l))} =
  says_figures l a; right_in_def (number_at l 0Z) (number_at l 1Z) l a; alone_def a 2Z; gives_def a 0Z 0Z; gives_def a 0Z 2Z;
  settled_so (grid_question l 12Z 1Z 3Z) (spells_argument l) (yearly_size l) (spells_range l) (spells_says l a) a; spells_range_def l; spells_says_def l a; let size = spells_size l in bad_areas_def l 12Z 2Z 1Z size;
  yearly_size_def l; outside_def 1Z (number_at l 3Z) 100Z; let w = number_at l 2Z in spells_items_def l; let m = two_parts l 12Z w in let all = known_land l 12Z size w in two_area l 12Z w; let gaps = number_at l 4Z in let rest = share_items l 1Z (behind_shares l) in
  marked_items_def gaps m rest; let r = parts_reason gaps m in let share = Figure (or_else r (no_answer_if (used_area m <= 0Z)), 1_000_000Z * marked_area m, used_area m) in whole_item a 1Z r (marked_area m) (share :: rest); parts_fit_def m all; lies_def a 1Z 0Z all;
  first_item a 3Z (or_else r (no_answer_if (used_area m <= 0Z))) (1_000_000Z * marked_area m) (used_area m) rest; share_lies a 3Z r all m
let (matched_lies @ total) (l : word list) (a : {a : t option list | is_spells l a}) : {u : unit | lies a 1Z 0Z (known_land l 12Z (spells_size l) (number_at l 2Z)) && lies a 3Z 0Z 1_000_000Z} = spells_shown l a
(* The share of year [j], and what stands behind the shares and behind the counts. *)
let rec (years_lie @ total) (l : {l : word list | not (bad_in_watersheds l 12Z 2Z 1Z (spells_size l) (number_at l 2Z) 0Z 100_000_000_000_000Z)}) (a : t option list) (rest : item list) (i : {i : t | i <= number_at l 3Z + 1Z}) (o : {o : t | shows a o (share_items l i rest)}) (j : {j : t | i <= j && j <= number_at l 3Z}) :
    {u : unit | lies a (o + 2Z * (j - i)) 0Z 1_000_000Z} =
  share_items_def l i rest; year_item_def l i; in_year__def l i; let m = in_year_ l i in let w = number_at l 2Z in let r = parts_reason (number_at l 4Z) m in
  first_item a o (or_else r (no_answer_if (used_area m <= 0Z))) (1_000_000Z * marked_area m) (used_area m) (share_items l (i + 1Z) rest); if i = j then begin year_area l i 12Z w; share_lies a o r (known_land l 12Z (spells_size l) w) m end else years_lie l a rest (i + 1Z) (o + 2Z) j
[@@decreases j - i]
let (year_lies @ total) (l : word list) (a : {a : t option list | is_spells l a}) (j : {j : t | 1Z <= j && j <= number_at l 3Z}) : {u : unit | lies a (3Z + 2Z * j) 0Z 1_000_000Z} = spells_shown l a; years_lie l a (behind_shares l) 1Z 5Z j
let rec (behind_years @ total) (l : word list) (a : t option list) (rest : item list) (i : {i : t | i <= number_at l 3Z + 1Z}) (o : {o : t | shows a o (share_items l i rest)}) : {u : unit | shows a (o + 2Z * (number_at l 3Z + 1Z - i)) rest} =
  share_items_def l i rest; if number_at l 3Z < i then () else begin year_item_def l i; shows_def a o (share_items l i rest); behind_years l a rest (i + 1Z) (o + 2Z) end
[@@decreases number_at l 3Z + 1Z - i]
let rec (behind_counts @ total) (l : word list) (a : t option list) (rest : item list) (i : {i : t | i <= number_at l 3Z + 1Z}) (o : {o : t | shows a o (count_items l i rest)}) : {u : unit | shows a (o + number_at l 3Z + 1Z - i) rest} =
  count_items_def l i rest; if number_at l 3Z < i then () else begin number_item a o (used_parts (in_year_ l i)) (count_items l (i + 1Z) rest); behind_counts l a rest (i + 1Z) (o + 1Z) end
[@@decreases number_at l 3Z + 1Z - i]
let (two_is_one @ total) (l : word list) (p : t) : {u : unit | not (has_two l p) || (has_one l p && one_reason l p = 0Z)} =
  let c = is_frequent_ l p in let d = is_long l p in has_two_def l p; both_hold_def c d; has_one_def l p; one_reason_def l p; any_reason_def (number_at l 5Z) c d
let rec (signs_fit @ total) (l : word list) (a : t option list) (p : t) (n : t) (o : {o : t | shows a o (sign_items l p n)}) (i : {i : t | 0Z <= i && i < n}) : {u : unit | brings a (o + 11Z * i) (o + 11Z * i + 2Z)} =
  sign_items_def l p n; let next = sign_items l (p + spells_size l) (n - 1Z) in let s = spells_reason l p in let i5 = Figure (s, spells_years l p, 1Z) :: next in let i4 = Figure (s, spells_sum l p, 1Z) :: i5 in let i3 = Number (used_parts (droughts l p)) :: i4 in
  let i2 = Figure (droughts_reason l p, marked_area (droughts l p), 1Z) :: i3 in whole_item a o (two_reason l p) (flag (has_two l p)) (Figure (one_reason l p, flag (has_one l p), 1Z) :: i2); whole_item a (o + 2Z) (one_reason l p) (flag (has_one l p)) i2;
  first_item a (o + 4Z) (droughts_reason l p) (marked_area (droughts l p)) 1Z i3; number_item a (o + 6Z) (used_parts (droughts l p)) i4; first_item a (o + 7Z) s (spells_sum l p) 1Z i5; first_item a (o + 9Z) s (spells_years l p) 1Z next;
  if i = 0Z then begin two_is_one l p; flag_def (has_two l p); flag_def (has_one l p); brings_def a (o + 11Z * i) (o + 11Z * i + 2Z); gives_def a (o + 2Z) 1Z end else signs_fit l a (p + spells_size l) (n - 1Z) (o + 11Z) (i - 1Z)
[@@decreases i]
let (both_is_one @ total) (l : word list) (a : {a : t option list | is_spells l a}) (i : {i : t | 0Z <= i && i < number_at l 2Z}) : {u : unit | let o = 5Z + 3Z * number_at l 3Z + 11Z * i in brings a o (o + 2Z)} =
  spells_shown l a; let w = number_at l 2Z in let signs = sign_items l 12Z w in behind_years l a (behind_shares l) 1Z 5Z; behind_counts l a signs 1Z (5Z + 2Z * number_at l 3Z); signs_fit l a 12Z w (5Z + 3Z * number_at l 3Z) i

(* {1 Section 2} *)

let[@def transparent] is_slopes (l : word list) (a : t option list) : bool = number_at l 0Z = 2Z && right l a && gives a 0Z 0Z
let (cell_least @ total) (l : word list) (p : t) (high : {h : t | not (bad_cell l p 0Z h)}) : {u : unit | why l p <> 0Z || 0Z <= number_at l p} =
  bad_cell_def l p 0Z high; bad_argument_def l p 0Z high; outside_def 0Z (number_at l p) high; why_def l p; is_mark_def l p; is_number_def l p; number_at_def l p
let[@def] shares_right (l : word list) (p : t) (n : t) : bool = not (bad_in_watersheds l p 2Z 1Z 34Z n 0Z 100_000_000_000_000Z) && not (bad_in_watersheds l (p + 2Z) 2Z 16Z 34Z n 0Z 1_000_000Z)
let (weight_fits @ total) (l : word list) (p : t) (n : {n : t | 1Z <= n && shares_right l p n}) : {u : unit | (weight_gap l p <> 0Z || 0Z <= weight_at l p) && shares_right l (p + 34Z) (n - 1Z)} =
  let q = p + 2Z in let high = 1_000_000Z in shares_right_def l p n; shares_right_def l (p + 34Z) (n - 1Z); area_fits l p 34Z n; bad_in_watersheds_def l q 2Z 16Z 34Z n 0Z high; bad_column_def l q 2Z 16Z 0Z high; bad_column_def l (q + 2Z) 2Z 15Z 0Z high; cell_least l q high; cell_least l (q + 2Z) high;
  weight_gap_def l p; weight_at_def l p; or_else_def (why l (p + 2Z)) (why l (p + 4Z)); or_else_def (why l p) (or_else (why l (p + 2Z)) (why l (p + 4Z)));
  let (no_less @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = () in if why l p = 0Z && why l (p + 2Z) = 0Z && why l (p + 4Z) = 0Z then no_less (number_at l p) (number_at l (p + 2Z) + number_at l (p + 4Z)) else ()
let rec (land_lies @ total) (l : word list) (side : t) (k : t) (p : t) (n : {n : t | shares_right l p n}) (low : t) (high : {h : t | shares_lie l side k p n low h}) :
    {u : unit | let all = land_all l side k p n in 0Z <= all && low * all <= land_in_use l side k p n && land_in_use l side k p n <= high * all} =
  land_all_def l side k p n; land_in_use_def l side k p n; shares_lie_def l side k p n low high;
  if n <= 0Z then () else begin
    weight_fits l p n; land_lies l side k (p + 34Z) (n - 1Z) low high; use_lack_def l p side k; or_else_def (use_gap l p side k) (weight_gap l p);
    if use_lack l p side k = 0Z then begin let v = weight_at l p in let s = use_share l p side k in more_of v low s; more_of v s high;
      let (split @ total) (x : t) (all : t) : {u : unit | x * (all + v) = x * all + x * v} = () in split low (land_all l side k (p + 34Z) (n - 1Z)); split high (land_all l side k (p + 34Z) (n - 1Z)) end else () end
[@@decreases if n <= 0Z then 0Z else n]
(* The mean of use [k] on a side stands at place 8 side + 2 k - 1. *)
let[@def transparent] at_mean (side : t) (k : t) : t = 8Z * side + 2Z * k - 1Z
let (mean_stands @ total) (l : word list) (a : {a : t option list | is_slopes l a}) (side : {s : t | s = 0Z || s = 1Z}) (k : {k : t | 1Z <= k && k <= 4Z}) :
    {u : unit | let n = number_at l 2Z in let r = use_reason l side k in shares_right l 8Z n && is_quotient a (at_mean side k) r (land_in_use l side k 8Z n) (land_all l side k 8Z n) && (r <> 0Z || 0Z < land_all l side k 8Z n) && 1Z <= n && gives a (16Z + 4Z * side + k) (land_used l side k 8Z n)} =
  says_figures l a; right_in_def (number_at l 0Z) (number_at l 1Z) l a; alone_def a 2Z; gives_def a 0Z 0Z; gives_def a 0Z 2Z; let n = number_at l 2Z in shares_right_def l 8Z n;
  settled_so (grid_question l 8Z 17Z 0Z) (slopes_argument l) (once_size l) (slopes_range l) (slopes_says l a) a; slopes_range_def l; slopes_says_def l a; bad_areas_def l 8Z 2Z 1Z 34Z; slopes_items_def l;
  let step (s : t) (j : t) (o : t) (rest : {i : item list | shows a o (use_item l s j :: i)}) : {u : unit | shows a (o + 2Z) rest && is_quotient a o (use_reason l s j) (land_in_use l s j 8Z n) (land_all l s j 8Z n)} =
    use_item_def l s j; first_item a o (use_reason l s j) (land_in_use l s j 8Z n) (land_all l s j 8Z n) rest in
  let r0 = use_count l 0Z 1Z :: use_count l 0Z 2Z :: use_count l 0Z 3Z :: use_count l 0Z 4Z :: use_count l 1Z 1Z :: use_count l 1Z 2Z :: use_count l 1Z 3Z :: use_count l 1Z 4Z :: farm_items l 8Z n in
  let r1 = use_item l 1Z 4Z :: r0 in let r2 = use_item l 1Z 3Z :: r1 in let r3 = use_item l 1Z 2Z :: r2 in let r4 = use_item l 1Z 1Z :: r3 in let r5 = use_item l 0Z 4Z :: r4 in let r6 = use_item l 0Z 3Z :: r5 in let r7 = use_item l 0Z 2Z :: r6 in
  step 0Z 1Z 1Z r7; step 0Z 2Z 3Z r6; step 0Z 3Z 5Z r5; step 0Z 4Z 7Z r4; step 1Z 1Z 9Z r3; step 1Z 2Z 11Z r2; step 1Z 3Z 13Z r1; step 1Z 4Z 15Z r0;
  let one (s : t) (j : t) (o : t) (rest : {i : item list | shows a o (use_count l s j :: i)}) : {u : unit | shows a (o + 1Z) rest && gives a o (land_used l s j 8Z n)} = use_count_def l s j; shows_def a o (use_count l s j :: rest); number_item a o (land_used l s j 8Z n) rest in
  let c1 = farm_items l 8Z n in let c2 = use_count l 1Z 4Z :: c1 in let c3 = use_count l 1Z 3Z :: c2 in let c4 = use_count l 1Z 2Z :: c3 in let c5 = use_count l 1Z 1Z :: c4 in let c6 = use_count l 0Z 4Z :: c5 in let c7 = use_count l 0Z 3Z :: c6 in let c8 = use_count l 0Z 2Z :: c7 in
  one 0Z 1Z 17Z c8; one 0Z 2Z 18Z c7; one 0Z 3Z 19Z c6; one 0Z 4Z 20Z c5; one 1Z 1Z 21Z c4; one 1Z 2Z 22Z c3; one 1Z 3Z 23Z c2; one 1Z 4Z 24Z c1; once_size_def l; outside_def 1Z n 100_000Z;
  let all = land_all l side k 8Z n in use_reason_def l side k; no_answer_if_def (all <= 0Z); let g = if number_at l 4Z = 1Z && 1Z <= land_used l side k 8Z n then 0Z else land_lack l side k 8Z n in or_else_def g (no_answer_if (all <= 0Z))
let (mean_lies @ total) (l : word list) (a : {a : t option list | is_slopes l a}) (side : {s : t | s = 0Z || s = 1Z}) (k : {k : t | 1Z <= k && k <= 4Z}) (low : t) (high : {h : t | shares_lie l side k 8Z (number_at l 2Z) low h}) : {u : unit | lies a (at_mean side k) low high} =
  mean_stands l a side k; let n = number_at l 2Z in land_lies l side k 8Z n low high; figure_lies a (at_mean side k) (use_reason l side k) (land_in_use l side k 8Z n) (land_all l side k 8Z n) low high

(* {1 Section 2 in plain comparisons and sums} *)

let (taken_is @ total) (l : word list) (q : t) : {u : unit | is_taken l q === (share_gap l q = 0Z) && amount_at l q = share_at l q && is_known l q === (why l q = 0Z)} =
  is_taken_def l q; is_known_def l q; amount_at_def l q; share_gap_def l q; share_at_def l q; why_def l q
let (counts_is @ total) (l : word list) (side : {s : t | s = 0Z || s = 1Z}) (k : t) (p : t) : {u : unit | counts l side k p === (use_lack l p side k = 0Z) && share_here l side k p = use_share l p side k} =
  counts_def l side k p; share_here_def l side k p; use_lack_def l p side k; use_share_def l p side k; let g = use_gap l p side k in use_gap_def l p side k; let w = weight_gap l p in weight_gap_def l p; or_else_def g w;
  taken_is l p; taken_is l (p + 2Z); taken_is l (p + 4Z); let r1 = why l (p + 2Z) in let r2 = why l (p + 4Z) in or_else_def r1 r2; or_else_def (why l p) (or_else r1 r2);
  if k <> 4Z then taken_is l (p + 4Z + 2Z * k + 14Z * side)
  else begin
    let q = p + 12Z + 14Z * side in crops_place_def p side; is_second_in_def l side; farm_gap_def l p side; farm_share_def l p side; taken_is l q; taken_is l (q + 2Z); taken_is l (q + 4Z); taken_is l (q + 6Z);
    let c = share_gap l (q + 4Z) in let d = share_gap l (q + 6Z) in let b = (if is_second_in l side then share_gap l (q + 2Z) else 0Z) in or_else_def c d; or_else_def b (or_else c d); or_else_def (share_gap l q) (or_else b (or_else c d)) end
let rec (sums_are @ total) (l : word list) (side : {s : t | s = 0Z || s = 1Z}) (k : t) (p : t) (n : t) :
    {u : unit | land_all l side k p n = land_sum l side k p n false && land_in_use l side k p n = land_sum l side k p n true && land_used l side k p n = counted l side k p n
      && 0Z <= counted l side k p n && (n <= 0Z || (counted l side k p n <= n && (land_lack l side k p n = 0Z) === (counted l side k p n = n)))} =
  land_all_def l side k p n; land_in_use_def l side k p n; land_used_def l side k p n; land_lack_def l side k p n; land_sum_def l side k p n false; land_sum_def l side k p n true; counted_def l side k p n; weight_at_def l p; counts_is l side k p; let s = use_lack l p side k in flag_def (s = 0Z);
  or_else_def s (land_lack l side k (p + 34Z) (n - 1Z)); if n <= 0Z then () else sums_are l side k (p + 34Z) (n - 1Z); if n = 1Z then begin land_lack_def l side k (p + 34Z) 0Z; counted_def l side k (p + 34Z) 0Z end else ()
[@@decreases if n <= 0Z then 0Z else n]
(* A mean that is given is the nearest whole number to the quotient of two sums of whole numbers, and nothing is rounded before. *)
let (mean_exact @ total) (l : word list) (a : {a : t option list | is_slopes l a}) (side : {s : t | s = 0Z || s = 1Z}) (k : {k : t | 1Z <= k && k <= 4Z}) :
    {u : unit | let n = number_at l 2Z in let all = land_sum l side k 8Z n false in let part = land_sum l side k 8Z n true in match out a (at_mean side k) with Some v -> 0Z < all && 2Z * part - all < 2Z * (v * all) && 2Z * (v * all) <= 2Z * part + all | None -> true} =
  mean_stands l a side k; let n = number_at l 2Z in sums_are l side k 8Z n; let o = at_mean side k in let part = land_in_use l side k 8Z n in let all = land_all l side k 8Z n in is_quotient_def a o (use_reason l side k) part all;
  match out a o with Some v -> is_nearest_def part all v | None -> ()
(* The number beside a mean is that of the watersheds that count, and the mean is there when they are enough and weigh something together. *)
let (mean_there @ total) (l : word list) (a : {a : t option list | is_slopes l a}) (side : {s : t | s = 0Z || s = 1Z}) (k : {k : t | 1Z <= k && k <= 4Z}) :
    {u : unit | let n = number_at l 2Z in let c = counted l side k 8Z n in gives a (16Z + 4Z * side + k) c
      && (match out a (at_mean side k) with Some _ -> true | None -> false) === ((c = n || (number_at l 4Z = 1Z && 1Z <= c)) && 0Z < land_sum l side k 8Z n false)} =
  mean_stands l a side k; let n = number_at l 2Z in sums_are l side k 8Z n; let o = at_mean side k in let part = land_in_use l side k 8Z n in let all = land_all l side k 8Z n in is_quotient_def a o (use_reason l side k) part all;
  use_reason_def l side k; no_answer_if_def (all <= 0Z); let g = if number_at l 4Z = 1Z && 1Z <= land_used l side k 8Z n then 0Z else land_lack l side k 8Z n in or_else_def g (no_answer_if (all <= 0Z))
