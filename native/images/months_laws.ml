(* Section 6b, months: what months_spec.ml reads and refuses is what months_plain.ml does, and the months of each pixel are right. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec
open Month_spec
open Months_spec
open Plain
open Common_plain
open Figures_plain
open Months_plain
open Common_laws

(* {1 The groups of words} *)

let (ways_first_is @ total) (l : word list) :
    {u : unit | match ways_first l with
      | None -> not (all_numbers l 1Z 6Z)
      | Some g -> all_numbers l 1Z 6Z && g.way_ = number_at l 1Z && g.p_ = number_at l 2Z && g.q_ = number_at l 3Z && g.r_ = number_at l 4Z && g.s_ = number_at l 5Z && g.end_ = number_at l 6Z && g.later === words_from l 7Z} =
  ways_first_def l; words_from_def l 0Z; Figures_laws.seven_on l 1Z; word_on l 0Z; word_on l 1Z; word_on l 2Z; word_on l 3Z; word_on l 4Z; word_on l 5Z; word_on l 6Z
let (month_second_is @ total) (l : word list) :
    {u : unit | match month_second (words_from l 7Z) with
      | None -> not (all_numbers l 7Z 7Z && all_numbers l 14Z 1Z)
      | Some g -> all_numbers l 7Z 7Z && all_numbers l 14Z 1Z && g.step_ = number_at l 7Z && g.low_ = number_at l 8Z && g.high_ = number_at l 9Z && g.by_ = number_at l 10Z && g.what_by = number_at l 11Z && g.least_ = number_at l 12Z && g.a_month = number_at l 13Z && g.b_month = number_at l 14Z && g.later_two === words_from l 15Z} =
  month_second_def (words_from l 7Z); Figures_laws.seven_on l 7Z; all_numbers_def l 14Z 1Z; all_numbers_def l 15Z 0Z; word_on l 7Z; word_on l 8Z; word_on l 9Z; word_on l 10Z; word_on l 11Z; word_on l 12Z; word_on l 13Z; word_on l 14Z
let (cell_third_is @ total) (l : word list) :
    {u : unit | match cell_third (words_from l 15Z) with
      | None -> not (all_numbers l 15Z 4Z)
      | Some g -> all_numbers l 15Z 4Z && g.a_cell = number_at l 15Z && g.b_cell = number_at l 16Z && g.pixels_ = number_at l 17Z && g.images_ = number_at l 18Z && g.later_three === words_from l 19Z && 19Z <= amount l} =
  cell_third_def (words_from l 15Z); all_numbers_def l 15Z 4Z; all_numbers_def l 16Z 3Z; all_numbers_def l 17Z 2Z; all_numbers_def l 18Z 1Z; all_numbers_def l 19Z 0Z; word_on l 15Z; word_on l 16Z; word_on l 17Z; word_on l 18Z
let (eighteen @ total) (l : word list) : {u : unit | all_numbers l 1Z 18Z === (all_numbers l 1Z 6Z && all_numbers l 7Z 7Z && all_numbers l 14Z 1Z && all_numbers l 15Z 4Z)} =
  Figures_laws.all_split l 1Z 6Z 12Z; Figures_laws.all_split l 7Z 7Z 5Z; Figures_laws.all_split l 14Z 1Z 4Z

(* {1 What stands at the places} *)

let[@def] rec dates_at (l : word list) (i : t) (n : t) : date list = if n <= 0Z then [] else { begins = number_at l i; lasts = number_at l (i + 1Z) } :: dates_at l (i + 2Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec stored_at (l : word list) (j : t) (n : t) : t option list = if n <= 0Z then [] else (match word_at l j with Word v -> v | Odd -> None) :: stored_at l (j + 1Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec sums_at (x : validity) (l : word list) (i : t) (j : t) (n : t) : sum list =
  if n <= 0Z then [] else { first_ = number_at l i; value_ = taken_as x (match word_at l j with Word v -> v | Odd -> None); span = number_at l (i + 1Z) } :: sums_at x l (i + 2Z) (j + 1Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec pixels_there (x : validity) (l : word list) (o : t) (m : t) (n : t) : pixel list =
  if m <= 0Z then [] else { weight_ = number_at l o; sums = sums_at x l 19Z (o + 1Z) n; numbers = stored_at l (o + 1Z) n } :: pixels_there x l (o + 1Z + n) (m - 1Z) n
[@@decreases if m < 0Z then 0Z else m]
let rec (dates_are @ total) (l : word list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) :
    {u : unit | match dates_of n (words_from l i) with None -> not (all_numbers l i (2Z * n)) | Some r -> all_numbers l i (2Z * n) && r.dates === dates_at l i n && r.behind_dates === words_from l (i + 2Z * n)} =
  dates_of_def n (words_from l i); dates_at_def l i n; all_numbers_def l i (2Z * n); if n = 0Z then () else begin all_numbers_def l (i + 1Z) (2Z * n - 1Z); word_on l i; word_on l (i + 1Z); dates_are l (i + 2Z) (n - 1Z) end
[@@decreases n]
let (a_word @ total) (l : word list) (j : t) : {u : unit | Value_plain.is_word l j === (match word_at l j with Odd -> false | Word _ -> true)} = word_told l j; Value_plain.is_word_def l j
let rec (series_are @ total) (x : validity) (l : word list) (i : t) (j : {j : t | 0Z <= j}) (n : {n : t | 0Z <= n}) :
    {u : unit | match series_of x (dates_at l i n) (words_from l j) with
      | None -> not (all_words l j n)
      | Some r -> all_words l j n && r.sums_ === sums_at x l i j n && r.stored === stored_at l j n && r.behind_series === words_from l (j + n)} =
  let d = dates_at l i n in dates_at_def l i n; series_of_def x d (words_from l j); all_words_def l j n; sums_at_def x l i j n; stored_at_def l j n;
  if n = 0Z then () else begin step_on l j; a_word l j; series_are x l (i + 2Z) (j + 1Z) (n - 1Z) end
[@@decreases n]
let (grown @ total) (m : {m : t | 1Z <= m}) (n : {n : t | 0Z <= n}) : {u : unit | m * (n + 1Z) = (m - 1Z) * (n + 1Z) + n + 1Z && 0Z <= (m - 1Z) * (n + 1Z)} = ()
(* Words at [n] places are within the line. *)
let rec (words_end @ total) (l : word list) (j : {j : t | 0Z <= j && j <= amount l}) (n : {n : t | 0Z <= n}) : {u : unit | not (all_words l j n) || j + n <= amount l} =
  all_words_def l j n; if n = 0Z then () else begin a_word l j; step_on l j; if j < amount l then words_end l (j + 1Z) (n - 1Z) else () end
[@@decreases n]
let rec (pixels_are @ total) (x : validity) (l : word list) (n : {n : t | 0Z <= n}) (o : {o : t | 0Z <= o && o <= amount l}) (m : {m : t | 0Z <= m}) :
    {u : unit | match pixels_of x (dates_at l 19Z n) m (words_from l o) with None -> not (are_pixels l o m n && amount l = o + m * (n + 1Z)) | Some p -> are_pixels l o m n && amount l = o + m * (n + 1Z) && p === pixels_there x l o m n} =
  let d = dates_at l 19Z n in let w = words_from l o in pixels_of_def x d m w; are_pixels_def l o m n; pixels_there_def x l o m n; amount_from l o; amount_def w;
  if m = 0Z then (match w with [] -> () | _ :: r -> words_up r)
  else begin
    word_on l o; series_are x l 19Z (o + 1Z) n; let _ : {u : unit | m * (n + 1Z) = (m - 1Z) * (n + 1Z) + n + 1Z && 0Z <= (m - 1Z) * (n + 1Z)} = grown m n in
    (if o < amount l then words_end l (o + 1Z) n else ()); if is_number l o && all_words l (o + 1Z) n then pixels_are x l n (o + 1Z + n) (m - 1Z) else () end
[@@decreases m]

(* {1 What the words of a line ask} *)

let[@def] month_asked_at (l : word list) : month_group =
  { step_ = number_at l 7Z; low_ = number_at l 8Z; high_ = number_at l 9Z; by_ = number_at l 10Z; what_by = number_at l 11Z; least_ = number_at l 12Z; a_month = number_at l 13Z; b_month = number_at l 14Z; later_two = words_from l 15Z }
let[@def] cell_asked_at (l : word list) : cell_group = { a_cell = number_at l 15Z; b_cell = number_at l 16Z; pixels_ = number_at l 17Z; images_ = number_at l 18Z; later_three = words_from l 19Z }
let[@def] validity_at (l : word list) : validity = { looked_at = number_at l 7Z = 1Z; low = number_at l 8Z; high = number_at l 9Z }
let[@def] all_pixels (l : word list) : pixel list = pixels_there (validity_at l) l (pixels_at l) (number_at l 17Z) (number_at l 18Z)
let (zoneless_is @ total) (l : word list) : {u : unit | zoneless_line l === Figures_laws.windows_words (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) 0Z} =
  zoneless_line_def l; Figures_laws.windows_words_def (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) 0Z; copied_def l 1Z; copied_def l 2Z; copied_def l 3Z; copied_def l 4Z; copied_def l 5Z; copied_def l 6Z
let (group_is @ total) (l : word list) : {u : unit | is_month_group (month_asked_at l) === (is_yes_or_no l 7Z && (number_at l 7Z = 1Z || (is_nil l 8Z && is_nil l 9Z)) && is_yes_or_no l 10Z && is_yes_or_no l 11Z)} =
  let g = month_asked_at l in month_asked_at_def l; is_month_group_def g; Figures_laws.choice_said g.step_; Figures_laws.choice_said g.by_; Figures_laws.choice_said g.what_by; is_yes_or_no_def l 7Z; is_yes_or_no_def l 10Z; is_yes_or_no_def l 11Z; is_nil_def l 8Z; is_nil_def l 9Z
let rec (numbers_end @ total) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) (n : {n : t | 0Z <= n}) : {u : unit | not (all_numbers l i n) || i + n <= amount l} =
  all_numbers_def l i n; if n = 0Z then () else begin word_on l i; if i < amount l then numbers_end l (i + 1Z) (n - 1Z) else () end
[@@decreases n]
let (cell_read_is @ total) (l : word list) :
    {u : unit | match cell_read l with
      | None -> not (months_question l)
      | Some r ->
        months_question l && (match Figures_laws.ways_asked l with Some x -> r.cell_asked === { ways_in = x; month_in = month_asked_at l; cell_in = cell_asked_at l } | None -> false)
        && r.days_in === dates_at l 19Z (number_at l 18Z) && r.pixels === all_pixels l} =
  cell_read_def l; months_question_def l; eighteen l; ways_first_is l; month_second_is l; cell_third_is l; zoneless_is l; Figures_laws.ways_asked_def l; month_asked_at_def l; cell_asked_at_def l; group_is l;
  Figures_laws.windows_read (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) 0Z; validity_at_def l; validity_of_def (month_asked_at l); all_pixels_def l; pixels_at_def l;
  let m = number_at l 17Z in let n = number_at l 18Z in
  if all_numbers l 1Z 18Z && 0Z <= m && 0Z <= n then begin
    dates_are l 19Z n; numbers_end l 19Z (2Z * n); if all_numbers l 19Z (2Z * n) then pixels_are (validity_at l) l n (19Z + 2Z * n) m else () end
  else ()

(* {1 The refusals} *)

let rec (dates_fine_is @ total) (l : word list) (i : t) (n : {n : t | 0Z <= n}) : {u : unit | dates_fine (dates_at l i n) === not (dates_wrong l i n)} =
  let d = dates_at l i n in dates_at_def l i n; dates_fine_def d; dates_wrong_def l i n;
  if n = 0Z then () else begin dates_at_def l (i + 2Z) (n - 1Z); dates_fine_is l (i + 2Z) (n - 1Z); is_day_def (number_at l i); range_is 0Z (number_at l i) 84_005Z; range_is 1Z (number_at l (i + 1Z)) 8Z end
[@@decreases n]
let rec (numbers_fine_is @ total) (l : word list) (j : t) (n : {n : t | 0Z <= n && all_words l j n}) : {u : unit | numbers_fine (stored_at l j n) === not (some_too_far l j n)} =
  stored_at_def l j n; numbers_fine_def (stored_at l j n); some_too_far_def l j n; all_words_def l j n;
  if n = 0Z then () else begin a_word l j; (match word_at l j with Word v -> Value_laws.up_to_is l j 1_000_000Z v | Odd -> ()); numbers_fine_is l (j + 1Z) (n - 1Z) end
[@@decreases n]
let rec (pixels_fine_is @ total) (x : validity) (l : word list) (o : t) (m : {m : t | 0Z <= m}) (n : {n : t | 0Z <= n && are_pixels l o m n}) :
    {u : unit | let p = pixels_there x l o m n in pixels_fine p === not (odd_numbers l o m n) && weights_fine p === not (odd_weights l o m n)} =
  let p = pixels_there x l o m n in pixels_there_def x l o m n; pixels_fine_def p; weights_fine_def p; odd_numbers_def l o m n; odd_weights_def l o m n; are_pixels_def l o m n;
  if m = 0Z then () else begin numbers_fine_is l (o + 1Z) n; range_is 1Z (number_at l o) 1_000_000_000_000Z; pixels_fine_is x l (o + 1Z + n) (m - 1Z) n end
[@@decreases m]
let (month_reasons @ total) (a : bool) (b : bool) (c : bool) (d : bool) (e : bool) (f : bool) (g : bool) :
    {u : unit | first_reason [ { code = 11Z; holds_ = a }; { code = 13Z; holds_ = b }; { code = 19Z; holds_ = c }; { code = 15Z; holds_ = d }; { code = 20Z; holds_ = e }; { code = 17Z; holds_ = f }; { code = 31Z; holds_ = g } ]
      = (if a then 11Z else if b then 13Z else if c then 19Z else if d then 15Z else if e then 20Z else if f then 17Z else if g then 31Z else 0Z)} =
  let c2 = { code = 13Z; holds_ = b } in let c3 = { code = 19Z; holds_ = c } in let c4 = { code = 15Z; holds_ = d } in let c5 = { code = 20Z; holds_ = e } in let c6 = { code = 17Z; holds_ = f } in let c7 = { code = 31Z; holds_ = g } in
  first_reason_def [ { code = 11Z; holds_ = a }; c2; c3; c4; c5; c6; c7 ]; first_reason_def [ c2; c3; c4; c5; c6; c7 ]; first_reason_def [ c3; c4; c5; c6; c7 ]; first_reason_def [ c4; c5; c6; c7 ]; first_reason_def [ c5; c6; c7 ]; first_reason_def [ c6; c7 ]; first_reason_def [ c7 ]; first_reason_def []
let[@def] cell_question (l : word list) (x : ways) : cell_asked = { ways_in = x; month_in = month_asked_at l; cell_in = cell_asked_at l }
let (cell_refused @ total) (l : {l : word list | months_question l}) (x : {x : ways | Figures_laws.ways_asked l === Some x}) :
    {u : unit | cell_refusal (cell_question l x) (dates_at l 19Z (number_at l 18Z)) (all_pixels l) = first_reason (months_checks l)} =
  let m = number_at l 17Z in let n = number_at l 18Z in let lo = number_at l 8Z in let hi = number_at l 9Z in let v = validity_at l in let o = pixels_at l in months_question_def l; Figures_laws.ways_asked_def l; cell_question_def l x; let q = cell_question l x in
  cell_refusal_def q (dates_at l 19Z n) (all_pixels l); months_checks_def l; month_asked_at_def l; cell_asked_at_def l; validity_at_def l; validity_of_def (month_asked_at l); validity_fine_def v; all_pixels_def l; zoneless_is l;
  Figures_laws.windows_read (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) 0Z; dates_fine_is l 19Z n; pixels_fine_is v l o m n; range_is 1Z m 1_000Z; range_is (-1_000_000_000Z) lo 1_000_000_000Z; range_is (-1_000_000_000Z) hi 1_000_000_000Z;
  range_is 1Z (number_at l 12Z) 366Z; Figures_laws.scale_is l 13Z; Figures_laws.scale_is l 15Z; let wl = zoneless_line l in
  month_reasons (Window_plain.windows_window wl) (Window_plain.windows_size wl || 1_001Z <= n || outside 1Z m 1_000Z) (dates_wrong l 19Z n) (odd_numbers l o m n || outside (-1_000_000_000Z) lo 1_000_000_000Z || outside (-1_000_000_000Z) hi 1_000_000_000Z || hi < lo)
    (outside 1Z (number_at l 12Z) 366Z) (Figure_plain.odd_scale l 13Z || Figure_plain.odd_scale l 15Z) (odd_weights l o m n)
