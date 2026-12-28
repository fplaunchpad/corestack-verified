(* Drought, dry spells, onset and the running total are those that [plain_report.ml] says. *)
open Values
open Plain
open Plain_trend
open Plain_report
open Plain_input
open Report_spec

(* {1 Drought} *)

type label_list = {l : int iarray | Iarray.length l <= 53}

(* The library counts the entries with one code, [plain.ml] those with 2 or 3. *)
let rec (votes_plain @ total) (l : int iarray) (n : {n : int | 0 <= n && n <= 53}) :
    {u : unit | Bigint.equal (Bigint.of_int (Mode.votes l 2 n)) (number ((is_code l) 2) 0 n) && Bigint.equal (Bigint.of_int (Mode.votes l 3 n)) (number ((is_code l) 3) 0 n)
      && Bigint.equal (Bigint.of_int (Mode.votes l 2 n + Mode.votes l 3 n)) (number (is_dry l) 0 n)
      && 0 <= Mode.votes l 2 n && 0 <= Mode.votes l 3 n && Mode.votes l 2 n <= n && Mode.votes l 3 n <= n && Mode.votes l 2 n + Mode.votes l 3 n <= n} =
  Mode.votes_def l 2 n; Mode.votes_def l 3 n; none ((is_code l) 2) 0 0; none ((is_code l) 3) 0 0; none (is_dry l) 0 0;
  if n = 0 then () else begin
    votes_plain l (n - 1); is_code_def l 2 (n - 1); is_code_def l 3 (n - 1); is_dry_def l (n - 1);
    last_number ((is_code l) 2) 0 n; last_number ((is_code l) 3) 0 n; last_number (is_dry l) 0 n
  end
[@@decreases let n : int = n in n]

let (whole_plain @ total) (l : label_list) : {u : unit | whole_year l = (0 < Iarray.length l && Fill.every is_class l 0 (Iarray.length l))} =
  let n = Iarray.length l in whole_year_def l;
  if Fill.every is_class l 0 n then
    none_passes (is_strange l) n (fun k -> Fill.every_at is_class l k 0 n; is_class_def k (Iarray.Refined.get l k); between_def 0 3 (Iarray.Refined.get l k); item_def l k; is_strange_def l k)
  else begin
    let k = Fill.place is_class l 0 in
    Vox_iarray.at_get l k; is_class_def k (Iarray.Refined.get l k); between_def 0 3 (Iarray.Refined.get l k); item_def l k; is_strange_def l k; one_passes (is_strange l) n k
  end

let (year_plain @ total) (i : {i : input | valid i}) (y : {y : int | 0 <= y && y < i.n}) :
    {u : unit | (labelled i.labels) y = known_year i.labels y && Bigint.equal (Bigint.of_int (weeks_of i.labels 2 y)) (code_weeks i.labels 2 y) && Bigint.equal (Bigint.of_int (weeks_of i.labels 3 y)) (code_weeks i.labels 3 y)
      && Bigint.equal (Bigint.of_int (weeks_of i.labels 2 y + weeks_of i.labels 3 y)) (bad_weeks i.labels y)
      && 0 <= weeks_of i.labels 2 y && 0 <= weeks_of i.labels 3 y && weeks_of i.labels 2 y <= 53 && weeks_of i.labels 3 y <= 53 && weeks_of i.labels 2 y + weeks_of i.labels 3 y <= 53} =
  valid_def i; let labels = i.labels in
  Fill.every_at label_entry labels y 0 i.n; Vox_iarray.at_get labels y; let l = Iarray.Refined.get labels y in label_entry_def y l;
  labelled_def labels y; known_year_def labels y; weeks_of_def labels 2 y; weeks_of_def labels 3 y; code_weeks_def labels 2 y; code_weeks_def labels 3 y; bad_weeks_def labels y;
  whole_plain l; votes_plain l (Iarray.length l)

let rec (years_plain @ total) (i : {i : input | valid i}) (n : {n : int | 0 <= n && n <= i.n && n <= 100}) :
    {u : unit | Bigint.equal (Bigint.of_int (how_many (known_year i.labels) n)) (number (labelled i.labels) 0 n) && Bigint.equal (Bigint.of_int (how_many ((dry_year i.labels) i.weeks) n)) (number ((in_drought i.labels) i.weeks) 0 n)
      && 0 <= how_many ((dry_year i.labels) i.weeks) n && how_many ((dry_year i.labels) i.weeks) n <= how_many (known_year i.labels) n && how_many (known_year i.labels) n <= n} =
  how_many_def (known_year i.labels) n; how_many_def ((dry_year i.labels) i.weeks) n; none (labelled i.labels) 0 0; none ((in_drought i.labels) i.weeks) 0 0;
  if n = 0 then () else begin
    years_plain i (n - 1); year_plain i (n - 1); dry_year_def i.labels i.weeks (n - 1); in_drought_def i.labels i.weeks (n - 1);
    last_number (labelled i.labels) 0 n; last_number ((in_drought i.labels) i.weeks) 0 n
  end
[@@decreases let n : int = n in n]

let (category_plain @ total) (i : {i : input | valid i}) : {u : unit | drought_category i.labels i.n i.least i.weeks i.sure = category i.labels i.n i.least i.weeks i.sure} =
  let _ = gone in
  valid_def i; between_def 1 100 i.n; years_plain i i.n; drought_category_def i.labels i.n i.least i.weeks i.sure; category_def i.labels i.n i.least i.weeks i.sure;
  let d = how_many ((dry_year i.labels) i.weeks) i.n in let u = i.n - how_many (known_year i.labels) i.n in up_to_two_def d; up_to_two_def (d + u)

(* {1 The largest score and its year} *)

let rec (some_year @ total) (ok : (int -> bool) @ total stateless) (n : {n : long | Bigint.( < ) 0Z (number ok 0 n)}) : {y : int | 0 <= y && y < n && ok y} =
  ghost_ (if n = 0 then none ok 0 0 else last_number ok 0 n);
  if n = 0 then 0 else if ok (n - 1) then n - 1 else some_year ok (n - 1)
[@@decreases let n : int = n in n]

let (year_of_largest @ total) (score : (int -> int) @ total) (n : Bounds.years) (y : {y : int | 0 <= y && y < n && present spells (score y)}) :
    {m : int | 0 <= m && m < n && present spells (score m) && largest spells score n = score m} =
  let rule = { Best.largest = true; tie = Best.First; range = spells } in
  ghost_ (largest_def spells score n; Best.none_better rule score score n y; Best.best_range rule score score n);
  Best.best rule score score n

type weeks_places = { m : int; s : int }

let (weeks_plain @ total) (i : {i : input | valid i}) : {w : weeks_places | is_weeks i.labels i.n i.least i.peak w.m w.s (drought_weeks i.labels i.n i.least i.peak)} =
  let _ = gone in
  let l = i.labels in let n = i.n in let q = ghost_ (drought_weeks l n i.least i.peak) in
  ghost_ (valid_def i; between_def 1 100 n; good_arguments_def i; between_def 1 100 i.least; between_def 0 1 i.peak; years_plain i n; drought_weeks_def l n i.least i.peak);
  if how_many (known_year l) n < i.least then begin ghost_ (is_weeks_def l n i.least i.peak 0 0 q); { m = 0; s = 0 } end
  else begin
    let y = some_year (labelled l) n in
    ghost_ (year_plain i y; moderate_def l y; severe_def l y; dry_weeks_def l y);
    let f = moderate l in let g = severe l in let h = dry_weeks l in
    ghost_ (present_def spells (f y); present_def spells (g y); present_def spells (h y));
    if i.peak = 1 then begin
      let m = year_of_largest h n y in
      ghost_ (present_def spells (h m); dry_weeks_def l m; year_plain i m; is_weeks_def l n i.least i.peak m m q; year_of_def m n;
        none_passes ((more_bad l) m) n (fun y -> more_bad_def l m y; year_plain i y; dry_weeks_def l y; if known_year l y then begin present_def spells (h y); Found.largest_is spells h n y end else ()));
      { m; s = m }
    end else begin
      let m = year_of_largest f n y in let s = year_of_largest g n y in
      ghost_ (present_def spells (f m); moderate_def l m; year_plain i m; present_def spells (g s); severe_def l s; year_plain i s; is_weeks_def l n i.least i.peak m s q; year_of_def m n; year_of_def s n;
        none_passes (((more_of_code l) 2) m) n (fun y -> more_of_code_def l 2 m y; year_plain i y; moderate_def l y; if known_year l y then begin present_def spells (f y); Found.largest_is spells f n y end else ());
        none_passes (((more_of_code l) 3) s) n (fun y -> more_of_code_def l 3 s y; year_plain i y; severe_def l y; if known_year l y then begin present_def spells (g y); Found.largest_is spells g n y end else ()));
      { m; s }
    end
  end

(* {1 Spells} *)

let (spell_max_plain @ total) (i : {i : input | valid i}) :
    {m : int | if enough i.spell i.n i.least then is_most i.spell i.n m && spell_max i.spell i.n i.least = item i.spell m else spell_max i.spell i.n i.least = -1_000_000_000_000} =
  let _ = gone in
  let a = i.spell in let n = i.n in
  ghost_ (valid_def i; good_lists_def i; between_def 1 100 n; good_arguments_def i; between_def 1 100 i.least; spell_max_def a n i.least; enough_def a n i.least;
    count_plain spells a n (fun y -> Bounds.present_or_missing spells a n y));
  if Means.count spells a 0 n < i.least then 0
  else begin
    let y = some_year (here a) n in
    let f = item a in
    ghost_ (here_def a y; Bounds.present_or_missing spells a n y; known_def spells a y);
    let m = year_of_largest f n y in
    ghost_ (is_most_def a n m; year_of_def m n; here_def a m; present_def spells (f m);
      none_passes ((higher a) m) n (fun y -> higher_def a m y; both_def a a m; both_def a a y; Bounds.present_or_missing spells a n y; known_def spells a y;
        if item a y <> -1_000_000_000_000 then Found.largest_is spells f n y else ()));
    m
  end

(* {1 Onset} *)

(* The day number written out is that of the definition, and a later date has a larger one. *)
let (date_plain @ total) (v : {v : int | is_day v}) : {u : unit | date v = before (month_of v) + day_of v} =
  is_day_def v; month_of_def v; day_of_def v; let m = month_of v in between_def 3 12 m; between_def 1 (days_in m) (day_of v); date_def v;
  before_def 12; before_def 11; before_def 10; before_def 9; before_def 8; before_def 7; before_def 6; before_def 5; before_def 4; before_def 3; before_def 2; before_def 1;
  days_in_def 12; days_in_def 11; days_in_def 10; days_in_def 9; days_in_def 8; days_in_def 7; days_in_def 6; days_in_def 5; days_in_def 4; days_in_def 3; days_in_def 2; days_in_def 1;
  if m = 3 || m = 4 || m = 5 || m = 6 || m = 7 || m = 8 || m = 9 || m = 10 || m = 11 then () else ()

let (later @ total) (v : {v : int | is_date v && v <> -1_000_000_000_000}) (w : {w : int | is_date w && w <> -1_000_000_000_000 && v < w}) : {u : unit | date v < date w} =
  is_date_def v; is_date_def w; date_def v; date_def w

let (onset_date @ total) (i : {i : input | valid i}) (y : {y : int | 0 <= y && y < i.n && item i.onset y <> -1_000_000_000_000}) :
    {u : unit | is_date (item i.onset y) && day_number i.onset y = date (item i.onset y)} =
  let _ = gone in
  year_good i y; good_year_def i y; date_is_day (item i.onset y); day_number_def i.onset y; date_plain (item i.onset y)

type onset_places = { first : int; last : int }

let (onset_plain @ total) (i : {i : input | valid i}) :
    {w : onset_places | if enough i.onset i.n i.least then
        is_least i.onset i.n w.first && is_most i.onset i.n w.last && onset_at false i.onset i.n i.least = item i.onset w.first && onset_at true i.onset i.n i.least = item i.onset w.last
        && onset_range i.onset i.n i.least = date (item i.onset w.last) - date (item i.onset w.first)
      else onset_at false i.onset i.n i.least = -1_000_000_000_000 && onset_at true i.onset i.n i.least = -1_000_000_000_000 && onset_range i.onset i.n i.least = -1_000_000_000_000} =
  let _ = gone in
  let a = i.onset in let n = i.n in
  ghost_ (valid_def i; between_def 1 100 n; good_arguments_def i; between_def 1 100 i.least; enough_def a n i.least; onset_present_def a n;
    onset_at_def false a n i.least; onset_at_def true a n i.least; onset_range_def a n i.least; count_plain days a n (fun y -> Bounds.onset_or_missing i y));
  if onset_present a n < i.least then { first = 0; last = 0 }
  else begin
    let y = ghost_ (some_year (here a) n) in
    ghost_ (here_def a y; Bounds.onset_or_missing i y; Found.first_and_last i y);
    let first = onset_year false a n in let last = onset_year true a n in
    ghost_ (Bounds.onset_or_missing i first; Bounds.onset_or_missing i last; onset_date i first; onset_date i last;
      is_least_def a n first; is_most_def a n last; year_of_def first n; year_of_def last n; here_def a first; here_def a last;
      none_passes ((lower a) first) n (fun y -> lower_def a first y; both_def a a first; both_def a a y;
        if item a y <> -1_000_000_000_000 && item a y < item a first then begin Bounds.onset_or_missing i y; Found.first_and_last i y; onset_date i y; later (item a y) (item a first) end else ());
      none_passes ((higher a) last) n (fun y -> higher_def a last y; both_def a a last; both_def a a y;
        if item a y <> -1_000_000_000_000 && item a last < item a y then begin Bounds.onset_or_missing i y; Found.first_and_last i y; onset_date i y; later (item a last) (item a y) end else ()));
    { first; last }
  end

(* {1 The running total} *)

let (running_plain @ total) (i : {i : input | valid i}) (t : {t : int iarray | Iarray.length t = i.n && Fill.every (is_total i.storage) t 0 i.n}) (y : {y : int | 0 <= y && y < i.n}) :
    {u : unit | ((adds_up i.storage) t) y} =
  let _ = gone in
  let a = i.storage in let n = i.n in
  valid_def i; good_lists_def i; between_def 1 100 n; adds_up_def a t y;
  let (total @ total) (y : {y : int | 0 <= y && y < n}) :
      {u : unit | item t y = (if Means.count change a 0 (y + 1) = y + 1 then Means.sum change a 0 (y + 1) else -1_000_000_000_000) && (item t y = -1_000_000_000_000) = (Means.count change a 0 (y + 1) <> y + 1)} =
    Fill.every_at (is_total a) t y 0 n; item_def t y; is_total_def a y (item t y); Means.total_def change a 0 (y + 1) Tools.missing; Bounds.total_or_missing a y (item t y) in
  total y; Means.count_def change a 0 (y + 1); Means.sum_def change a 0 (y + 1); Bounds.present_or_missing change a n y; Means.ranges change a 0 y;
  if y = 0 then begin Means.count_def change a 0 0; Means.sum_def change a 0 0 end else total (y - 1)

(* {1 The other way round}  Only the figures of the report are what [plain_report.ml] says. *)

let (none_at @ total) (ok : (int -> bool) @ total stateless) (n : {n : long | Bigint.equal (number ok 0 n) 0Z}) (y : {y : int | 0 <= y && y < n}) : {u : unit | not (ok y)} =
  if ok y then one_passes ok n y else ()

let (weeks_only @ total) (i : {i : input | valid i}) (m : int) (s : int) (q : {q : int | is_weeks i.labels i.n i.least i.peak m s q}) : {u : unit | q = drought_weeks i.labels i.n i.least i.peak} =
  let l = i.labels in let n = i.n in let w = weeks_plain i in let p = drought_weeks l n i.least i.peak in
  valid_def i; between_def 1 100 n; is_weeks_def l n i.least i.peak m s q; is_weeks_def l n i.least i.peak w.m w.s p;
  year_of_def m n; year_of_def s n; year_of_def w.m n; year_of_def w.s n;
  if Bigint.( < ) (number (labelled l) 0 n) (Bigint.of_int i.least) then ()
  else if i.peak = 1 then begin
    none_at ((more_bad l) m) n w.m; none_at ((more_bad l) w.m) n m; more_bad_def l m w.m; more_bad_def l w.m m
  end else begin
    let f = ((more_of_code l) 2) m in let f' = ((more_of_code l) 2) w.m in let g = ((more_of_code l) 3) s in let g' = ((more_of_code l) 3) w.s in
    none_at f n w.m; none_at f' n m; none_at g n w.s; none_at g' n s;
    more_of_code_def l 2 m w.m; more_of_code_def l 2 w.m m; more_of_code_def l 3 s w.s; more_of_code_def l 3 w.s s
  end

let (one_most @ total) (a : int iarray) (n : Bounds.years) (m : {m : int | is_most a n m}) (k : {k : int | is_most a n k}) : {u : unit | item a m = item a k} =
  is_most_def a n m; is_most_def a n k; year_of_def m n; year_of_def k n; here_def a m; here_def a k;
  none_at ((higher a) m) n k; none_at ((higher a) k) n m; higher_def a m k; higher_def a k m; both_def a a m; both_def a a k

let (one_least @ total) (a : int iarray) (n : Bounds.years) (m : {m : int | is_least a n m}) (k : {k : int | is_least a n k}) : {u : unit | item a m = item a k} =
  is_least_def a n m; is_least_def a n k; year_of_def m n; year_of_def k n; here_def a m; here_def a k;
  none_at ((lower a) m) n k; none_at ((lower a) k) n m; lower_def a m k; lower_def a k m; both_def a a m; both_def a a k

let rec (running_only @ total) (i : {i : input | valid i})
    (t : {t : int iarray | Iarray.length t = i.n && Bigint.equal (number ((adds_up i.storage) t) 0 i.n) (Bigint.of_int i.n)}) (y : {y : int | 0 <= y && y < i.n}) :
    {u : unit | (is_total i.storage) y (item t y)} =
  let _ = gone in
  let a = i.storage in let n = i.n in
  valid_def i; good_lists_def i; between_def 1 100 n; each_passes ((adds_up a) t) n y; adds_up_def a t y;
  is_total_def a y (item t y); Means.total_def change a 0 (y + 1) Tools.missing;
  Means.count_def change a 0 (y + 1); Means.sum_def change a 0 (y + 1); Bounds.present_or_missing change a n y; Means.ranges change a 0 y;
  if y = 0 then begin Means.count_def change a 0 0; Means.sum_def change a 0 0 end
  else begin
    running_only i t (y - 1); Bounds.total_or_missing a (y - 1) (item t (y - 1)); is_total_def a (y - 1) (item t (y - 1)); Means.total_def change a 0 y Tools.missing
  end
[@@decreases let y : int = y in y]
