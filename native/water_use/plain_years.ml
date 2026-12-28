(* The drought of all years a second time, from the numbers of the answer; that the order of the years does not
   count; what a month depends on; and why an input is refused. *)
open Values
open Water_spec
open Plain
open Plain.Exact

(* {1 The season}  As a set: for each place its calendar month, and whether that is in the season. *)

let[@def] month_of (k : int) = if k < 6 then k + 7 else k - 5

type what = Values_there | Dry_ones | Sum_of_values

let[@def] worth (what : what) (limit : int) (v : int) =
  if v = gone then 0 else match what with Values_there -> 1 | Dry_ones -> if v <= limit then 1 else 0 | Sum_of_values -> v

let[@def] term (what : what) (limit : int) (season : int list) (m : row) (k : int) = if has (month_of k) season then worth what limit (item m k) else 0

(* Over the first [n] months of the crop year. *)
let[@def] rec months_to (what : what) (limit : int) (l : int list) (m : row) (n : int) =
  if 0 < n then months_to what limit l m (n - 1) + term what limit l m (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] in_season (what : what) (limit : int) (l : int list) (m : row) = months_to what limit l m 12

(* The same by the list. *)
let[@def] rec by_list (what : what) (limit : int) (l : int list) (m : row) =
  match l with [] -> 0 | c :: later -> worth what limit (item m (place c)) + by_list what limit later m

let (places_say @ total) (c : {c : int | 1 <= c && c <= 12}) (k : month) : {u : unit | (month_of k = c) = (place c = k) && 0 <= place c && place c < 12} =
  ghost_ (place_def c; month_of_def k)

type season = {l : int list | season_good l}

let (term_step @ total) (what : what) (limit : int) (l : season) (m : row) (k : month) :
    {u : unit | match l with
      | [] -> term what limit l m k = 0
      | c :: later -> term what limit l m k = term what limit later m k + (if k = place c then worth what limit (item m k) else 0)} =
  ghost_ (term_def what limit l m k; season_good_def l; has_def (month_of k) l;
    match l with [] -> () | c :: later -> term_def what limit later m k; places_say c k)

let rec (one_more @ total) (what : what) (limit : int) (l : season) (m : row) (n : {n : int | 0 <= n && n <= 12}) :
    {u : unit | match l with
      | [] -> months_to what limit l m n = 0
      | c :: later -> months_to what limit l m n = months_to what limit later m n + (if place c < n then worth what limit (item m (place c)) else 0)} =
  ghost_ (months_to_def what limit l m n; season_good_def l;
    (match l with [] -> () | c :: later -> months_to_def what limit later m n; places_say c 0);
    if 0 < n then begin term_step what limit l m (n - 1); one_more what limit l m (n - 1) end; ())
[@@decreases let n : int = n in n]

let rec (list_is_set @ total) (what : what) (limit : int) (l : season) (m : row) : {u : unit | by_list what limit l m = in_season what limit l m} =
  ghost_ (by_list_def what limit l m; in_season_def what limit l m; season_good_def l; one_more what limit l m 12;
    match l with [] -> () | c :: later -> list_is_set what limit later m; in_season_def what limit later m; places_say c 0)

(* {1 A year} *)

(* The mean of numbers that are not negative, a half up. *)
let[@def] middle (s : int) (c : int) = if 0 < c then Int.Refined.div (2 * s + c) (2 * c) else gone

let (middle_is @ total) (s : {s : int | 0 <= s && s <= 1_000_000_000_000_000}) (c : {c : int | 0 < c && c <= 1000}) : {u : unit | round s c = middle s c} =
  ghost_ (round_says s c; nearest_def s c (round s c); middle_def s c;
    let n = 2 * s + c in let d = 2 * c in let q = Int.Refined.div n d in let r = Int.Refined.rem n d in
    let bd = Bigint.of_int d in let bq = Bigint.of_int q in
    let _ : {u : unit | Bigint.of_int n = Bigint.add (Bigint.mul bd bq) (Bigint.of_int r)} = () in
    let p = Bigint.of_int (round s c) in
    let _ : {u : unit | Bigint.mul bd p = Bigint.mul (Bigint.mul 2Z p) (Bigint.of_int c)} = () in
    let _ : {u : unit | Bigint.mul bd (Bigint.add p 1Z) = Bigint.mul (Bigint.mul 2Z (Bigint.add p 1Z)) (Bigint.of_int c)} = () in
    if Bigint.( < ) p bq then Scaled.Order.larger bd (Bigint.add p 1Z) bq else if Bigint.( < ) bq p then Scaled.Order.larger bd (Bigint.add bq 1Z) p;
    ())

(* From the MAI of the answer. *)
let[@def] state_says (a : arguments) (m : row) : state =
  let c = in_season Values_there a.limit a.season m in
  if c < a.need then Unknown
  else if in_season Dry_ones a.limit a.season m < a.dry then No_drought
  else Drought (middle (in_season Sum_of_values a.limit a.season m) c)

let rec (lists_say @ total) (again : int) (y : good_year) (m : {m : row | row_of ((mai again) y) m}) (limit : int) (l : season) :
    {u : unit | by_list Values_there limit l m = seen ((mai again) y) l && by_list Dry_ones limit l m = dry_months ((mai again) y) limit l
      && by_list Sum_of_values limit l m = sum_present ((mai again) y) l} =
  ghost_ (by_list_def Values_there limit l m; by_list_def Dry_ones limit l m; by_list_def Sum_of_values limit l m; season_good_def l;
  seen_def ((mai again) y) l; dry_months_def ((mai again) y) limit l; sum_present_def ((mai again) y) l;
  match l with
  | [] -> ()
  | c :: later ->
    lists_say again y m limit later; places_say c 0; let k = place c in Water.row_at ((mai again) y) m k;
    worth_def Values_there limit (item m k); worth_def Dry_ones limit (item m k); worth_def Sum_of_values limit (item m k))

let (state_law @ total) (a : Water.arguments_ok) (y : good_year) (m : {m : row | row_of ((mai a.again) y) m}) : {u : unit | state a y === state_says a m} =
  ghost_ (arguments_good_def a; let l = a.season in let limit = a.limit in
    lists_say a.again y m limit l; list_is_set Values_there limit l m; list_is_set Dry_ones limit l m; list_is_set Sum_of_values limit l m;
    state_def a y; state_says_def a m;
    let #{ Water.seen; dry; sum } = Water.season_of a.again y m limit l 12 in
    if seen < a.need then () else middle_is sum seen)

(* {1 All years}  Over the years of the answer. *)

let[@def] rec drought_years (a : arguments) (l : year_result list) =
  match l with [] -> 0 | r :: later -> (match state_says a r.mai12 with Drought _ -> 1 | Unknown | No_drought -> 0) + drought_years a later
let[@def] rec known_years (a : arguments) (l : year_result list) =
  match l with [] -> 0 | r :: later -> (match state_says a r.mai12 with Unknown -> 0 | Drought _ | No_drought -> 1) + known_years a later
let[@def] rec all_years (l : year_result list) = match l with [] -> 0 | _ :: later -> 1 + all_years later
let[@def] rec of_means (a : arguments) (l : year_result list) =
  match l with [] -> 0 | r :: later -> (match state_says a r.mai12 with Drought m -> m | Unknown | No_drought -> 0) + of_means a later

let[@def] drought_says (a : arguments) (r : answer) =
  let d = drought_years a r.all in
  if d = 0 then r.return_period = gone && r.drought_intensity = gone
  else 0 < d && nearest (1000 * (if a.blank = 1 then all_years r.all else known_years a r.all)) d r.return_period && nearest (of_means a r.all) d r.drought_intensity

let rec (years_law @ total) (a : Water.arguments_ok) (year : int) (l : {l : year list | years_good l}) (r : {r : year_result list | are_years a year l r}) :
    {u : unit | droughts a l = drought_years a r && counted a l = (if a.blank = 1 then all_years r else known_years a r) && strength a l = of_means a r} =
  ghost_ (years_good_def l; are_years_def a year l r; droughts_def a l; counted_def a l; strength_def a l;
  drought_years_def a r; known_years_def a r; all_years_def r; of_means_def a r; arguments_good_def a;
  match l, r with
  | y :: later, s :: rest -> is_year_def a year y s; state_law a y s.mai12; years_law a (year + 1) later rest
  | _ -> ())

let (drought_law @ total) (t : Vapour.table) (i : input) (r : {r : answer | is_answer i (Some r)}) : {u : unit | drought_says i.given r} =
  ghost_ (is_answer_def i (Some r); valid_def i; let a = i.given in
    years_law a i.first i.years r.all; drought_says_def a r; period_def a i.years; intensity_def a i.years;
    let #{ Water.all = _; found; count; total_strength } = Water.years_of t a i.first i.years 100 in
    if found = 0 then () else begin round_says (1000 * count) found; round_says total_strength found end)
