(* What is accepted and what is refused a second time, with the reason of a refusal; that the order of the
   years does not count for the drought; and what a month depends on. *)
open Values
open Water_spec
open Plain

(* {1 The input by numbers}  Row 0 to 7 of a year in the order of the README, and their ranges. *)

let[@def] row_of_year (y : year) (r : int) : row =
  if r = 0 then y.aet else if r = 1 then y.pet else if r = 2 then y.ndvi else if r = 3 then y.sun
  else if r = 4 then y.warm else if r = 5 then y.cold else if r = 6 then y.damp else y.press

(* 100 mm a day; NDVI -1 to 1; -100 to 2000 W; 180 to 340 K; 0.1 kg per kg; 400 to 1100 hPa. *)
let[@def] lowest (r : int) = if r = 2 then -1_000_000 else if r = 3 then -100_000 else if r = 4 || r = 5 then 180_000 else if r = 7 then 40_000 else 0
let[@def] highest (r : int) =
  if r < 2 then 100_000 else if r = 2 then 1_000_000 else if r = 3 then 2_000_000 else if r < 6 then 340_000 else if r = 6 then 10_000_000 else 110_000
let[@def] wide (r : int) = if r < 2 then 12 else 14

type rownum = {r : int | 0 <= r && r < 8}

let[@def] value_good (r : int) (v : int) = v = -1_000_000_000_000 || not (v < lowest r || highest r < v)

let (row_law @ total) (y : year) (r : rownum) : {u : unit | not (year_good y) || row_good (wide r) (lowest r) (highest r) (row_of_year y r)} =
  ghost_ (year_good_def y; row_of_year_def y r; lowest_def r; highest_def r; wide_def r)

(* A year that is accepted: the length of each row, and each of its values. *)
let (year_law @ total) (y : good_year) (r : rownum) (k : {k : int | 0 <= k && k < wide r}) :
    {u : unit | Iarray.length (row_of_year y r) = wide r && value_good r (item (row_of_year y r) k)} =
  ghost_ (row_law y r; wide_def r; Water.good_at (wide r) (lowest r) (highest r) (row_of_year y r) k; value_good_def r (item (row_of_year y r) k))

(* {1 Year number [j]} *)

let[@def] rec nth_year (l : year list) (j : int) : year option = match l with [] -> None | y :: later -> if j = 0 then Some y else nth_year later (j - 1)
let[@def] rec nth_result (l : year_result list) (j : int) : year_result option = match l with [] -> None | r :: later -> if j = 0 then Some r else nth_result later (j - 1)
let[@def] rec length_of (l : year list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (length_of later)

let rec (length_nonneg @ total) (l : year list) : {u : unit | Bigint.( <= ) 0Z (length_of l)} =
  ghost_ (length_of_def l; match l with [] -> () | _ :: later -> length_nonneg later)

let rec (length_is @ total) (l : year list) (most : {m : int | 0 <= m && m <= 100}) :
    {u : unit | Bigint.( <= ) 0Z (length_of l) && (if size_of_years l most <= most then length_of l = Bigint.of_int (size_of_years l most) else Bigint.( < ) (Bigint.of_int most) (length_of l))} =
  ghost_ (size_of_years_def l most; length_of_def l;
    match l with [] -> () | _ :: later ->
      if most = 0 then begin length_nonneg later end else begin Water.years_range later (most - 1); length_is later (most - 1) end)

(* {1 The reason of a refusal} *)

(* How often the calendar month is in the season. *)
let[@def] rec times_in (c : int) (l : int list) : Bigint.t = match l with [] -> 0Z | d :: later -> Bigint.add (if c = d then 1Z else 0Z) (times_in c later)
let[@def] rec months_in (l : int list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (months_in later)

(* [Month c]: c is in the season and is no calendar month, or is there twice. [Length (j, r)]: row r of year j
   has the wrong length. A season of more than 12 months has one twice, and is told as [Season_length]. [Value (j, r, k)]: place k of it is outside its range. [Kind j]: so is its class. *)
type flaw = First | Switch | Limits | Season_length | Month of int | Dry_or_need | How_many_years | Length of int * int | Value of int * int * int | Kind of int

let[@def] in_1_12 (v : int) = 1 <= v && v <= 12
let[@def] is_switch (v : int) = v = 0 || v = 1

let[@def] is_flaw (i : input) (f : flaw) =
  let a = i.given in
  match f with
  | First -> i.first < 1900 || 2100 < i.first
  | Switch -> not (is_switch a.again && is_switch a.plain && is_switch a.blank)
  | Limits -> not (in_1_12 a.months && in_1_12 a.least) || a.limit < 0 || 1_000_000_000 < a.limit
  | Season_length -> months_in a.season = 0Z || Bigint.( < ) 12Z (months_in a.season)
  | Month c -> Bigint.( <= ) 1Z (times_in c a.season) && (not (in_1_12 c) || Bigint.( <= ) 2Z (times_in c a.season))
  | Dry_or_need -> a.dry < 1 || a.need < 1 || Bigint.( < ) (months_in a.season) (Bigint.of_int a.dry) || Bigint.( < ) (months_in a.season) (Bigint.of_int a.need)
  | How_many_years -> length_of i.years = 0Z || Bigint.( < ) 100Z (length_of i.years)
  | Length (j, r) -> 0 <= r && r < 8 && (match nth_year i.years j with Some y -> Iarray.length (row_of_year y r) <> wide r | None -> false)
  | Value (j, r, k) -> 0 <= r && r < 8 && (match nth_year i.years j with
      | Some y -> 0 <= k && k < Iarray.length (row_of_year y r) && not (value_good r (item (row_of_year y r) k)) | None -> false)
  | Kind j -> (match nth_year i.years j with Some y -> y.kind <> -1_000_000_000_000 && (y.kind < 0 || 255 < y.kind) | None -> false)

let rec (has_times @ total) (c : int) (l : int list) : {u : unit | Bigint.( <= ) 0Z (times_in c l) && has c l = Bigint.( <= ) 1Z (times_in c l)} =
  ghost_ (times_in_def c l; has_def c l; match l with [] -> () | _ :: later -> has_times c later)

let rec (count_nonneg @ total) (l : int list) : {u : unit | Bigint.( <= ) 0Z (months_in l)} =
  ghost_ (months_in_def l; match l with [] -> () | _ :: later -> count_nonneg later)

let rec (month_count @ total) (l : int list) (most : {m : int | 0 <= m && m <= 100}) :
    {u : unit | Bigint.( <= ) 0Z (months_in l) && (if size l most <= most then months_in l = Bigint.of_int (size l most) else Bigint.( < ) (Bigint.of_int most) (months_in l))} =
  ghost_ (size_def l most; months_in_def l;
    match l with [] -> () | _ :: later -> if most = 0 then count_nonneg later else begin Water.size_range later (most - 1); month_count later (most - 1) end)

(* {2 Accepted: no flaw}  For every flaw that one could name. *)

let rec (nth_good @ total) (l : {l : year list | years_good l}) (j : int) : {u : unit | match nth_year l j with Some y -> year_good y | None -> true} =
  ghost_ (years_good_def l; nth_year_def l j; match l with [] -> () | _ :: later -> if j = 0 then () else nth_good later (j - 1))

let rec (season_once @ total) (l : {l : int list | season_good l}) (c : int) :
    {u : unit | Bigint.( <= ) (times_in c l) 1Z && (times_in c l = 0Z || in_1_12 c)} =
  ghost_ (season_good_def l; times_in_def c l; in_1_12_def c; match l with [] -> () | d :: later -> season_once later c; has_times d later)

let (no_flaw @ total) (i : {i : input | valid i}) (f : flaw) : {u : unit | not (is_flaw i f)} =
  ghost_ (is_flaw_def i f; valid_def i; let a = i.given in arguments_good_def a;
    is_switch_def a.again; is_switch_def a.plain; is_switch_def a.blank; in_1_12_def a.months; in_1_12_def a.least;
    month_count a.season 12; length_is i.years 100;
    match f with
    | Month c -> season_once a.season c; has_times c a.season
    | Length (j, r) -> nth_good i.years j; if 0 <= r && r < 8 then (match nth_year i.years j with
        | Some y -> row_law y r; row_good_def (wide r) (lowest r) (highest r) (row_of_year y r) | None -> ()); ()
    | Value (j, r, k) -> nth_good i.years j; if 0 <= r && r < 8 then (match nth_year i.years j with
        | Some y -> row_law y r; row_good_def (wide r) (lowest r) (highest r) (row_of_year y r); if 0 <= k && k < Iarray.length (row_of_year y r) then year_law y r k; () | None -> ()); ()
    | Kind j -> nth_good i.years j; (match nth_year i.years j with
        | Some y -> year_good_def y;
          let _ : {u : unit | year_good y} = () in
          let _ : {u : unit | y.kind = gone || (0 <= y.kind && y.kind <= 255)} = () in
          let _ : {u : unit | y.kind = -1_000_000_000_000 || (0 <= y.kind && y.kind <= 255)} = () in ()
        | None -> ()); ()
    | _ -> ())

(* {2 Refused: here is one} *)

type in_year = Row_length of int | Row_value of int * int | Class

let[@def] is_in_year (y : year) (f : in_year) =
  match f with
  | Row_length r -> 0 <= r && r < 8 && Iarray.length (row_of_year y r) <> wide r
  | Row_value (r, k) -> 0 <= r && r < 8 && 0 <= k && k < Iarray.length (row_of_year y r) && not (value_good r (item (row_of_year y r) k))
  | Class -> y.kind <> -1_000_000_000_000 && (y.kind < 0 || 255 < y.kind)

let (row_flaw @ total) (y : year) (r : {r : rownum | not (row_good (wide r) (lowest r) (highest r) (row_of_year y r))}) : {f : in_year | is_in_year y f} =
  let a = row_of_year y r in
  let n = wide r in let low = lowest r in let high = highest r in
  ghost_ (row_good_def n low high a);
  if Iarray.length a <> n then begin let f = Row_length r in ghost_ (is_in_year_def y f); f end
  else begin
    let k = Fill.place ((from_to low) high) a 0 in
    let f = Row_value (r, k) in
    ghost_ (is_in_year_def y f; Vox_iarray.at_get a k; let v = Iarray.Refined.get a k in from_to_def low high k v; item_def a k; value_good_def r (item a k);
      let _ : {u : unit | v = item a k} = () in
      let _ : {u : unit | not (v = gone || (low <= v && v <= high))} = () in
      let _ : {u : unit | not (value_good r v)} = () in ());
    f
  end

let (year_flaw @ total) (y : {y : year | not (year_good y)}) : {f : in_year | is_in_year y f} =
  let good (r : rownum) : {b : bool | b = row_good (wide r) (lowest r) (highest r) (row_of_year y r)} = row_good (wide r) (lowest r) (highest r) (row_of_year y r) in
  ghost_ (year_good_def y;
    let d (r : rownum) : {u : unit | row_of_year y r === (if r = 0 then y.aet else if r = 1 then y.pet else if r = 2 then y.ndvi else if r = 3 then y.sun
          else if r = 4 then y.warm else if r = 5 then y.cold else if r = 6 then y.damp else y.press)
        && wide r = (if r < 2 then 12 else 14) && lowest r = (if r = 2 then -1_000_000 else if r = 3 then -100_000 else if r = 4 || r = 5 then 180_000 else if r = 7 then 40_000 else 0)
        && highest r = (if r < 2 then 100_000 else if r = 2 then 1_000_000 else if r = 3 then 2_000_000 else if r < 6 then 340_000 else if r = 6 then 10_000_000 else 110_000)} =
      row_of_year_def y r; lowest_def r; highest_def r; wide_def r in
    d 0; d 1; d 2; d 3; d 4; d 5; d 6; d 7);
  if not (good 0) then row_flaw y 0 else if not (good 1) then row_flaw y 1 else if not (good 2) then row_flaw y 2 else if not (good 3) then row_flaw y 3
  else if not (good 4) then row_flaw y 4 else if not (good 5) then row_flaw y 5 else if not (good 6) then row_flaw y 6 else if not (good 7) then row_flaw y 7
  else begin
    ghost_ (is_in_year_def y Class; let _ : {u : unit | not (y.kind = gone || (0 <= y.kind && y.kind <= 255))} = () in ());
    Class
  end

type bad_year = { at : int; how : in_year }

let rec (years_flaw @ total) (l : {l : year list | not (years_good l)}) (most : {m : int | 0 <= m && m <= 100 && size_of_years l m <= m}) :
    {b : bad_year | 0 <= b.at && b.at < most && (match nth_year l b.at with Some y -> is_in_year y b.how | None -> false)} =
  ghost_ (years_good_def l; size_of_years_def l most);
  match l with
  | [] -> { at = 0; how = Class }
  | y :: later ->
    ghost_ (if 0 < most then Water.years_range later (most - 1));
    if year_good y then begin
      let b = years_flaw later (most - 1) in
      let at = b.at + 1 in
      ghost_ (nth_year_def l at);
      { at; how = b.how }
    end else begin ghost_ (nth_year_def l 0); { at = 0; how = year_flaw y } end

let rec (season_flaw @ total) (l : {l : int list | not (season_good l)}) : {c : int | Bigint.( <= ) 1Z (times_in c l) && (not (in_1_12 c) || Bigint.( <= ) 2Z (times_in c l))} =
  ghost_ (season_good_def l);
  match l with
  | [] -> 0
  | c :: later ->
    ghost_ (times_in_def c l; has_times c later; in_1_12_def c);
    if 1 <= c && c <= 12 && not (has c later) then begin let d = season_flaw later in ghost_ (times_in_def d l); d end else c

let (flaw_of @ total) (i : {i : input | not (valid i)}) : {f : flaw | is_flaw i f} =
  let a = i.given in
  ghost_ (valid_def i; arguments_good_def a;
    is_switch_def a.again; is_switch_def a.plain; is_switch_def a.blank; in_1_12_def a.months; in_1_12_def a.least;
    month_count a.season 12; length_is i.years 100; Water.size_range a.season 12; Water.years_range i.years 100;
    is_flaw_def i First; is_flaw_def i Switch; is_flaw_def i Limits; is_flaw_def i Season_length; is_flaw_def i Dry_or_need; is_flaw_def i How_many_years);
  if i.first < 1900 || 2100 < i.first then First
  else if not (is_switch a.again && is_switch a.plain && is_switch a.blank) then Switch
  else if not (in_1_12 a.months && in_1_12 a.least) || a.limit < 0 || 1_000_000_000 < a.limit then Limits
  else if size a.season 12 = 0 || 12 < size a.season 12 then Season_length
  else if not (season_good a.season) then begin let f = Month (season_flaw a.season) in ghost_ (is_flaw_def i f); f end
  else if a.dry < 1 || a.need < 1 || size a.season 12 < a.dry || size a.season 12 < a.need then Dry_or_need
  else
    let n = size_of_years i.years 100 in
    if n = 0 || 100 < n then How_many_years
    else begin
      let b = years_flaw i.years 100 in
      let f = (match b.how with Row_length r -> Length (b.at, r) | Row_value (r, k) -> Value (b.at, r, k) | Class -> Kind b.at) in
      ghost_ (is_flaw_def i f; match nth_year i.years b.at with Some y -> is_in_year_def y b.how | None -> ());
      f
    end

(* {1 The order of the years} *)

(* A way to put a list in another order: exchange the first two, go on behind the first, one after the other. *)
type shuffle = Stay | Swap | Under of shuffle | Then of shuffle * shuffle [@@inductive]

let[@def] rec apply (s : shuffle) (l : year list) : year list =
  match s with
  | Stay -> l
  | Swap -> (match l with a :: b :: later -> b :: a :: later | _ -> l)
  | Under s -> (match l with a :: later -> a :: apply s later | [] -> [])
  | Then (s, t) -> apply t (apply s l)

let[@def] same_drought (a : arguments) (l : year list) (k : year list) = period a l = period a k && intensity a l = intensity a k

let rec (shuffled @ total) (a : arguments) (s : shuffle) (l : year list) :
    {u : unit | droughts a (apply s l) = droughts a l && counted a (apply s l) = counted a l && strength a (apply s l) = strength a l
      && years_good (apply s l) = years_good l && length_of (apply s l) = length_of l} =
  ghost_ (apply_def s l;
    let open_ (l : year list) : {u : unit | match l with
        | [] -> droughts a l = 0 && counted a l = 0 && strength a l = 0 && years_good l && length_of l = 0Z
        | y :: later -> droughts a l = (match state a y with Drought _ -> 1 | _ -> 0) + droughts a later && counted a l = (match state a y with Unknown -> a.blank | _ -> 1) + counted a later
          && strength a l = (match state a y with Drought m -> m | _ -> 0) + strength a later && years_good l = (year_good y && years_good later) && length_of l = Bigint.add 1Z (length_of later)} =
      droughts_def a l; counted_def a l; strength_def a l; years_good_def l; length_of_def l in
    match s with
    | Stay -> ()
    | Swap -> (match l with
        | y :: z :: later -> let l1 = z :: later in let m1 = y :: later in open_ l; open_ l1; open_ (z :: m1); open_ m1
        | _ -> ())
    | Under s -> (match l with y :: later -> shuffled a s later; open_ l; open_ (y :: apply s later) | [] -> ())
    | Then (s, t) -> shuffled a s l; shuffled a t (apply s l))

(* Two inputs that differ in the order of the years have the same drought results, or are both refused. *)
let (order_law @ total) (i : input) (s : shuffle) (j : {j : input | j.first = i.first && j.given === i.given && j.years === apply s i.years})
    (p : {p : answer option | is_answer i p}) (q : {q : answer option | is_answer j q}) :
    {u : unit | match p, q with
      | None, None -> true
      | Some p, Some q -> p.return_period = q.return_period && p.drought_intensity = q.drought_intensity
      | _ -> false} =
  ghost_ (is_answer_def i p; is_answer_def j q; valid_def i; valid_def j; let a = i.given in
    shuffled a s i.years; length_is i.years 100; length_is j.years 100;
    period_def a i.years; period_def a j.years; intensity_def a i.years; intensity_def a j.years)

(* {1 What a month depends on} *)

(* The values of month [k] are the same in both years, and so is the NDVI of the months next to it. *)
let[@def] same_month (y : year) (z : year) (k : int) =
  let j = k + 1 in
  item y.aet k = item z.aet k && item y.pet k = item z.pet k && y.kind = z.kind
  && item y.sun j = item z.sun j && item y.warm j = item z.warm j && item y.cold j = item z.cold j && item y.damp j = item z.damp j && item y.press j = item z.press j
  && item y.ndvi (j - 1) = item z.ndvi (j - 1) && item y.ndvi j = item z.ndvi j && item y.ndvi (j + 1) = item z.ndvi (j + 1)

let[@def] same_results (r : year_result) (s : year_result) (k : int) =
  item r.g14 (k + 1) = item s.g14 (k + 1) && item r.gpp12 k = item s.gpp12 k && item r.mai12 k = item s.mai12 k && item r.rwdi12 k = item s.rwdi12 k && item r.wue12 k = item s.wue12 k

let rec (own_place @ total) (t : Vapour.table) (plain : int) (y : year) (g : row) (n : {n : int | 0 <= n && Water.are_own t plain y g n}) (k : {k : int | 0 <= k && k < n}) :
    {u : unit | item g k = Water.own_at t plain y k} =
  ghost_ (Water.are_own_def t plain y g n; if k = n - 1 then () else own_place t plain y g (n - 1) k)
[@@decreases let n : int = n in n]

let (local_law @ total) (t : Vapour.table) (a : {a : arguments | a.again = 0}) (year : int) (y : year) (r : {r : year_result | is_year a year y r && Water.are_own t a.plain y r.g14 14})
    (other : int) (z : year) (s : {s : year_result | is_year a other z s && Water.are_own t a.plain z s.g14 14}) (k : {k : month | same_month y z k}) : {u : unit | same_results r s k} =
  ghost_ (is_year_def a year y r; is_year_def a other z s; same_month_def y z k; same_results_def r s k;
    own_place t a.plain y r.g14 14 (k + 1); own_place t a.plain z s.g14 14 (k + 1); Water.own_at_def t a.plain y (k + 1); Water.own_at_def t a.plain z (k + 1);
    greenness_def y (k + 1); greenness_def z (k + 1); one_month (item y.ndvi) (item z.ndvi) 14 (k + 1);
    Water.row_at ((gpp 0) r.g14) r.gpp12 k; Water.row_at ((gpp 0) s.g14) s.gpp12 k; gpp_def 0 r.g14 k; gpp_def 0 s.g14 k;
    Water.row_at ((mai 0) y) r.mai12 k; Water.row_at ((mai 0) z) s.mai12 k; mai_def 0 y k; mai_def 0 z k; mai_before_def y k; mai_before_def z k;
    Water.row_at ((rwdi 0) y) r.rwdi12 k; Water.row_at ((rwdi 0) z) s.rwdi12 k; rwdi_def 0 y k; rwdi_def 0 z k;
    Water.row_at (((wue 0) y) r.g14) r.wue12 k; Water.row_at (((wue 0) z) s.g14) s.wue12 k; wue_def 0 y r.g14 k; wue_def 0 z s.g14 k; wue_before_def 0 y r.g14 k; wue_before_def 0 z s.g14 k)
