(* The two tools of the pipeline for other programs, with any input: each says what it refuses. *)
open Values
open Exact
open Borrow_iarray

type column = int iarray
type rows = int iarray iarray

(* {1 The mean over a zone}

   For values of any sign, [up] of any sign and [down] above 0. A cell that stands twice in a list counts twice.

   Refused: a cell that is not in [values], [down] of 0 or less, and, if the shares count, another number of
   shares than of touched cells or a share below 1. [Beyond]: the mean is no number of 63 bits. *)

type found = Refused | Missing | Beyond | Mean of int

let[@def] zone_fine (z : Zone_mean.zone) (values : column) (down : Bigint.t) =
  Bigint.( < ) 0Z down && Accept.all_within 0 (Iarray.length values - 1) z.centre && Accept.all_within 0 (Iarray.length values - 1) z.touched
  && (not z.by_share || (Iarray.length z.share = Iarray.length z.touched && Accept.all_within 1 4_611_686_018_427_387_903 z.share))

(* The sum [s] over the weight [w], times [up] / [down] and rounded, is beyond 63 bits. *)
let[@def] too_large (s : Bigint.t) (w : Bigint.t) (up : Bigint.t) (down : Bigint.t) =
  let b = Bigint.mul down w in let a = Bigint.add (Bigint.mul 2Z (Bigint.mul up s)) b in
  Bigint.( < ) 0Z w && (Bigint.( < ) a (Bigint.mul (-9_223_372_036_854_775_808Z) b) || Bigint.( <= ) (Bigint.mul 9_223_372_036_854_775_808Z b) a)

let[@def] is_result (r : found) (s : Bigint.t) (w : Bigint.t) (up : Bigint.t) (down : Bigint.t) =
  match r with Mean v -> Zone_mean.is_mean v s w up down | Beyond -> too_large s w up down | Refused | Missing -> false

(* [j] is any place of a list. The cells of the first list count if one of them has a value, else those of the second. *)
let[@def] found_says (z : Zone_mean.zone) (values : column) (up : Bigint.t) (down : Bigint.t) (r : found) (j : int) =
  let first = 0 <= j && j < Iarray.length z.centre && present (item values (item z.centre j)) in
  let second = 0 <= j && j < Iarray.length z.touched && present (item values (item z.touched j)) in
  match r with
  | Refused -> not (zone_fine z values down)
  | Missing -> zone_fine z values down && not first && not second
  | Beyond | Mean _ ->
    let shares = if z.by_share then Some z.share else None in
    zone_fine z values down
    && (is_result r (Front.water_of (item values) z.centre None 0) (Front.shares_of (item values) z.centre None 0) up down
      || (not first && is_result r (Front.water_of (item values) z.touched shares 0) (Front.shares_of (item values) z.touched shares 0) up down))

let (divided @ total) (s : Bigint.t) (w : {w : Bigint.t | Bigint.( < ) 0Z w}) (up : Bigint.t) (down : {d : Bigint.t | Bigint.( < ) 0Z d}) : {r : found | is_result r s w up down} =
  let a = Bigint.mul up s in let b = Bigint.mul down w in
  ghost_ (let _ : {u : unit | Bigint.( < ) 0Z b} = () in R.says a b);
  let v = R.r a b in
  let r = (match Bigint.to_int_opt v with Some v -> Mean v | None -> Beyond) in
  ghost_ (is_result_def r s w up down; too_large_def s w up down; match r with Mean v -> Zone_mean.is_mean_def v s w up down | _ -> ()); r

let (seen_there @ total) (z : Zone_mean.zone) (values : column) (j : int) :
    {u : unit | let nc = Iarray.length z.centre in let nt = Iarray.length z.touched in let g = item values in let shares = if z.by_share then Some z.share else None in
      (not (0 <= j && j < nc && present (item values (item z.centre j))) || Zone_mean.some g z.centre nc) && (not (0 <= j && j < nt && present (item values (item z.touched j))) || Zone_mean.some g z.touched nt)
      && Zone_mean.weight z true g z.centre nc = Front.shares_of g z.centre None 0 && Zone_mean.amount z true g z.centre nc = Front.water_of g z.centre None 0
      && Zone_mean.weight z false g z.touched nt = Front.shares_of g z.touched shares 0 && Zone_mean.amount z false g z.touched nt = Front.water_of g z.touched shares 0} =
  Front.zone_from_front z true (item values) z.centre None; Front.zone_from_front z false (item values) z.touched (if z.by_share then Some z.share else None);
  (if 0 <= j && j < Iarray.length z.centre && present (item values (item z.centre j)) then Zone_mean.some_at (item values) z.centre (Iarray.length z.centre) j else ());
  if 0 <= j && j < Iarray.length z.touched && present (item values (item z.touched j)) then Zone_mean.some_at (item values) z.touched (Iarray.length z.touched) j else ()

let (zone_mean @ total) (z : Zone_mean.zone) (values : column) (up : Bigint.t) (down : Bigint.t) (j : int @ ghost) : {r : found | found_says z values up down r j} =
  ghost_ (zone_fine_def z values down; seen_there z values j);
  if Bigint.( < ) 0Z down && Accept.all_within 0 (Iarray.length values - 1) z.centre && Accept.all_within 0 (Iarray.length values - 1) z.touched
    && (not z.by_share || (Iarray.length z.share = Iarray.length z.touched && Accept.all_within 1 4_611_686_018_427_387_903 z.share)) then begin
    let c = Zone_mean.sums z true values z.centre in
    if c.Zone_mean.any then begin
      ghost_ (Zone_mean.weighs z true (item values) z.centre (Iarray.length z.centre) (fun i -> Zone_mean.factor_def z true i));
      let r = divided c.Zone_mean.s c.Zone_mean.w up down in ghost_ (found_says_def z values up down r j; is_result_def r c.Zone_mean.s c.Zone_mean.w up down); r end
    else begin
      let t = Zone_mean.sums z false values z.touched in
      if t.Zone_mean.any then begin
        ghost_ (Zone_mean.weighs z false (item values) z.touched (Iarray.length z.touched) (fun i -> Zone_mean.factor_def z false i; if z.by_share then Evaporation.within_at 1 4_611_686_018_427_387_903 z.share i else ()));
        let r = divided t.Zone_mean.s t.Zone_mean.w up down in ghost_ (found_says_def z values up down r j; is_result_def r t.Zone_mean.s t.Zone_mean.w up down); r end
      else begin ghost_ (found_says_def z values up down Missing j); Missing end end end
  else begin ghost_ (found_says_def z values up down Refused j); Refused end

(* {1 Days from hours}

   Refused: [need] not from 1 to 24, a day that begins more than 23 hours from 00:00, another number of images
   than of hours, an image without a number for each cell, a rate that is not from 0 to 400,000 or missing,
   and an hour that comes twice. *)

type daily = No_days | Days of rows

let[@def] hours_fine (h : Rain.hourly) (cells : int) =
  1 <= h.need && h.need <= 24 && -23 <= h.start && h.start <= 23 && Iarray.length h.hours <= 100_000_000_000 && Iarray.length h.rates = Iarray.length h.hours
  && Accept.table_ok { Accept.width = cells; low = 0; high = 400_000 } h.rates && Once.once h.hours (Iarray.length h.hours)

let (rates_fit @ total) (h : Rain.hourly) (cells : {n : int | hours_fine h n}) (k : int) (c : int) : {u : unit | Rain.rate_fits (Rain.rate h k c)} =
  hours_fine_def h cells; Rain.rate_def h k c; Vox_iarray.at_outside h.rates k;
  if 0 <= k && k < Iarray.length h.rates then begin
    Program.table_at { Accept.width = cells; low = 0; high = 400_000 } h.rates k c; Vox_iarray.at_get h.rates k; item_def (Iarray.Refined.get h.rates k) c end else ()

(* A row for each cell with the rain of each day: [days] and [cells] give the lengths. [c] is any cell and [d] any day. *)
let (days_of_hours @ total) (h : Rain.hourly) (days : {t : column | Iarray.length t <= 1_000_000}) (cells : rows) (c : int @ ghost) (d : int @ ghost) :
    {r : daily | match r with
      | No_days -> not (hours_fine h (Iarray.length cells))
      | Days a -> hours_fine h (Iarray.length cells) && Iarray.length a = Iarray.length cells
        && (not (0 <= c && c < Iarray.length cells) || (match Vox_iarray.at a c with Some r -> Iarray.length r = Iarray.length days && (not (0 <= d && d < Iarray.length days) || Told.rain_says h c d (item r d)) | None -> false))} =
  let n = Iarray.length cells in
  ghost_ (hours_fine_def h n);
  if 1 <= h.need && h.need <= 24 && -23 <= h.start && h.start <= 23 && Iarray.length h.hours <= 100_000_000_000 && Iarray.length h.rates = Iarray.length h.hours
    && Accept.table_ok { Accept.width = n; low = 0; high = 400_000 } h.rates && Once.is_once h.hours then begin
    let a = Rain.rain_of h (ghost_ (fun k c -> rates_fit h n k c)) days cells in
    ghost_ (
      if 0 <= c && c < n then begin
        let m = Iarray.length days in
        Fill.every_at ((Rain.is_series h) m) a c 0 n; Vox_iarray.at_get a c; let r = Iarray.Refined.get a c in Rain.is_series_def h m c r;
        if 0 <= d && d < m then begin
          Fill.every_at ((Rain.is_rain h) c) r d 0 m; Rain.is_rain_def h c d (Iarray.Refined.get r d); item_def r d; Told.rain_says_def h c d (item r d);
          Rain_laws.day_says h c (fun k -> rates_fit h n k c) d;
          Told.Say.rounded_def (item r d) (Bigint.mul 24Z (Rain_laws.water h c d (Iarray.length h.hours) 24)) (Bigint.of_int (Rain_laws.hours_with h c d (Iarray.length h.hours) 24)) end else () end else ());
    Days a end
  else No_days

(* {1 What is refused, by a place} *)

let[@def] zone_place (z : Zone_mean.zone) (values : column) (down : Bigint.t) (k : int) =
  let inside (v : int option) = match v with None -> true | Some v -> 0 <= v && v < Iarray.length values in
  Bigint.( < ) 0Z down && inside (Vox_iarray.at z.centre k) && inside (Vox_iarray.at z.touched k)
  && (not z.by_share || (Iarray.length z.share = Iarray.length z.touched && (match Vox_iarray.at z.share k with None -> true | Some v -> 0 < v)))

let (zone_refused @ total) (z : Zone_mean.zone) (values : column) (down : Bigint.t) (k : int) :
    {j : int | (not (zone_fine z values down) || zone_place z values down k) && (zone_fine z values down || not (zone_place z values down j))} =
  zone_fine_def z values down; zone_place_def z values down k; let last = Iarray.length values - 1 in let top = 4_611_686_018_427_387_903 in
  let a = Refused.within_says 0 last z.centre k in let b = Refused.within_says 0 last z.touched k in let c = Refused.within_says 1 top z.share k in
  Refused.ranged_def 0 last (Vox_iarray.at z.centre k); Refused.ranged_def 0 last (Vox_iarray.at z.touched k); Refused.ranged_def 1 top (Vox_iarray.at z.share k);
  Refused.ranged_def 0 last (Vox_iarray.at z.centre a); Refused.ranged_def 0 last (Vox_iarray.at z.touched b); Refused.ranged_def 1 top (Vox_iarray.at z.share c);
  let j = if not (Accept.all_within 0 last z.centre) then a else if not (Accept.all_within 0 last z.touched) then b else c in
  zone_place_def z values down j; j

let[@def] hours_place (h : Rain.hourly) (cells : int) (k : int) (c : int) (l : int) =
  0 < h.need && h.need < 25 && -24 < h.start && h.start < 24 && Iarray.length h.hours <= 100_000_000_000 && Iarray.length h.hours = Iarray.length h.rates
  && Refused.fine_row cells 0 400_000 (Vox_iarray.at h.rates k) c && Refused.apart h.hours c l

let (hours_refused @ total) (h : Rain.hourly) (cells : int) (k : int) (c : int) (l : int) :
    {p : Refused.place | (not (hours_fine h cells) || hours_place h cells k c l) && (hours_fine h cells || not (hours_place h cells p.k p.c p.l))} =
  let t = { Accept.width = cells; low = 0; high = 400_000 } in
  hours_fine_def h cells; hours_place_def h cells k c l;
  let r = Refused.table_says t h.rates k c in let o = Refused.once_says h.hours c l in
  let p = if not (Accept.table_ok t h.rates) then { Refused.k = r.k; c = r.c; l = 0 } else { Refused.k = 0; c = o.Once.early; l = o.Once.late } in
  hours_place_def h cells p.k p.c p.l; p
