(* Entry 205, fire-metrics-per-watershed: mean and largest fire power of the pixels of a
   watershed, and fire days a year. A pixel on the border counts with its part in the
   watershed, in thousandths. -1 is a masked pixel, and a figure without pixels is 0. *)
open Values

let any : Means.small = let r = { low = 0; high = 1_000_000_000_000 } in ghost_ (Means.fits_def r); r
let ranges = { Ratios.top = any; bottom = any }
let rule : Best.rule = { Best.largest = true; tie = Best.First; range = { low = 0; high = 1_000_000_000_000 } }

type pixels = {a : int iarray | Iarray.length a <= 40_000}

(* [products] is the power times the part of the pixel. The mean is in hundredths. *)
let[@def] is_mean (products : int iarray) (parts : int iarray) (q : int) =
  Ratios.is_share Rounding.Nearest Shares.Percent ranges products parts 0 (Iarray.length parts) 0 q

let (mean @ total) (products : int iarray) (parts : pixels) : {q : int | is_mean products parts q} =
  ghost_ (Rounding.Exact.covers_def any.high (Iarray.length parts) (Shares.most Shares.Percent));
  let q = Ratios.share_of Rounding.Nearest Shares.Percent ranges products parts 0 (Iarray.length parts) 0 in
  ghost_ (is_mean_def products parts q);
  q

let[@def] highest (a : int iarray @ total) =
  if Best.best_in rule a a < 0 then 0 else item a (Best.best_in rule a a)

let (highest_of @ total) (a : int iarray) : {m : int | m = highest a} =
  ghost_ (highest_def a);
  let b = Best.best_in_of rule a a in
  if b < 0 then 0 else get a b

(* [days] is the number of fire days of all years times the part of the pixel. The figure is
   in hundredths of a day a year, and 0 when there is less than one day in all. *)
let[@def] is_count (days : int iarray) (years : int) (q : int) =
  let s : int = Means.sum any days 0 (Iarray.length days) in
  if s < 1_000 then q = 0 else Shares.is_share Rounding.Nearest Shares.Percent s (1_000 * years) 0 q

let (count @ total) (days : pixels) (years : {y : int | 1 <= y && y <= 1_000}) : {q : int | is_count days years q} =
  let #{ Means.n = _; s } = Means.tally any days 0 (Iarray.length days) in
  ghost_ (Means.ranges any days 0 (Iarray.length days));
  let q = if s < 1_000 then 0 else Shares.share_of Rounding.Nearest Shares.Percent s (1_000 * years) 0 in
  ghost_ (is_count_def days years q);
  q
