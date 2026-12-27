(* Entry 270, dry-spell-mean-and-max: mean and longest dry spell of several years, in weeks, and
   whether the mean is at least two weeks. A negative number is a missing year. *)
open Values

let weeks : Means.small = let r = { low = 0; high = 10_000 } in ghost_ (Means.fits_def r); r
let rule : Best.rule = { Best.largest = true; tie = Best.First; range = { low = 0; high = 10_000 } }

(* The mean over all years, in ten-thousandths of a week. A missing year counts as a year
   without a dry spell. 0 when there are no years. *)
let[@def] is_average (a : int iarray) (q : int) =
  Shares.is_share Rounding.Nearest Shares.Per_ten_thousand (Means.sum weeks a 0 (Iarray.length a)) (Iarray.length a) 0 q

let (average @ total) (a : {a : int iarray | Iarray.length a <= 1_000}) : {q : int | is_average a q} =
  let n = Iarray.length a in
  let #{ Means.n = _; s } = Means.tally weeks a 0 n in
  ghost_ (Rounding.Exact.covers_def weeks.high n 10_000_000; Means.sum_at_most weeks a 0 n n 10_000_000);
  let q = Shares.share_of Rounding.Nearest Shares.Per_ten_thousand s n 0 in
  ghost_ (is_average_def a q);
  q

let[@def] longest (a : int iarray @ total) =
  if Best.best_in rule a a < 0 then -1 else item a (Best.best_in rule a a)

let (longest_of @ total) (a : int iarray) : {m : int | m = longest a} =
  ghost_ (longest_def a);
  let b = Best.best_in_of rule a a in
  if b < 0 then -1 else get a b

(* Here the mean is that of the years with a value. *)
let[@def] is_often (a : int iarray) (m : int) (b : bool) =
  Means.is_mean Rounding.Down weeks a 0 (Iarray.length a) 1 (-1) m && b = (2 <= m)

type often = { m : int; b : bool }

let (often @ total) (a : {a : int iarray | Iarray.length a <= 1_000}) : {o : often | is_often a o.m o.b} =
  let m = Means.mean_of Rounding.Down weeks a 0 (Iarray.length a) 1 (-1) in
  let b = 2 <= m in
  ghost_ (is_often_def a m b);
  { m; b }
