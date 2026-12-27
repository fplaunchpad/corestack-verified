(* Entry 53, rainfall-deviation-percent: by how many percent the rain of four weeks differs
   from the mean of the same weeks in past years. Rain in millionths of a millimetre, a
   negative number is missing. *)
open Values

let rain : Means.small = let r = { low = 0; high = 1_000_000_000_000 } in ghost_ (Means.fits_def r); r
let nothing = -1_000_000

(* [t] is the rain of the four weeks from [w], and [m] the mean of the totals of all past
   years, missing when one of them is. *)
let[@def] is_deviation (weeks : int iarray) (w : int) (past : int iarray) (t : int) (m : int) (s : int) (q : int) =
  t = Means.total rain weeks w (w + 4) (-1)
  && Means.is_mean Rounding.Nearest rain past 0 (Iarray.length past) (Iarray.length past) (-1) m
  && Shares.is_share Rounding.Nearest Shares.Percent t m (-1) s
  && q = (if s = -1 then nothing else s - 100)

type figures = { t : int; m : int; s : int; q : int }

let (deviation @ total) (weeks : int iarray) (w : {w : int | 0 <= w && w <= 100})
    (past : {p : int iarray | Iarray.length p <= 1_000}) : {f : figures | is_deviation weeks w past f.t f.m f.s f.q} =
  let n = Iarray.length past in
  let t = Means.total_of rain weeks w (w + 4) (-1) in
  let m = Means.mean_of Rounding.Nearest rain past 0 n n (-1) in
  ghost_ (Means.total_def rain weeks w (w + 4) (-1); Means.ranges rain weeks w (w + 4);
          Means.mean_in_range Rounding.Nearest rain past 0 n n (-1) m; present_def rain m; Means.fits_def rain);
  let s = Shares.share_of Rounding.Nearest Shares.Percent t m (-1) in
  let q = if s = -1 then nothing else s - 100 in
  ghost_ (is_deviation_def weeks w past t m s q);
  { t; m; s; q }
