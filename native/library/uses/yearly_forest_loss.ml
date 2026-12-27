(* Entry 195, annual-expected-deforestation: the area of the pixels with the value 1, for each
   year between two years, in hundredths of a hectare. A pixel is 30 m wide, so 900 square
   metres, and a hectare has 10,000. -1 when there is no year between. *)

let[@def] is_rate (pixels : int iarray) (from : int) (until : int) (q : int) =
  Shares.is_share Rounding.Nearest Shares.Percent (900 * Mode.votes pixels 1 (Iarray.length pixels))
    (10_000 * (until - from)) (-1) q

type year = {y : int | 1900 <= y && y <= 2200}

let (rate @ total) (pixels : {p : int iarray | Iarray.length p <= 1_000_000_000}) (from : year) (until : year) :
    {q : int | is_rate pixels from until q} =
  let n = Mode.votes_of pixels 1 in
  ghost_ (Mode.votes_range pixels 1 (Iarray.length pixels));
  let q = Shares.share_of Rounding.Nearest Shares.Percent (900 * n) (10_000 * (until - from)) (-1) in
  ghost_ (is_rate_def pixels from until q);
  q
