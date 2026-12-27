(* The definition once more in other words, for what is easy to get wrong in it, and what the answer says of one pixel.
   Nothing here is run. *)
open Cropland_spec
open Cropland_spec.Outline_spec
open Cropland_laws

type near = Cropland_kernel.near

(* {1 Which image pixel holds a centre}  Counted in pixels from the corner of the grid and rounded down. *)

module Under = struct
  open Bigint
  let[@def] south (g : grid) (s : point) : number = let h : number = g.half_height in (g.north - s.y) / (2Z * h)
  let[@def] east (g : grid) (s : point) : number = let h : number = g.half_width in (s.x - g.west) / (2Z * h)
end

(* So each point has one pixel of the grid, and no two pixels share one. *)
let (which_pixel @ total) (g : grid) (p : near) (q : near) (s : point) :
    {u : unit | holds g p q s === (Bigint.of_int p = Under.south g s && Bigint.of_int q = Under.east g s)} =
  holds_def g p q s; in_row_def g p s; in_column_def g q s; Under.south_def g s; Under.east_def g s;
  Centre.north_def g p; Centre.north_def g (p + 1); Centre.west_def g q; Centre.west_def g (q + 1);
  let h : number = g.half_height in let w : number = g.half_width in
  Exact.quotient (Bigint.sub g.north s.y) (Bigint.mul 2Z h) (Bigint.of_int p);
  Exact.quotient (Bigint.sub g.north s.y) (Bigint.mul 2Z h) (Bigint.of_int (p + 1));
  Exact.quotient (Bigint.sub s.x g.west) (Bigint.mul 2Z w) (Bigint.of_int q);
  Exact.quotient (Bigint.sub s.x g.west) (Bigint.mul 2Z w) (Bigint.of_int (q + 1));
  let twice (a : number) (h : number) : {u : unit | Bigint.mul a (Bigint.mul 2Z h) = Bigint.mul (Bigint.mul 2Z a) h} = () in
  twice (Bigint.of_int p) h; twice (Bigint.of_int (p + 1)) h; twice (Bigint.of_int q) w; twice (Bigint.of_int (q + 1)) w

(* {1 Classes}  What grows on the land in a year, by the names of the land cover maps. *)

type season = Rains | Winter | Summer
type crops = Nothing | One_in_the_rains | One_later | Two_crops | Three_crops

let[@def] crops_of (k : int) : crops =
  match k with 8 -> One_in_the_rains | 9 -> One_later | 10 -> Two_crops | 11 -> Three_crops | _ -> Nothing

(* The first of two crops and the first of three grow in the rains. *)
let[@def] grows (c : crops) (s : season) =
  match c, s with
  | Nothing, _ -> false
  | One_in_the_rains, Rains -> true | One_in_the_rains, _ -> false
  | One_later, Rains -> false | One_later, _ -> true
  | Two_crops, Summer -> false | Two_crops, _ -> true
  | Three_crops, _ -> true

let (which_crops @ total) (k : int) : {u : unit | is_kharif k === grows (crops_of k) Rains} =
  is_kharif_def k; crops_of_def k; grows_def (crops_of k) Rains

(* A pixel has data when its byte is 1 to 13, and keeps the class of its byte but for plantation, which is among the trees. *)
let (which_class @ total) (v : int) :
    {u : unit | 0 <= kind v && kind v <= 12 && (0 < kind v) === (1 <= v && v <= 13)
      && (kind v = 6) === (v = 6 || v = 13) && (kind v = 0 || kind v = 6 || kind v = v)} = kind_def v

(* {1 Shares}  Without fractions: each year counts for as much as any other, however many map pixels have data in it. *)

module Lead = struct
  open Bigint
  (* The product of the numbers of pixels with data over the years that have any. *)
  let[@def] rec whole (l : tally list) : number =
    match l with [] -> 1Z | t :: rest -> if Stdlib.( < ) 0 (valid t) then of_int (valid t) * whole rest else whole rest

  (* The shares of the land with crops in the rains, added up, times [whole]. *)
  let[@def] rec sown (l : tally list) : number =
    match l with [] -> 0Z | t :: rest ->
      if Stdlib.( < ) 0 (valid t) then of_int (amount t Kharif) * whole rest + of_int (valid t) * sown rest else sown rest

  (* By how much its share is ahead of that of class [k], added up over the years, times [whole]. *)
  let[@def] rec ahead (l : tally list) (k : int) : number =
    match l with [] -> 0Z | t :: rest ->
      if Stdlib.( < ) 0 (valid t) then (of_int (amount t Kharif) - of_int (of_class t k)) * whole rest + of_int (valid t) *
        ahead rest k
      else ahead rest k

  let (spread @ total) (a : number) (b : number) (c : number) (d : number) (e : number) (f : number) :
      {u : unit | (a - b) * c + d * (e - f) = (a * c + d * e) - (b * c + d * f)} = ()

  let rec (sums @ total) (l : tally list) (k : int) :
      {u : unit | 0Z < whole l && (shares l Kharif).under = whole l && (shares l (Class k)).under = whole l
        && (shares l Kharif).over = sown l && ahead l k = sown l - (shares l (Class k)).over} =
    whole_def l; sown_def l; ahead_def l k; shares_def l Kharif; shares_def l (Class k); Fraction.zero_def ();
    match l with [] -> () | t :: rest ->
      sums rest k;
      if Stdlib.( < ) 0 (valid t) then begin
        share_def t Kharif; share_def t (Class k); amount_def t (Class k);
        Fraction.plus_def (share t Kharif) (shares rest Kharif); Fraction.plus_def (share t (Class k)) (shares rest (Class k));
        Exact.above (of_int (valid t)) (whole rest);
        spread (of_int (amount t Kharif)) (of_int (of_class t k)) (whole rest) (of_int (valid t)) (sown rest)
          (shares rest (Class k)).over
      end else ()
end

let[@def] in_front (l : tally list) (k : int) = Bigint.( <= ) 0Z (Lead.ahead l k)

(* Some of the land has a crop in the rains, and no other class has more. Water, forest and so on are 1 to 7, a crop that is
   sown later is 9, and shrubs are 12. Being level with another class is enough. *)
let[@def] mostly_sown (l : tally list) =
  Bigint.( < ) 0Z (Lead.sown l) && in_front l 1 && in_front l 2 && in_front l 3 && in_front l 4 && in_front l 5 && in_front l 6
  && in_front l 7 && in_front l 9 && in_front l 12

(* Maps of the years from [year] to 2024 give data in at most so many years, and without data nothing is sown. *)
let rec (years_range @ total) (g : grid) (l : cover list) (p : int) (q : int)
    (year : {y : int | 2017 <= y && y <= 2025 && one_a_year l y}) :
    {u : unit | let t : tally list = tallies g l p q in 0 <= years t && years t <= 2025 - year && (0 < years t || Lead.sown t =
      0Z)} =
  let t = tallies g l p q in
  one_a_year_def l year; tallies_def g l p q; years_def t; Lead.sown_def t;
  match l with [] -> () | _ :: rest -> years_range g rest p q (year + 1)
[@@decreases let y : int = year in 2025 - y]

(* The mean over the years with data divides all shares by one number, so it decides nothing here: the sums do. *)
let (which_land @ total) (l : {l : tally list | 0 <= years l && years l <= 8 && (0 < years l || Lead.sown l = 0Z)}) :
    {u : unit | is_cropland l === mostly_sown l} =
  let k = usual l Kharif in
  is_cropland_def l; mostly_sown_def l; usual_def l Kharif; Fraction.positive_def k; Fraction.zero_def ();
  Fraction.divided_def (shares l Kharif) (years l); Lead.sums l 1;
  let one (c : int) : {u : unit | years l <= 0 || (Fraction.at_most (usual l (Class c)) k === in_front l c)} =
    in_front_def l c; usual_def l (Class c); Lead.sums l c; Fraction.at_most_def (usual l (Class c)) k;
    Fraction.divided_def (shares l (Class c)) (years l);
    if 0 < years l then begin
      let under = Bigint.mul (Lead.whole l) (Bigint.of_int (years l)) in
      Exact.above (Lead.whole l) (Bigint.of_int (years l));
      Exact.apart (Lead.sown l) (shares l (Class c)).over under; Outline_laws.signs (Lead.ahead l c) under end else () in
  one 1; one 2; one 3; one 4; one 5; one 6; one 7; one 9; one 12;
  none_larger_def l k 0; none_larger_def l k 1; none_larger_def l k 2; none_larger_def l k 3; none_larger_def l k 4;
    none_larger_def l k 5;
  none_larger_def l k 6; none_larger_def l k 7; none_larger_def l k 8; none_larger_def l k 9; none_larger_def l k 10;
    none_larger_def l k 11;
  none_larger_def l k 12; is_kharif_def 1; is_kharif_def 2; is_kharif_def 3; is_kharif_def 4; is_kharif_def 5; is_kharif_def 6;
    is_kharif_def 7;
  is_kharif_def 8; is_kharif_def 9; is_kharif_def 10; is_kharif_def 11; is_kharif_def 12

(* {1 The answer for one pixel} *)

type good_input = Cropland_kernel.fit

let rec (row_at @ total) (i : good_input) (w : what) (a : int iarray) (r : int) (c : {c : int | 0 <= c && c <=
  i.images.across}) (rest : int list)
    (k : {k : int | 0 <= k && k <= 150_000_000 + c}) (d : {d : int | c <= d && d <= i.images.across}) :
    {u : unit | Cells_spec.holds a (row i w r c rest) k = false
      || (if d < i.images.across then Values.item a (k + (d - c)) =
        figure i w (i.images.row + r) (i.images.col + d) else Cells_spec.holds a rest (k + (d - c)))} =
  good_def i; satisfies_def i Place; Cells_spec.good_part_def i.images;
  row_def i w r c rest; Cells_spec.holds_def a (row i w r c rest) k;
  if c < d then row_at i w a r (c + 1) rest (k + 1) d else ()
[@@decreases let c : int = c in let d : int = d in d - c]

let rec (times_small @ total) (k : {k : int | 1 <= k && k <= 10_000}) (n : {n : int | 0 <= n && n <= 10_000}) :
    {u : unit | 0 <= Indices_spec.times k n && Indices_spec.times k n <= 10_000 * n} =
  Indices_spec.times_def k n; if n = 0 then () else times_small k (n - 1)
[@@decreases let n : int = n in n]

let rec (rows_at @ total) (i : good_input) (w : what) (a : int iarray) (from : {f : int | 0 <= f}) (r : {r : int | from <=
  r && r < i.images.down})
    (c : {c : int | 0 <= c && c < i.images.across}) :
    {u : unit | Cells_spec.holds a (rows i w from) (Indices_spec.times i.images.across from) = false
      || Values.item a (Cells_spec.place i.images r c) = figure i w (i.images.row + r) (i.images.col + c)} =
  good_def i; satisfies_def i Place; Cells_spec.good_part_def i.images; Cells_spec.place_def i.images r c;
  let n = i.images.across in
  rows_def i w from; times_small n from; times_small n r; Indices_spec.times_def n (from + 1);
  if from = r then row_at i w a r 0 (rows i w (from + 1)) (Indices_spec.times n from) c
  else begin row_at i w a from 0 (rows i w (from + 1)) (Indices_spec.times n from) n; rows_at i w a (from + 1) r c end
[@@decreases let f : int = from in let r : int = r in r - f]

(* What the answer says of row [r] and column [c] of the images: whether the land there is mostly sown in the rains, and in how
   many of the eight years the maps have data there. *)
let (each_pixel @ total) (i : input) (f : {f : figures | right i (Pixels f)}) (r : {r : int | 0 <= r && r < i.images.down})
    (c : {c : int | 0 <= c && c < i.images.across}) :
    {u : unit | let k : int = Cells_spec.place i.images r c in
      let l : tally list = tallies i.grid i.covers (i.images.row + r) (i.images.col + c) in
      Values.item f.cropland k = (if mostly_sown l then 1 else 0) && Values.item f.seen k = years l
      && 0 <= years l && years l <= 8 && (0 < years l || Values.item f.cropland k = 0)} =
  right_def i (Pixels f); let p = i.images.row + r in let q = i.images.col + c in
  let l = tallies i.grid i.covers p q in
  good_def i; satisfies_def i Years; satisfies_def i Place; Cells_spec.good_part_def i.images;
    Indices_spec.times_def i.images.across 0;
  rows_at i Flag f.cropland 0 r c; rows_at i Seen f.seen 0 r c; figure_def i Flag p q; figure_def i Seen p q;
  years_range i.grid i.covers p q 2017; which_land l; mostly_sown_def l

(* There is a figure for each pixel of the images and no more, so the list has the order and the length that the cropland of
   [Cells_spec.site] has to have. *)
let rec (as_many @ total) (i : good_input) (w : what) (a : int iarray) (r : {r : int | 0 <= r && r <= i.images.down}) :
    {u : unit | Cells_spec.holds a (rows i w r) (Indices_spec.times i.images.across r) = false || Iarray.length a =
      Cells_spec.size i.images} =
  good_def i; satisfies_def i Place; Cells_spec.good_part_def i.images; Cells_spec.size_def i.images;
  let n = i.images.across in
  rows_def i w r; times_small n r; Indices_spec.times_def n (r + 1); Cells_spec.holds_def a (rows i w r) (Indices_spec.times n r);
  if r = i.images.down then () else begin row_at i w a r 0 (rows i w (r + 1)) (Indices_spec.times n r) n;
    as_many i w a (r + 1) end
[@@decreases let r : int = r in i.images.down - r]

let (lengths @ total) (i : input) (f : {f : figures | right i (Pixels f)}) :
    {u : unit | Iarray.length f.cropland = Cells_spec.size i.images && Iarray.length f.seen = Cells_spec.size i.images} =
  right_def i (Pixels f); good_def i; satisfies_def i Place; Cells_spec.good_part_def i.images;
    Indices_spec.times_def i.images.across 0;
  as_many i Flag f.cropland 0; as_many i Seen f.seen 0

(* {1 No map pixel is lost or counted twice} *)

(* A map pixel counts for the pixel that holds its centre, for its own class, and for nothing else. *)
let (one_vote @ total) (g : grid) (t : cover) (p : near) (q : near) (k : int) (r : int) (c : int) :
    {u : unit | votes g t p q k r c === (kind (Outline_map.value_at t.raster r c) = k
      && Bigint.of_int p = Under.south g (spot t.frame r c) && Bigint.of_int q = Under.east g (spot t.frame r c))} =
  votes_def g t p q k r c; which_pixel g p q (spot t.frame r c)

(* What becomes of a map pixel: it is counted in the images, or has no data, or its centre is outside the images. *)
type fate = Counted | No_data | Outside

let[@def] row_inside (i : input) (s : point) (n : int) =
  Bigint.( <= ) (Bigint.of_int i.images.row) (Under.south i.grid s)
    && Bigint.( < ) (Under.south i.grid s) (Bigint.of_int (i.images.row + n))
let[@def] column_inside (i : input) (s : point) (n : int) =
  Bigint.( <= ) (Bigint.of_int i.images.col) (Under.east i.grid s)
    && Bigint.( < ) (Under.east i.grid s) (Bigint.of_int (i.images.col + n))

let[@def] fate (i : input) (t : cover) (r : int) (c : int) : fate =
  let s : point = spot t.frame r c in
  if kind (Outline_map.value_at t.raster r c) = 0 then No_data
  else if row_inside i s i.images.down && column_inside i s i.images.across then Counted else Outside

let[@def] is_fate (a : fate) (b : fate) =
  match a, b with Counted, Counted | No_data, No_data | Outside, Outside -> true | _ -> false

(* The map pixels with a fate among the first [n] of row [r], and in the first [n] rows. *)
let[@def] rec fates_along (i : input) (t : cover) (w : fate) (r : int) (n : int) =
  if 0 < n then fates_along i t w r (n - 1) + (if is_fate (fate i t r (n - 1)) w then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec fates (i : input) (t : cover) (w : fate) (n : int) =
  if 0 < n then fates i t w (n - 1) + fates_along i t w (n - 1) t.raster.across else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The pixels with data that are counted in the first [n] columns of row [r] of the images, and in the first [n] rows. *)
let[@def] rec sum_row (i : input) (t : cover) (r : int) (n : int) =
  if 0 < n then sum_row i t r (n - 1) + valid (tally i.grid t (i.images.row + r) (i.images.col + (n - 1))) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec sum_all (i : input) (t : cover) (n : int) =
  if 0 < n then sum_all i t (n - 1) + sum_row i t (n - 1) i.images.across else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The sum of the images is taken pixel by pixel of the maps. [with_] says that an image pixel holds a map pixel of one of the
   classes 1 to [k], so with [k] = 12 one with data. *)
let[@def] with_ (g : grid) (t : cover) (p : int) (q : int) (k : int) (r : int) (c : int) =
  0 < kind (Outline_map.value_at t.raster r c) && kind (Outline_map.value_at t.raster r c) <= k && holds g p q (spot t.frame r c)
let[@def] rec data_along (g : grid) (t : cover) (p : int) (q : int) (k : int) (r : int) (n : int) =
  if 0 < n then data_along g t p q k r (n - 1) + (if with_ g t p q k r (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec data_down (g : grid) (t : cover) (p : int) (q : int) (k : int) (n : int) =
  if 0 < n then data_down g t p q k (n - 1) + data_along g t p q k (n - 1) t.raster.across else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

type class_ = {k : int | 1 <= k && k <= 12}

(* One class more is its own pixels more. *)
let rec (class_along @ total) (g : grid) (t : cover) (p : int) (q : int) (k : class_) (r : int) (n : int) :
    {u : unit | data_along g t p q k r n = data_along g t p q (k - 1) r n + along g t p q k r n} =
  data_along_def g t p q k r n; data_along_def g t p q (k - 1) r n; along_def g t p q k r n;
  if n <= 0 then () else begin
    class_along g t p q k r (n - 1); with__def g t p q k r (n - 1); with__def g t p q (k - 1) r (n - 1);
      votes_def g t p q k r (n - 1) end
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (class_down @ total) (g : grid) (t : cover) (p : int) (q : int) (k : class_) (n : int) :
    {u : unit | data_down g t p q k n = data_down g t p q (k - 1) n + down g t p q k n} =
  data_down_def g t p q k n; data_down_def g t p q (k - 1) n; down_def g t p q k n;
  if n <= 0 then () else begin class_down g t p q k (n - 1); class_along g t p q k (n - 1) t.raster.across end
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (no_class_along @ total) (g : grid) (t : cover) (p : int) (q : int) (r : int) (n : int) :
    {u : unit | data_along g t p q 0 r n = 0} =
  data_along_def g t p q 0 r n; with__def g t p q 0 r (n - 1); if 0 < n then no_class_along g t p q r (n - 1) else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (no_class_down @ total) (g : grid) (t : cover) (p : int) (q : int) (n : int) : {u : unit | data_down g t p q 0 n = 0} =
  data_down_def g t p q 0 n;
  if 0 < n then begin no_class_down g t p q (n - 1); no_class_along g t p q (n - 1) t.raster.across end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

type sized = {t : cover | 1 <= t.raster.across && t.raster.across <= 1_000_000 && 1 <= t.raster.down && t.raster.down <=
  1_000_000}

let (valid_is @ total) (g : grid) (t : sized) (p : int) (q : int) :
    {u : unit | valid (tally g t p q) = data_down g t p q 12 t.raster.down} =
  let h = t.raster.down in
  tally_def g t p q; valid_def (tally g t p q); no_class_down g t p q h;
  let one (k : class_) : {u : unit | data_down g t p q k h = data_down g t p q (k - 1) h + number g t p q k
      && 0 <= number g t p q k && number g t p q k <= 1_000_000_000_000} =
    number_def g t p q k; class_down g t p q k h; down_range g t p q k h in
  one 1; one 2; one 3; one 4; one 5; one 6; one 7; one 8; one 9; one 10; one 11; one 12

(* Over the first [m] columns of row [a] of the images, and over its first [m] rows: the first [n] pixels of row [r] of the map.
  *)
let[@def] rec part_row (i : input) (t : cover) (r : int) (n : int) (a : int) (m : int) =
  if 0 < m then part_row i t r n a (m - 1) + data_along i.grid t (i.images.row + a) (i.images.col + (m - 1)) 12 r n else 0
[@@decreases let m : int = m in if 0 < m then m else 0]
let[@def] rec part_all (i : input) (t : cover) (r : int) (n : int) (m : int) =
  if 0 < m then part_all i t r n (m - 1) + part_row i t r n (m - 1) i.images.across else 0
[@@decreases let m : int = m in if 0 < m then m else 0]
(* The same for the first [n] rows of the map. *)
let[@def] rec full_row (i : input) (t : cover) (n : int) (a : int) (m : int) =
  if 0 < m then full_row i t n a (m - 1) + data_down i.grid t (i.images.row + a) (i.images.col + (m - 1)) 12 n else 0
[@@decreases let m : int = m in if 0 < m then m else 0]
let[@def] rec full_all (i : input) (t : cover) (n : int) (m : int) =
  if 0 < m then full_all i t n (m - 1) + full_row i t n (m - 1) i.images.across else 0
[@@decreases let m : int = m in if 0 < m then m else 0]

type placed = {i : input | Cells_spec.good_part i.images}

let[@def] lands (i : input) (t : cover) (r : int) (c : int) (rows : int) (columns : int) =
  let s : point = spot t.frame r c in
  0 < kind (Outline_map.value_at t.raster r c) && row_inside i s rows && column_inside i s columns

let rec (one_more_in_row @ total) (i : placed) (t : cover) (r : int) (n : {n : int | 0 <=
  n && n < 1_000_000}) (a : {a : int | 0 <= a && a < i.images.down})
    (m : {m : int | 0 <= m && m <= i.images.across}) :
    {u : unit | part_row i t r (n + 1) a m = part_row i t r n a m
      + (if 0 < kind (Outline_map.value_at t.raster r n) && Bigint.of_int (i.images.row + a) =
        Under.south i.grid (spot t.frame r n)
          && column_inside i (spot t.frame r n) m then 1 else 0)} =
  Cells_spec.good_part_def i.images; let s = spot t.frame r n in
  part_row_def i t r (n + 1) a m; part_row_def i t r n a m; column_inside_def i s m;
  if m = 0 then () else begin
    one_more_in_row i t r n a (m - 1); column_inside_def i s (m - 1);
    let p : near = i.images.row + a in let q : near = i.images.col + (m - 1) in
    data_along_def i.grid t p q 12 r (n + 1); with__def i.grid t p q 12 r n; which_class (Outline_map.value_at t.raster r n);
      which_pixel i.grid p q s end
[@@decreases let m : int = m in m]

let rec (one_more @ total) (i : placed) (t : cover) (r : int) (n : {n : int | 0 <= n && n < 1_000_000}) (m : {m : int | 0 <=
  m && m <= i.images.down}) :
    {u : unit | part_all i t r (n + 1) m = part_all i t r n m + (if lands i t r n m i.images.across then 1 else 0)} =
  Cells_spec.good_part_def i.images; let s = spot t.frame r n in
  part_all_def i t r (n + 1) m; part_all_def i t r n m; lands_def i t r n m i.images.across; row_inside_def i s m;
  if m = 0 then () else begin
    one_more i t r n (m - 1); lands_def i t r n (m - 1) i.images.across; row_inside_def i s (m - 1);
    one_more_in_row i t r n (m - 1) i.images.across end
[@@decreases let m : int = m in m]

let rec (nothing_yet_row @ total) (i : input) (t : cover) (r : int) (a : int) (m : {m : int | 0 <= m}) :
    {u : unit | part_row i t r 0 a m = 0 && full_row i t 0 a m = 0} =
  part_row_def i t r 0 a m; full_row_def i t 0 a m;
  if m = 0 then () else begin nothing_yet_row i t r a (m - 1);
    data_along_def i.grid t (i.images.row + a) (i.images.col + (m - 1)) 12 r 0;
      data_down_def i.grid t (i.images.row + a) (i.images.col + (m - 1)) 12 0 end
[@@decreases let m : int = m in m]
let rec (nothing_yet @ total) (i : placed) (t : cover) (r : int) (m : {m : int | 0 <= m}) :
    {u : unit | part_all i t r 0 m = 0 && full_all i t 0 m = 0} =
  Cells_spec.good_part_def i.images; part_all_def i t r 0 m; full_all_def i t 0 m;
  if m = 0 then () else begin nothing_yet i t r (m - 1); nothing_yet_row i t r (m - 1) i.images.across end
[@@decreases let m : int = m in m]

let rec (line_lands @ total) (i : placed) (t : cover) (r : int) (n : {n : int | 0 <= n && n <= 1_000_000}) :
    {u : unit | part_all i t r n i.images.down = fates_along i t Counted r n} =
  Cells_spec.good_part_def i.images; fates_along_def i t Counted r n;
  if n = 0 then nothing_yet i t r i.images.down else begin
    line_lands i t r (n - 1); one_more i t r (n - 1) i.images.down; lands_def i t r (n - 1) i.images.down i.images.across;
    fate_def i t r (n - 1); is_fate_def (fate i t r (n - 1)) Counted; which_class (Outline_map.value_at t.raster r (n - 1)) end
[@@decreases let n : int = n in n]

let rec (next_row @ total) (i : input) (t : cover) (n : {n : int | 0 <= n && n < 1_000_000}) (a : int) (m : {m : int | 0 <= m}) :
    {u : unit | full_row i t (n + 1) a m = full_row i t n a m + part_row i t n t.raster.across a m} =
  full_row_def i t (n + 1) a m; full_row_def i t n a m; part_row_def i t n t.raster.across a m;
  if m = 0 then () else begin next_row i t n a (m - 1); data_down_def i.grid t (i.images.row + a) (i.images.col + (m - 1)) 12
    (n + 1) end
[@@decreases let m : int = m in m]
let rec (next_all @ total) (i : placed) (t : cover) (n : {n : int | 0 <= n && n < 1_000_000}) (m : {m : int | 0 <= m}) :
    {u : unit | full_all i t (n + 1) m = full_all i t n m + part_all i t n t.raster.across m} =
  Cells_spec.good_part_def i.images; full_all_def i t (n + 1) m; full_all_def i t n m; part_all_def i t n t.raster.across m;
  if m = 0 then () else begin next_all i t n (m - 1); next_row i t n (m - 1) i.images.across end
[@@decreases let m : int = m in m]

let rec (all_lands @ total) (i : placed) (t : sized) (n : {n : int | 0 <= n && n <= 1_000_000}) :
    {u : unit | full_all i t n i.images.down = fates i t Counted n} =
  Cells_spec.good_part_def i.images; fates_def i t Counted n;
  if n = 0 then nothing_yet i t 0 i.images.down else begin
    all_lands i t (n - 1); next_all i t (n - 1) i.images.down; line_lands i t (n - 1) t.raster.across end
[@@decreases let n : int = n in n]

let rec (same_row @ total) (i : input) (t : sized) (a : int) (m : {m : int | 0 <= m}) : {u : unit | sum_row i t a m =
  full_row i t t.raster.down a m} =
  sum_row_def i t a m; full_row_def i t t.raster.down a m;
  if m = 0 then () else begin same_row i t a (m - 1); valid_is i.grid t (i.images.row + a) (i.images.col + (m - 1)) end
[@@decreases let m : int = m in m]
let rec (same_all @ total) (i : placed) (t : sized) (m : {m : int | 0 <= m}) : {u : unit | sum_all i t m =
  full_all i t t.raster.down m} =
  Cells_spec.good_part_def i.images; sum_all_def i t m; full_all_def i t t.raster.down m;
  if m = 0 then () else begin same_all i t (m - 1); same_row i t (m - 1) i.images.across end
[@@decreases let m : int = m in m]

let rec (one_fate_row @ total) (i : input) (t : cover) (r : int) (n : {n : int | 0 <= n && n <= 1_000_000}) :
    {u : unit | fates_along i t Counted r n + fates_along i t No_data r n + fates_along i t Outside r n = n} =
  fates_along_def i t Counted r n; fates_along_def i t No_data r n; fates_along_def i t Outside r n;
  if n = 0 then () else begin one_fate_row i t r (n - 1); let f = fate i t r (n - 1) in is_fate_def f Counted;
    is_fate_def f No_data; is_fate_def f Outside end
[@@decreases let n : int = n in n]
let rec (one_fate @ total) (i : input) (t : sized) (n : {n : int | 0 <= n && n <= 1_000_000}) :
    {u : unit | Bigint.of_int (fates i t Counted n + fates i t No_data n + fates i t Outside n) =
      Bigint.mul (Bigint.of_int n) (Bigint.of_int t.raster.across)} =
  fates_def i t Counted n; fates_def i t No_data n; fates_def i t Outside n;
  if n = 0 then () else begin one_fate i t (n - 1); one_fate_row i t (n - 1) t.raster.across;
    Exact.apart (Bigint.of_int n) 1Z (Bigint.of_int t.raster.across);
    let within (a : {a : number | Bigint.( <= ) 0Z a && Bigint.( <= ) a 1_000_000Z}) (b : {b : number | Bigint.( <=
      ) 0Z b && Bigint.( <= ) b 1_000_000Z}) :
        {u : unit | Bigint.( <= ) 0Z (Bigint.mul a b) && Bigint.( <= ) (Bigint.mul a b) 1_000_000_000_000Z} =
      Exact.positive a b; Exact.order a 1_000_000Z b in
    within (Bigint.of_int (n - 1)) (Bigint.of_int t.raster.across) end
[@@decreases let n : int = n in n]

(* The pixels with data that all image pixels count, those without data and those outside the images are all pixels of the map. *)
let (none_lost @ total) (i : placed) (t : sized) :
    {u : unit | sum_all i t i.images.down = fates i t Counted t.raster.down
      && Bigint.of_int (sum_all i t i.images.down + fates i t No_data t.raster.down + fates i t Outside t.raster.down)
        = Bigint.mul (Bigint.of_int t.raster.down) (Bigint.of_int t.raster.across)} =
  Cells_spec.good_part_def i.images; same_all i t i.images.down; all_lands i t t.raster.down; one_fate i t t.raster.down

(* {1 What the shares are made of}  The number of each class in an image pixel, by its code, and the land that [grows] says has a
   crop in the rains. *)

let[@def] rec in_the_rains (g : grid) (t : cover) (p : int) (q : int) (k : int) =
  if 0 < k then in_the_rains g t p q (k - 1) + (if grows (crops_of k) Rains then number g t p q k else 0) else 0
[@@decreases let k : int = k in if 0 < k then k else 0]

let (its_number @ total) (g : grid) (t : cover) (p : int) (q : int) (k : class_) :
    {u : unit | of_class (tally g t p q) k = number g t p q k} = tally_def g t p q; of_class_def (tally g t p q) k

let (its_crops @ total) (g : grid) (t : sized) (p : int) (q : int) :
    {u : unit | amount (tally g t p q) Kharif = in_the_rains g t p q 12} =
  tally_def g t p q; amount_def (tally g t p q) Kharif; in_the_rains_def g t p q 0;
  let one (k : class_) : {u : unit | in_the_rains g t p q k = in_the_rains g t p q (k - 1) + (if k = 8 || k = 10 || k =
    11 then number g t p q k else 0)
      && 0 <= number g t p q k && number g t p q k <= 1_000_000_000_000} =
    in_the_rains_def g t p q k; which_crops k; is_kharif_def k; number_def g t p q k; down_range g t p q k t.raster.down in
  one 1; one 2; one 3; one 4; one 5; one 6; one 7; one 8; one 9; one 10; one 11; one 12

(* The maps that have a pixel with data, of any class, in an image pixel. *)
let[@def] rec with_data (g : grid) (l : cover list) (p : int) (q : int) =
  match l with [] -> 0 | t :: rest -> (if data_down g t p q 12 t.raster.down = 0 then 0 else 1) + with_data g rest p q

let rec (which_years @ total) (g : grid) (l : {l : cover list | all_whole l}) (p : int) (q : int) :
    {u : unit | years (tallies g l p q) = with_data g l p q} =
  all_whole_def l; tallies_def g l p q; years_def (tallies g l p q); with_data_def g l p q;
  match l with [] -> () | t :: rest ->
    which_years g rest p q; valid_is g t p q; tally_def g t p q; valid_def (tally g t p q);
    let one (k : class_) : {u : unit | 0 <= number g t p q k && number g t p q k <= 1_000_000_000_000} =
      number_def g t p q k; down_range g t p q k t.raster.down in
    one 1; one 2; one 3; one 4; one 5; one 6; one 7; one 8; one 9; one 10; one 11; one 12

(* {1 What is accepted, map by map} *)

let[@def] rec map_of (l : cover list) (j : int) : cover option =
  match l with [] -> None | t :: rest -> if j = 0 then Some t else if 0 < j then map_of rest (j - 1) else None

(* Map [j] is that of the year 2017 + j, for [j] from 0 to 7, and there is no other. *)
let rec (its_year @ total) (l : cover list) (year : {y : int | 2017 <= y && y <= 2025 && one_a_year l y}) (j : {j : int | j <=
  1_000}) :
    {u : unit | match map_of l j with Some t -> 0 <= j && year + j <= 2024 && t.year = year + j | None ->
      j < 0 || 2024 < year + j} =
  one_a_year_def l year; map_of_def l j;
  match l with [] -> () | _ :: rest -> if j <= 0 then () else its_year rest (year + 1) (j - 1)
[@@decreases let y : int = year in 2025 - y]

let rec (its_bytes @ total) (l : {l : cover list | all_whole l}) (j : int) :
    {u : unit | match map_of l j with None -> true | Some t ->
      Bigint.of_int (Outline_map.size t.raster.bytes) = Bigint.mul (Bigint.of_int t.raster.down) (Bigint.of_int t.raster.across)
      && 1 <= t.raster.across && t.raster.across <= 1_000_000 && 1 <= t.raster.down && t.raster.down <= 1_000_000} =
  all_whole_def l; map_of_def l j;
  match l with [] -> () | t :: rest -> Outline_map.whole_def t.raster; if j <= 0 then () else its_bytes rest (j - 1)

(* An answer with figures: the maps are those of the eight years, and each pixel of each of them is counted once, or has no data,
   or has its centre outside the images. The sum is over the numbers that [each_pixel] compares. *)
let (every_map @ total) (i : input) (f : {f : figures | right i (Pixels f)}) (j : {j : int | 0 <= j && j <= 7}) :
    {u : unit | match map_of i.covers j with
      | Some t -> t.year = 2017 + j && sum_all i t i.images.down = fates i t Counted t.raster.down
        && Bigint.of_int (sum_all i t i.images.down + fates i t No_data t.raster.down + fates i t Outside t.raster.down)
          = Bigint.of_int (Outline_map.size t.raster.bytes)
      | None -> false} =
  right_def i (Pixels f); good_def i; satisfies_def i Years; satisfies_def i Bytes; satisfies_def i Place;
  one_a_year_def i.covers 2017; its_year i.covers 2017 j; its_bytes i.covers j;
  match map_of i.covers j with Some t -> none_lost i t | None -> ()

(* Input that meets the six conditions is not refused. *)
let (answered @ total) (i : {i : input | good i}) (c : condition) : {u : unit | right i (Refused c) = false} =
  right_def i (Refused c); good_def i

(* {1 The grid of the maps}  A centre is in the middle between the sides of its pixel, which are whole widths from the corner. *)

module Sides = struct
  open Bigint
  let[@def] west (f : frame) (c : number) = units f.left + c * units f.wide
  let[@def] north (f : frame) (r : number) = units f.top - r * units f.high
end

let (in_units @ total) (x : {x : binary | exact x}) :
    {u : unit | Outline_exact.is_binary x.m x.e (units x) && Bigint.mul 2Z (units (half x)) = units x} =
  exact_def x; units_def x; units_def (half x); half_def x; let h = half x in
  match Outline_exact.of_binary x.m x.e, Outline_exact.of_binary h.m h.e with
  | Some v, Some w -> Outline_exact.one_step_finer x.m x.e w; Outline_exact.same_value x.m x.e v (Bigint.mul 2Z w)
  | _ -> ()

let (middle @ total) (f : {f : frame | frame_exact f}) (r : int) (c : int) :
    {u : unit | let p : point = Centre.degrees f r c in let a : number = Bigint.of_int r in let b : number = Bigint.of_int c in
      Bigint.mul 2Z p.x = Bigint.add (Sides.west f b) (Sides.west f (Bigint.add b 1Z))
      && Bigint.mul 2Z p.y = Bigint.add (Sides.north f a) (Sides.north f (Bigint.add a 1Z))} =
  frame_exact_def f; Centre.degrees_def f r c; let a = Bigint.of_int r in let b = Bigint.of_int c in
  in_units f.wide; in_units f.high;
  Sides.west_def f b; Sides.west_def f (Bigint.add b 1Z); Sides.north_def f a; Sides.north_def f (Bigint.add a 1Z);
  let open_ (n : number) (h : number) : {u : unit | Bigint.mul (Bigint.add (Bigint.mul 2Z n) 1Z) h =
    Bigint.add (Bigint.mul n (Bigint.mul 2Z h)) h
      && Bigint.mul (Bigint.add n 1Z) (Bigint.mul 2Z h) = Bigint.add (Bigint.mul n (Bigint.mul 2Z h)) (Bigint.mul 2Z h)} = () in
  open_ b (units (half f.wide)); open_ a (units (half f.high))
