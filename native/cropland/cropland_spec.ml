(* Which pixels of the 500 m images are cropland, from the land cover maps of 10 m. Definition, after rule.md.

   The maps are in degrees and the images on the sinusoidal grid of MODIS. Places are whole numbers without a bound:
   units of a degree as in [Outline_exact], and 10^-15 m after the projection, which is that of [Cells_spec]. *)
module Outline_spec = Areas.Outline_spec
module Outline_exact = Areas.Outline_exact
module Outline_map = Areas.Outline_map
module Sphere = Cells_spec.Sphere
open Outline_spec

(* {1 What is given} *)

(* A number of a file, m * 2^e. *)
type binary = { m : int; e : int }

(* The grid of a map as in its file, in degrees: the west and the north side, and the width and height of a pixel. *)
type frame = { left : binary; top : binary; wide : binary; high : binary }

(* The land cover map of a year: a byte for each pixel, row by row from the north. *)
type cover = { year : int; frame : frame; raster : Outline_map.raster }

type input = {
  covers : cover list;
  grid : grid;                (* of the images, in 10^-15 m *)
  images : Cells_spec.part;   (* the rows and columns of it that the images have *)
}

(* {1 The centre of a pixel of the maps} *)

let[@def] units (x : binary) : Bigint.t = match Outline_exact.of_binary x.m x.e with Some v -> v | None -> 0Z
let[@def] half (x : binary) : binary = { m = x.m; e = x.e - 1 }

module Centre = struct
  open Bigint
  let[@def] degrees (f : frame) (r : int) (c : int) : point =
    { x = units f.left + (2Z * of_int c + 1Z) * units (half f.wide); y =
      units f.top - (2Z * of_int r + 1Z) * units (half f.high) }

  (* The sides of row [p] and column [q] of the grid of the images. *)
  let[@def] west (g : grid) (q : int) = let h : number = g.half_width in g.west + 2Z * of_int q * h
  let[@def] north (g : grid) (p : int) = let h : number = g.half_height in g.north - 2Z * of_int p * h
end

(* The sides of the map pixels: the west side of column [c] and the north side of row [r]. *)
module Sides = struct
  open Bigint
  let[@def] west (f : frame) (c : number) = units f.left + c * units f.wide
  let[@def] north (f : frame) (r : number) = units f.top - r * units f.high
end

(* The centre of the map pixel in row [r] and column [c], projected. *)
let[@def] spot (f : frame) (r : int) (c : int) : point = Sphere.flat (Outline_exact.degree ()) (Centre.degrees f r c)

(* The image pixel in row [p] and column [q] holds the point. Its west and north side belong to it, the others do not. *)
let[@def] in_row (g : grid) (p : int) (s : point) = Bigint.( < ) (Centre.north g (p + 1)) s.y && Bigint.( <=
  ) s.y (Centre.north g p)
let[@def] in_column (g : grid) (q : int) (s : point) = Bigint.( <= ) (Centre.west g q) s.x
  && Bigint.( < ) s.x (Centre.west g (q + 1))
let[@def] holds (g : grid) (p : int) (q : int) (s : point) = in_row g p s && in_column g q s

(* {1 Counting} *)

(* The class of a value: plantation, 13, counts as trees, 6. Any other value than 1 to 13 is no data, 0. *)
let[@def] kind (v : int) = if v = 13 then 6 else if 1 <= v && v <= 12 then v else 0

(* Pixel (r, c) of map [t] has class [k], and its centre is in pixel (p, q) of the images. *)
let[@def] votes (g : grid) (t : cover) (p : int) (q : int) (k : int) (r : int) (c : int) =
  kind (Outline_map.value_at t.raster r c) = k && holds g p q (spot t.frame r c)

(* How many of the first [n] pixels of row [r] do, and how many in the first [n] rows. *)
let[@def] rec along (g : grid) (t : cover) (p : int) (q : int) (k : int) (r : int) (n : int) =
  if 0 < n then along g t p q k r (n - 1) + (if votes g t p q k r (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec down (g : grid) (t : cover) (p : int) (q : int) (k : int) (n : int) =
  if 0 < n then down g t p q k (n - 1) + along g t p q k (n - 1) t.raster.across else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The number of map pixels of class [k] whose centre is in pixel (p, q) of the images. *)
let[@def] number (g : grid) (t : cover) (p : int) (q : int) (k : int) = down g t p q k t.raster.down

(* The numbers of the twelve classes in one pixel of the images and one year. *)
type tally = { n1 : int; n2 : int; n3 : int; n4 : int; n5 : int; n6 : int; n7 : int; n8 : int; n9 : int; n10 : int; n11 : int;
  n12 : int }

let[@def] tally (g : grid) (t : cover) (p : int) (q : int) : tally =
  let n (k : int) : int = number g t p q k in
  { n1 = n 1; n2 = n 2; n3 = n 3; n4 = n 4; n5 = n 5; n6 = n 6; n7 = n 7; n8 = n 8; n9 = n 9; n10 = n 10; n11 = n 11; n12 = n 12 }

let[@def] rec tallies (g : grid) (l : cover list) (p : int) (q : int) : tally list =
  match l with [] -> [] | t :: rest -> tally g t p q :: tallies g rest p q

(* {1 Shares} *)

(* The pixels with data, which is every class. *)
let[@def] valid (t : tally) = t.n1 + t.n2 + t.n3 + t.n4 + t.n5 + t.n6 + t.n7 + t.n8 + t.n9 + t.n10 + t.n11 + t.n12

(* The land with a crop in the rainy season, June to October: one crop then (8), two crops (10) or three (11). *)
type land_ = Kharif | Class of int

let[@def] is_kharif (k : int) = k = 8 || k = 10 || k = 11

let[@def] of_class (t : tally) (k : int) =
  if k <= 6 then (if k <= 3 then (if k = 1 then t.n1 else if k = 2 then t.n2 else t.n3) else if k = 4 then t.n4 else if k =
    5 then t.n5 else t.n6)
  else if k <= 9 then (if k = 7 then t.n7 else if k = 8 then t.n8 else t.n9) else if k = 10 then t.n10 else if k =
    11 then t.n11 else t.n12

let[@def] amount (t : tally) (w : land_) = match w with Kharif -> t.n8 + t.n10 + t.n11 | Class k -> of_class t k

(* A fraction, with [under] above 0. *)
type fraction = { over : Bigint.t; under : Bigint.t }

module Fraction = struct
  open Bigint
  let[@def] zero (u : unit) : fraction = { over = 0Z; under = 1Z }
  let[@def] plus (a : fraction) (b : fraction) : fraction = { over = a.over * b.under + b.over * a.under; under =
    a.under * b.under }
  let[@def] divided (a : fraction) (n : int) : fraction = { over = a.over; under = a.under * of_int n }
  let[@def] at_most (a : fraction) (b : fraction) = a.over * b.under <= b.over * a.under
  let[@def] positive (a : fraction) = 0Z < a.over
end

let[@def] share (t : tally) (w : land_) : fraction = { over = Bigint.of_int (amount t w); under = Bigint.of_int (valid t) }

(* The sum of the shares over the years in which the pixel has data, and how many they are. *)
let[@def] rec shares (l : tally list) (w : land_) : fraction =
  match l with [] -> Fraction.zero () | t :: rest -> if 0 < valid t then Fraction.plus (share t w) (shares rest w)
    else shares rest w
let[@def] rec years (l : tally list) = match l with [] -> 0 | t :: rest -> (if 0 < valid t then 1 else 0) + years rest

(* The map pixels with data, of all years together. *)
let[@def] rec pixels (l : tally list) = match l with [] -> 0 | t :: rest -> valid t + pixels rest

(* The usual share: the mean over these years, 0 when there are none. *)
let[@def] usual (l : tally list) (w : land_) : fraction = if 0 < years l then Fraction.divided (shares l w) (years l)
  else Fraction.zero ()

(* None of the classes 1 to [k] that are not kharif has a larger usual share than [best]. *)
let[@def] rec none_larger (l : tally list) (best : fraction) (k : int) =
  if 0 < k then (is_kharif k || Fraction.at_most (usual l (Class k)) best) && none_larger l best (k - 1) else true
[@@decreases let k : int = k in if 0 < k then k else 0]

let[@def] is_cropland (l : tally list) =
  let k : fraction = usual l Kharif in Fraction.positive k && none_larger l k 12

(* {1 The answer} *)

(* 1 for a cropland pixel and 0 for another; in how many of the years a map pixel in it has data; and how many map pixels in it
   have data, counted once for each year. *)
type what = Flag | Seen | Known

let[@def] figure (i : input) (w : what) (p : int) (q : int) =
  let l : tally list = tallies i.grid i.covers p q in
  match w with Flag -> if is_cropland l then 1 else 0 | Seen -> years l | Known -> pixels l

(* The figures of row [r] of the images from column [c] on, and those of the rows from [r] on. *)
let[@def] rec row (i : input) (w : what) (r : int) (c : int) (rest : int list) : int list =
  if 0 <= c && c < i.images.across then figure i w (i.images.row + r) (i.images.col + c) :: row i w r (c + 1) rest else rest
[@@decreases let c : int = c in if 0 <= c && c < i.images.across then i.images.across - c else 0]
let[@def] rec rows (i : input) (w : what) (r : int) : int list =
  if 0 <= r && r < i.images.down then row i w r 0 (rows i w (r + 1)) else []
[@@decreases let r : int = r in if 0 <= r && r < i.images.down then i.images.down - r else 0]

(* {1 What is refused} *)

type condition =
  | Years    (* there is a map for each of the years 2017 to 2024, in this order *)
  | Numbers  (* the grid of the first map: each number is given with an exponent from -99 to 100, which makes it and its half whole
                numbers of units, and the width and height are above 0. The exponent decides, not the value: 4 * 2^-100 is refused *)
  | Frames   (* all maps have the size of the first and its grid, with the same m and e in each number. 1 * 2^-2 and 2 * 2^-3 are
                one value and count as two grids *)
  | Bytes    (* each map has a byte for each pixel, and 1 to 1,000,000 rows and columns *)
  | Poles    (* the maps lie between 90 degrees north and 90 degrees south, and [Sphere.cosine] is above 0 for each row *)
  | Longitudes (* the maps lie between 180 degrees west and 180 degrees east *)
  | Place    (* the images have 1 to 10,000 rows and columns, and begin at most 1,000,000 of them from the corner of the grid *)

let[@def] rec one_a_year (l : cover list) (year : int) =
  match l with [] -> year = 2025 | t :: rest -> year < 2025 && t.year = year && one_a_year rest (year + 1)

let[@def] exact (x : binary) = -99 <= x.e && x.e <= 100
let[@def] frame_exact (f : frame) = exact f.left && exact f.top && exact f.wide && exact f.high && 0 < f.wide.m && 0 < f.high.m

let[@def] same (x : binary) (y : binary) = x.m = y.m && x.e = y.e
let[@def] same_frame (f : frame) (g : frame) =
  same f.left g.left && same f.top g.top && same f.wide g.wide && same f.high g.high
let[@def] rec same_frames (l : cover list) (f : frame) (across : int) (down : int) =
  match l with [] -> true
  | t :: rest -> same_frame t.frame f && t.raster.across = across && t.raster.down = down && same_frames rest f across down
let[@def] rec all_whole (l : cover list) =
  match l with [] -> true
  | t :: rest -> Outline_map.whole t.raster && 1 <= t.raster.across && t.raster.across <= 1_000_000 && 1 <= t.raster.down
    && t.raster.down <= 1_000_000 && all_whole rest

(* The cosine at the centres of row [r]. *)
let[@def] cosine_of (f : frame) (r : int) =
  Sphere.cosine (Bigint.( / ) (Bigint.( * ) (Centre.degrees f r 0).y (Sphere.turn ())) (Outline_exact.degree ()))
let[@def] rec between_poles (f : frame) (n : int) =
  if 0 < n then Bigint.( < ) 0Z (cosine_of f (n - 1)) && between_poles f (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] degrees (n : Bigint.t) = Bigint.( * ) n (Outline_exact.degree ())

(* The north side of the first row and the south side of the last, and the west side of the first column and the east side of the
   last. *)
let[@def] in_latitudes (t : cover) (most : Bigint.t) = Bigint.( <= ) (Sides.north t.frame 0Z) (degrees most)
  && Bigint.( <= ) (degrees (Bigint.neg most)) (Sides.north t.frame (Bigint.of_int t.raster.down))
let[@def] in_longitudes (t : cover) = Bigint.( <= ) (degrees (-180Z)) (Sides.west t.frame 0Z)
  && Bigint.( <= ) (Sides.west t.frame (Bigint.of_int t.raster.across)) (degrees 180Z)

(* Without any map only [Years] is false. *)
let[@def] satisfies (i : input) (c : condition) =
  match c, i.covers with
  | Place, _ -> Cells_spec.good_part i.images
  | Years, l -> one_a_year l 2017
  | _, [] -> true
  | Numbers, t :: _ -> frame_exact t.frame
  | Frames, t :: _ -> same_frames i.covers t.frame t.raster.across t.raster.down
  | Bytes, _ -> all_whole i.covers
  | Poles, t :: _ -> in_latitudes t 90Z && between_poles t.frame t.raster.down
  | Longitudes, t :: _ -> in_longitudes t

let[@def] good (i : input) =
  satisfies i Years && satisfies i Numbers && satisfies i Frames && satisfies i Bytes && satisfies i Poles
  && satisfies i Longitudes && satisfies i Place

type figures = { cropland : int iarray; seen : int iarray; known : int iarray }
type answer = Refused of condition | Pixels of figures

(* A refusal names a condition that is false. Any other answer has the three figures of each pixel, row by row. *)
let[@def] right (i : input) (a : answer) =
  match a with
  | Refused c -> satisfies i c = false
  | Pixels f -> good i && Cells_spec.holds f.cropland (rows i Flag 0) 0 && Cells_spec.holds f.seen (rows i Seen 0) 0
    && Cells_spec.holds f.known (rows i Known 0) 0
