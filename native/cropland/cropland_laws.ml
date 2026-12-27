(* What follows from the definitions of [Cropland_spec]: rows and columns of the maps that a pixel of the images holds. *)
open Cropland_spec
open Cropland_spec.Outline_spec
module Outline_laws = Areas.Outline_laws

module Exact = struct
  open Bigint
  let (positive @ total) (a : {a : number | 0Z <= a}) (b : {b : number | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
  let (above @ total) (a : {a : number | 0Z < a}) (b : {b : number | 0Z < b}) : {u : unit | 0Z < a * b} = ()
  let (apart @ total) (a : number) (b : number) (c : number) : {u : unit | (a - b) * c = a * c - b * c} = ()
  let (order @ total) (a : number) (b : {b : number | a <= b}) (c : {c : number | 0Z <= c}) : {u : unit | a * c <= b * c} =
    positive (b - a) c; apart b a c

  (* A quotient that is rounded down is at least [l] when the number is at least [l] times the divisor. *)
  let (quotient @ total) (n : number) (m : {m : number | 0Z < m}) (l : number) : {u : unit | (l <= n / m) === (l * m <= n)} =
    let q = n / m in
    if l <= q then order l q m else begin order (q + 1Z) l m; apart (q + 1Z) q m end

  (* The smallest [k] with [n <= 2 k p]. *)
  let[@inline] (first @ total) (n : number) (p : {p : number | 0Z < p}) :
      {k : number | n <= 2Z * k * p && 2Z * (k - 1Z) * p < n} =
    let k = (n + 2Z * p - 1Z) / (2Z * p) in ghost_ (apart k 1Z p); k

  let (regroup @ total) (a : number) (c : number) (h : number) (k : number) (g : number) (s : number) :
      {u : unit | (a + (2Z * c + 1Z) * h) * k = a * k + 2Z * c * (h * k) + h * k
        && (a - (2Z * c + 1Z) * h) * k = a * k - 2Z * c * (h * k) - h * k && a * g * s = a * (g * s)} = ()
end

(* {1 A centre and a line of the grid} *)

let[@def] scale (u : unit) = Bigint.( * ) (Outline_exact.degree ()) (Sphere.one ())
(* 10^-15 m to the east, times 10^24, for a degree of longitude in row [r]. *)
let[@def] stretch (f : frame) (r : int) = Bigint.( * ) (Sphere.great ()) (cosine_of f r)

let (scales @ total) (u : unit) : {u : unit | Bigint.( < ) 0Z (Outline_exact.degree ()) && Bigint.( < ) 0Z (scale ())
  && Bigint.( < ) 0Z (Sphere.great ())} =
  scale_def (); Sphere.one_def (); Sphere.great_def (); Outline_exact.degree_def ();
  let rec positive (b : {b : number | Bigint.( < ) 0Z b}) (k : {k : int | 0 <=
    k}) : {u : unit | Bigint.( < ) 0Z (Outline_exact.power b k)} =
    Outline_exact.power_def b k; if k = 0 then () else begin positive b (k - 1); Exact.above b (Outline_exact.power b (k - 1)) end
  [@@decreases let k : int = k in k] in
  positive 2Z 100; positive 5Z 20; Exact.above (Outline_exact.power 2Z 100) (Outline_exact.power 5Z 20)

module Side = struct
  open Bigint
  (* What 2 [c] times half a pixel has to reach for column [c] to be east of [l]. *)
  let[@def] east (f : frame) (stretch : number) (l : number) =
    l * scale () - units f.left * stretch - units (half f.wide) * stretch
  let[@def] south (f : frame) (l : number) =
    units f.top * Sphere.great () - units (half f.high) * Sphere.great () - (l + 1Z) * Outline_exact.degree () + 1Z
end

let (column_says @ total) (f : frame) (r : int) (c : int) (l : number) :
    {u : unit | (Bigint.( <= ) l (spot f r c).x)
      === (Bigint.( <= ) (Side.east f (stretch f r) l) (Bigint.( * ) (Bigint.( * ) 2Z (Bigint.of_int c))
        (Bigint.( * ) (units (half f.wide)) (stretch f r))))} =
  let d = Outline_exact.degree () in let p = Centre.degrees f r c in
  scales (); scale_def (); stretch_def f r; Side.east_def f (stretch f r) l;
  spot_def f r c; Sphere.flat_def d p; cosine_of_def f r; Centre.degrees_def f r c; Centre.degrees_def f r 0;
  Exact.regroup (units f.left) (Bigint.of_int c) (units (half f.wide)) (stretch f r) (Sphere.great ()) (cosine_of f r);
  Exact.regroup p.x 0Z 0Z 0Z (Sphere.great ()) (cosine_of f r);
  Exact.quotient (Bigint.( * ) p.x (stretch f r)) (scale ()) l

let (row_says @ total) (f : frame) (r : int) (c : int) (l : number) :
    {u : unit | (Bigint.( <= ) (spot f r c).y l)
      === (Bigint.( <= ) (Side.south f l) (Bigint.( * ) (Bigint.( * ) 2Z (Bigint.of_int r)) (Bigint.( * ) (units (half f.high))
        (Sphere.great ()))))} =
  let d = Outline_exact.degree () in let p = Centre.degrees f r c in
  scales (); Side.south_def f l; spot_def f r c; Sphere.flat_def d p; Centre.degrees_def f r c;
  Exact.regroup (units f.top) (Bigint.of_int r) (units (half f.high)) (Sphere.great ()) 0Z 0Z;
  Exact.quotient (Bigint.( * ) p.y (Sphere.great ())) d (Bigint.add l 1Z)

(* The height of a centre depends on its row only. *)
let (level @ total) (f : frame) (r : int) (c : int) (b : int) : {u : unit | (spot f r c).y = (spot f r b).y} =
  let d = Outline_exact.degree () in
  spot_def f r c; spot_def f r b; Sphere.flat_def d (Centre.degrees f r c); Sphere.flat_def d (Centre.degrees f r b);
  Centre.degrees_def f r c; Centre.degrees_def f r b

(* {1 The map pixels that an image pixel holds} *)

(* A map between the poles, with pixels that have a size. *)
let[@def] fits (t : cover) =
  frame_exact t.frame && between_poles t.frame t.raster.down && 1 <= t.raster.across && t.raster.across <= 1_000_000
  && 1 <= t.raster.down && t.raster.down <= 1_000_000
type map = {t : cover | fits t}

let rec (above_the_plane @ total) (f : frame) (n : int) (r : {r : int | 0 <= r && r < n}) :
    {u : unit | between_poles f n = false || Bigint.( < ) 0Z (cosine_of f r)} =
  between_poles_def f n; if r = n - 1 then () else above_the_plane f (n - 1) r
[@@decreases let n : int = n in n]

let (sizes @ total) (f : {f : frame | frame_exact f}) : {u : unit | Bigint.( < ) 0Z (units (half f.wide))
  && Bigint.( < ) 0Z (units (half f.high))} =
  let one (x : {x : binary | exact x && 0 < x.m}) : {u : unit | Bigint.( < ) 0Z (units (half x))} =
    exact_def x; half_def x; units_def (half x); scales (); let h = half x in
    match Outline_exact.of_binary h.m h.e with
    | None -> ()
    | Some v ->
      Outline_exact.is_binary_def h.m h.e v;
      let rec positive (k : {k : int | 0 <= k}) : {u : unit | Bigint.( < ) 0Z (Outline_exact.power 2Z k)} =
        Outline_exact.power_def 2Z k; if k = 0 then () else positive (k - 1)
      [@@decreases let k : int = k in k] in
      if h.e < 0 then begin
        let k = - h.e in positive k; Exact.above (Bigint.of_int h.m) (Outline_exact.degree ());
          Outline_laws.signs v (Outline_exact.power 2Z k)
      end else begin
        positive h.e; Exact.above (Bigint.of_int h.m) (Outline_exact.power 2Z h.e);
        Exact.above (Bigint.( * ) (Bigint.of_int h.m) (Outline_exact.power 2Z h.e)) (Outline_exact.degree ())
      end in
  frame_exact_def f; one f.wide; one f.high

(* [k] is the first column of row [r] whose centre is not west of [l]. *)
let[@def] first_column (t : cover) (r : int) (l : number) (k : int) =
  0 <= k && k <= t.raster.across && (k = 0 || Bigint.( < ) (spot t.frame r (k - 1)).x l)
  && (k = t.raster.across || Bigint.( <= ) l (spot t.frame r k).x)
(* [k] is the first row whose centres are not north of [l]. *)
let[@def] first_row (t : cover) (l : number) (k : int) =
  0 <= k && k <= t.raster.down && (k = 0 || Bigint.( < ) l (spot t.frame (k - 1) 0).y)
  && (k = t.raster.down || Bigint.( <= ) (spot t.frame k 0).y l)

let (twice_more @ total) (a : int) (b : {b : int | a <= b}) (p : {p : number | Bigint.( < ) 0Z p}) :
    {u : unit | Bigint.( <= ) (Bigint.( * ) (Bigint.( * ) 2Z (Bigint.of_int a)) p) (Bigint.( * ) (Bigint.( * ) 2Z (Bigint.of_int
      b)) p)} =
  Exact.order (Bigint.( * ) 2Z (Bigint.of_int a)) (Bigint.( * ) 2Z (Bigint.of_int b)) p

(* So the columns from [k] on, and no others, are not west of it, and the rows from [k] on not north of it. *)
let (columns_from @ total) (t : map) (r : {r : int | 0 <= r && r < t.raster.down}) (l : number) (k : {k : int | first_column t r
  l k})
    (c : {c : int | 0 <= c && c < t.raster.across}) : {u : unit | (Bigint.( <= ) l (spot t.frame r c).x) === (k <= c)} =
  let f = t.frame in
  fits_def t; first_column_def t r l k; column_says f r c l; sizes f; above_the_plane f t.raster.down r; stretch_def f r;
    scales ();
  Exact.above (Sphere.great ()) (cosine_of f r); Exact.above (units (half f.wide)) (stretch f r);
  let p = Bigint.( * ) (units (half f.wide)) (stretch f r) in
  if k <= c then begin column_says f r k l; twice_more k c p end else begin column_says f r (k - 1) l; twice_more c (k - 1) p end

let (rows_from @ total) (t : map) (l : number) (k : {k : int | first_row t l k})
    (r : {r : int | 0 <= r && r < t.raster.down}) (c : int) : {u : unit | (Bigint.( <= ) (spot t.frame r c).y l) === (k <= r)} =
  let f = t.frame in
  fits_def t; first_row_def t l k; row_says f r c l; sizes f; scales (); Exact.above (units (half f.high)) (Sphere.great ());
  let p = Bigint.( * ) (units (half f.high)) (Sphere.great ()) in
  if k <= r then begin row_says f k 0 l; twice_more k r p end else begin row_says f (k - 1) 0 l; twice_more r (k - 1) p end

(* The columns [from] up to and without [upto] of row [r] have their centres between the two sides of column [q]. *)
let[@def] span (g : grid) (t : cover) (q : int) (r : int) (from : int) (upto : int) =
  first_column t r (Centre.west g q) from && first_column t r (Centre.west g (q + 1)) upto
(* The same for the rows of the maps and row [p]. *)
let[@def] band (g : grid) (t : cover) (p : int) (from : int) (upto : int) =
  first_row t (Centre.north g p) from && first_row t (Centre.north g (p + 1)) upto

let (held @ total) (g : grid) (t : map) (p : int) (q : int) (top : int) (bottom : {b : int | band g t p top b})
    (r : {r : int | 0 <= r && r < t.raster.down}) (from : int) (upto : {u : int | span g t q r from u})
    (c : {c : int | 0 <= c && c < t.raster.across}) :
    {u : unit | holds g p q (spot t.frame r c) === (top <= r && r < bottom && from <= c && c < upto)} =
  let s = spot t.frame r c in
  span_def g t q r from upto; band_def g t p top bottom; holds_def g p q s; in_row_def g p s; in_column_def g q s;
  columns_from t r (Centre.west g q) from c; columns_from t r (Centre.west g (q + 1)) upto c;
  rows_from t (Centre.north g p) top r c; rows_from t (Centre.north g (p + 1)) bottom r c

let (held_row @ total) (g : grid) (t : map) (p : int) (q : int) (top : int) (bottom : {b : int | band g t p top b})
    (r : {r : int | 0 <= r && r < t.raster.down && (r < top || bottom <= r)}) (c : int) :
    {u : unit | holds g p q (spot t.frame r c) = false} =
  let s = spot t.frame r c in
  band_def g t p top bottom; holds_def g p q s; in_row_def g p s;
  rows_from t (Centre.north g p) top r c; rows_from t (Centre.north g (p + 1)) bottom r c

(* {1 Counting only what is held} *)

let rec (none_along @ total) (g : grid) (t : map) (p : int) (q : int) (k : int) (r : {r : int | 0 <= r && r < t.raster.down})
    (top : int) (bottom : {b : int | band g t p top b && (r < top || b <= r)}) (n : {n : int | 0 <= n && n <= t.raster.across}) :
    {u : unit | along g t p q k r n = 0} =
  along_def g t p q k r n; if n = 0 then () else begin
    none_along g t p q k r top bottom (n - 1); votes_def g t p q k r (n - 1); held_row g t p q top bottom r (n - 1) end
[@@decreases let n : int = n in n]

let rec (before @ total) (g : grid) (t : map) (p : int) (q : int) (k : int) (top : int) (bottom : {b : int | band g t p top b})
    (r : {r : int | 0 <= r && r < t.raster.down}) (from : int) (upto : {u : int | span g t q r from u})
    (n : {n : int | 0 <= n && n <= from && n <= t.raster.across}) : {u : unit | along g t p q k r n = 0} =
  along_def g t p q k r n; if n = 0 then () else begin
    before g t p q k top bottom r from upto (n - 1); votes_def g t p q k r (n - 1);
      held g t p q top bottom r from upto (n - 1) end
[@@decreases let n : int = n in n]

let rec (after @ total) (g : grid) (t : map) (p : int) (q : int) (k : int) (top : int) (bottom : {b : int | band g t p top b})
    (r : {r : int | 0 <= r && r < t.raster.down}) (from : int) (upto : {u : int | span g t q r from u && from <= u})
    (n : {n : int | upto <= n && n <= t.raster.across}) : {u : unit | along g t p q k r n = along g t p q k r upto} =
  span_def g t q r from upto; first_column_def t r (Centre.west g q) from;
  if n = upto then () else begin
    along_def g t p q k r n; after g t p q k top bottom r from upto (n - 1);
    votes_def g t p q k r (n - 1); held g t p q top bottom r from upto (n - 1) end
[@@decreases let n : int = n in let u : int = upto in n - u]

let rec (above_all @ total) (g : grid) (t : map) (p : int) (q : int) (k : int) (top : int) (bottom : {b : int | band g t p top b})
    (n : {n : int | 0 <= n && n <= top && n <= t.raster.down}) : {u : unit | down g t p q k n = 0} =
  down_def g t p q k n; fits_def t; if n = 0 then () else begin
    above_all g t p q k top bottom (n - 1); none_along g t p q k (n - 1) top bottom t.raster.across end
[@@decreases let n : int = n in n]

let rec (below_all @ total) (g : grid) (t : map) (p : int) (q : int) (k : int) (top : int) (bottom : {b : int | band g t p top b
  && top <= b})
    (n : {n : int | bottom <= n && n <= t.raster.down}) : {u : unit | down g t p q k n = down g t p q k bottom} =
  band_def g t p top bottom; first_row_def t (Centre.north g p) top; fits_def t;
  if n = bottom then () else begin
    down_def g t p q k n; below_all g t p q k top bottom (n - 1); none_along g t p q k (n - 1) top bottom t.raster.across end
[@@decreases let n : int = n in let b : int = bottom in n - b]

(* The two ends are in order. *)
let (span_grows @ total) (g : grid) (t : map) (q : {q : int | -2_000_000 <= q && q <= 2_000_000}) (r : {r : int | 0 <=
  r && r < t.raster.down}) (from : int)
    (upto : {u : int | span g t q r from u}) : {u : unit | from <= upto} =
  span_def g t q r from upto; first_column_def t r (Centre.west g q) from; first_column_def t r (Centre.west g (q + 1)) upto;
  Centre.west_def g q; Centre.west_def g (q + 1);
  let h : number = g.half_width in Exact.order (Bigint.of_int q) (Bigint.of_int (q + 1)) h;
  if from <= upto then () else begin columns_from t r (Centre.west g q) from upto end

let (band_grows @ total) (g : grid) (t : map) (p : {p : int | -2_000_000 <= p && p <= 2_000_000}) (from : int)
    (upto : {u : int | band g t p from u}) : {u : unit | from <= upto} =
  band_def g t p from upto; first_row_def t (Centre.north g p) from; first_row_def t (Centre.north g (p + 1)) upto;
  Centre.north_def g p; Centre.north_def g (p + 1);
  let h : number = g.half_height in Exact.order (Bigint.of_int p) (Bigint.of_int (p + 1)) h;
  if from <= upto then () else begin rows_from t (Centre.north g p) from upto 0 end

(* No count overflows. *)
let rec (along_range @ total) (g : grid) (t : cover) (p : int) (q : int) (k : int) (r : int) (n : {n : int | 0 <= n && n <=
  1_000_000}) :
    {u : unit | 0 <= along g t p q k r n && along g t p q k r n <= n} =
  along_def g t p q k r n; if n = 0 then () else along_range g t p q k r (n - 1)
[@@decreases let n : int = n in n]
let rec (down_range @ total) (g : grid) (t : {t : cover | 0 <= t.raster.across && t.raster.across <=
  1_000_000}) (p : int) (q : int) (k : int) (n : {n : int | 0 <= n && n <= 1_000_000}) :
    {u : unit | 0 <= down g t p q k n && down g t p q k n <= n * 1_000_000} =
  down_def g t p q k n; if n = 0 then () else begin down_range g t p q k (n - 1);
    along_range g t p q k (n - 1) t.raster.across end
[@@decreases let n : int = n in n]

(* {1 The number of figures} *)

let rec (times_small @ total) (k : {k : int | 1 <= k && k <= 10_000}) (n : {n : int | 0 <= n && n <= 10_000}) :
    {u : unit | 0 <= Indices_spec.times k n && Indices_spec.times k n <= 10_000 * n} =
  Indices_spec.times_def k n; if n = 0 then () else times_small k (n - 1)
[@@decreases let n : int = n in n]

(* The list has a number for each place from [k] up to and without [n]. *)
let[@def] rec reaches (l : int list) (k : int) (n : int) =
  match l with [] -> k = n | _ :: rest -> 0 <= k && k < n && reaches rest (k + 1) n

let rec (row_reaches @ total) (i : {i : input | Cells_spec.good_part i.images}) (w : what) (r : int)
    (c : {c : int | 0 <= c && c <= i.images.across}) (rest : int list) (k : {k : int | 0 <= k && k <= 150_000_000 + c})
    (n : {n : int | k + (i.images.across - c) <= n && reaches rest (k + (i.images.across - c)) n}) :
    {u : unit | reaches (row i w r c rest) k n} =
  Cells_spec.good_part_def i.images; row_def i w r c rest; reaches_def (row i w r c rest) k n;
  if c < i.images.across then row_reaches i w r (c + 1) rest (k + 1) n else ()
[@@decreases let c : int = c in i.images.across - c]

(* The figures of the rows from [r] on fill the places that begin with that of row [r]. *)
let rec (rows_reach @ total) (i : {i : input | Cells_spec.good_part i.images}) (w : what) (r : {r : int | 0 <= r && r <=
    i.images.down}) :
    {u : unit | reaches (rows i w r) (Indices_spec.times i.images.across r) (Cells_spec.size i.images)
      && Indices_spec.times i.images.across r <= Cells_spec.size i.images} =
  Cells_spec.good_part_def i.images; Cells_spec.size_def i.images; let n = i.images.across in
  rows_def i w r; times_small n r;
  if r = i.images.down then reaches_def (rows i w r) (Indices_spec.times n r) (Cells_spec.size i.images)
  else begin
    rows_reach i w (r + 1); Indices_spec.times_def n (r + 1);
    row_reaches i w r 0 (rows i w (r + 1)) (Indices_spec.times n r) (Cells_spec.size i.images)
  end
[@@decreases let r : int = r in i.images.down - r]
