(* What a join from files to figures needs of numbers and of maps on another grid: the numbers of the
   files as whole numbers of one unit, and the cell of a map under the centre of a pixel of another. *)
open Parts

(* {1 Numbers of the files} *)

(* m * 2^e, as a shapefile or a GeoTIFF holds it, or n / d, for a decimal number or a grid that is
   given in arc seconds. *)
type number = Binary of int * int | Fraction of int * int

module Exact = struct
  open Bigint
  let[@def] above (x : number) =
    match x with
    | Binary (m, e) -> if 0Z <= of_int e then of_int m * Outline_exact.power 2Z e else of_int m
    | Fraction (n, _) -> of_int n
  let[@def] below (x : number) =
    match x with
    | Binary (_, e) -> if 0Z <= of_int e then 1Z else Outline_exact.power 2Z (Stdlib.( ~- ) e)
    | Fraction (_, d) -> of_int d

  (* All places are whole numbers of one unit. A degree has 9 * 2^100 * 5^20 of them, so that a
     half of 1/3600 is whole too. *)
  let[@def] degree (u : unit) = 9Z * Outline_exact.degree ()

  let[@def] units (x : number) : Bigint.t = if 0Z < below x then above x * degree () / below x else 0Z

  (* The number is a whole number of units. Nothing is rounded: any other number is refused. *)
  let[@def] exact (x : number) =
    (match x with Binary (_, e) -> -300Z <= of_int e && of_int e <= 300Z | Fraction _ -> true)
    && 0Z < below x && units x * below x = above x * degree ()

  let[@def] half (v : Bigint.t) : Outline_spec.positive = if 0Z < v / 2Z then v / 2Z else 1Z
end
open Exact

(* {1 Grids and maps on them} *)

(* A grid: the west and the north side in degrees, and the width and height of a pixel. *)
type frame = { left : number; top : number; wide : number; high : number }

(* A part of a map on another grid: its first cell is in this row and column of the grid. It has
   [across] cells in each row. *)
type sheet = { frame : frame; row : int; col : int; across : int; cells : int iarray iarray }

let[@def] frame_exact (f : frame) =
  exact f.left && exact f.top && exact f.wide && exact f.high
  && Bigint.( < ) 0Z (units f.wide) && Bigint.( < ) 0Z (units f.high)

(* A pixel of the maps has a width and a height that can be halved. *)
let[@def] halves (f : frame) =
  Bigint.( = ) (Bigint.mul 2Z (half (units f.wide))) (units f.wide)
    && Bigint.( = ) (Bigint.mul 2Z (half (units f.high))) (units f.high)

(* The sizes for which [Regrid] finds the cells. *)
let[@def] sized (s : sheet) = 0 <= s.across && s.across <= 1_000_000_000_000 && Iarray.length s.cells <= 1_000_000_000_000

let[@def] grid_of (f : frame) : Outline_spec.grid =
  { west = units f.left; north = units f.top; half_width = half (units f.wide); half_height = half (units f.high) }

(* [Grid_spec] counts from the north with the latitude taken negative. *)
type layer = { rows : Grid_spec.axis; cols : Grid_spec.axis; cells : int iarray iarray }

let[@def] strip (origin : Bigint.t) (step : Bigint.t) (first : int) (size : int) : Grid_spec.axis =
  { origin = Bigint.add origin (Bigint.mul (Bigint.of_int first) step); step; size }

let[@def] layer_of (s : sheet) : layer =
  { rows = strip (Bigint.neg (units s.frame.top)) (units s.frame.high) s.row (Iarray.length s.cells);
    cols = strip (units s.frame.left) (units s.frame.wide) s.col s.across; cells = s.cells }

(* The pixel of a line of pixels that holds the point, -1 when none does. [twice] is two times the place. *)
let[@def] holder (a : Grid_spec.axis) (twice : Bigint.t) =
  if Bigint.( < ) 0Z a.step && Bigint.( <= ) (Bigint.mul 2Z a.origin) twice then
    match Bigint.to_int_opt (Bigint.div (Bigint.sub twice (Bigint.mul 2Z a.origin)) (Bigint.mul 2Z a.step)) with
    | Some j -> if j < a.size then j else -1
    | None -> -1
  else -1

(* The cell of another map that holds the centre of the pixel, -1 when none does. *)
let[@def] under (l : layer) (g : Outline_spec.grid) (r : int) (c : int) =
  Regrid.cell (-1) l.cells (holder l.rows (Bigint.mul (-2Z) (Outline_spec.centre_y g r)))
    (holder l.cols (Bigint.mul 2Z (Outline_spec.centre_x g c)))

(* {1 Laws of numbers} *)

module Number = struct
  open Bigint
  let (one @ total) (v : Bigint.t) (w : Bigint.t) (b : {b : Bigint.t | 0Z < b && v * b = w * b}) : {u : unit | v = w} =
    let share (v : Bigint.t) (w : Bigint.t) (b : Bigint.t) : {u : unit | (v - w) * b = v * b - w * b} = () in
    share v w b; Outline_laws.signs (v - w) b; Outline_laws.signs (w - v) b; share w v b

  (* A number that is taken is [above] / [below] degrees and so many units, and no other number of
     units is as much. *)
  let (units_are @ total) (x : {x : number | Exact.exact x}) (v : Bigint.t) :
      {u : unit | (v * Exact.below x = Exact.above x * Exact.degree ()) === (v = Exact.units x)} =
    Exact.exact_def x; if v * Exact.below x = Exact.above x * Exact.degree () then one v (Exact.units x) (Exact.below x) else ()

  let (floor @ total) (n : Bigint.t) (d : {d : Bigint.t | 0Z < d}) : {u : unit | d * (n / d) <= n && n < d * (n / d) + d} = ()
  let (quotient @ total) (v : Bigint.t) (b : {b : Bigint.t | 0Z < b}) : {u : unit | v * b / b = v} =
    let n = v * b in let q = n / b in
    floor n b;
    let below (v : Bigint.t) (q : Bigint.t) (b : {b : Bigint.t | 0Z < b && b * q <= v * b}) : {u : unit | q <= v} =
      let share (v : Bigint.t) (q : Bigint.t) (b : Bigint.t) : {u : unit | (v - q) * b = v * b - b * q} = () in
      share v q b; Outline_laws.signs (v - q) b in
    let above (v : Bigint.t) (q : Bigint.t) (b : {b : Bigint.t | 0Z < b && v * b < b * q + b}) : {u : unit | v <= q} =
      let share (v : Bigint.t) (q : Bigint.t) (b : Bigint.t) : {u : unit | (q + 1Z - v) * b = b * q + b - v * b} = () in
      share v q b; Outline_laws.signs (q + 1Z - v) b in
    below v q b; above v q b

  (* So a number that is a whole number of units is taken. *)
  let (is_taken @ total) (x : {x : number | 0Z < Exact.below x && (match x with Binary (_, e) -> -300Z <= of_int e
    && of_int e <= 300Z | Fraction _ -> true)})
      (v : {v : Bigint.t | v * Exact.below x = Exact.above x * Exact.degree ()}) : {u : unit | Exact.exact x} =
    Exact.exact_def x; Exact.units_def x; quotient v (Exact.below x)

  (* That is every binary number with an exponent from -100 to 300: all that a file has for a place
     of a thousandth of a degree or more. *)
  let (binary_taken @ total) (m : int) (e : {e : int | -100Z <= of_int e && of_int e <= 300Z}) :
    {u : unit | Exact.exact (Binary (m, e))} =
    let x = Binary (m, e) in
    Exact.below_def x; Exact.above_def x; Exact.degree_def (); Outline_exact.degree_def ();
    let rec positive (k : Outline_exact.exponent) : {u : unit | Outline_exact.power 2Z k > 0Z} =
      Outline_exact.power_def 2Z k; if Stdlib.( < ) 0 k then positive (Stdlib.( - ) k 1) else ()
    [@@decreases let k : int = k in k] in
    if 0Z <= of_int e then is_taken x (Exact.above x * Exact.degree ())
    else begin
      let j : Outline_exact.exponent = Stdlib.( ~- ) e in let k : Outline_exact.exponent = Stdlib.( - ) 100 j in
      let p = Outline_exact.power 2Z k in let q = Outline_exact.power 2Z j in let f = Outline_exact.power 5Z 20 in
      positive j; Outline_exact.powers 2Z k j;
      let regroup (m : Bigint.t) (p : Bigint.t) (q : Bigint.t) (f : Bigint.t) :
          {u : unit | (m * p * (9Z * f)) * q = m * (9Z * ((p * q) * f))} = () in
      regroup (of_int m) p q f; is_taken x (of_int m * p * (9Z * f))
    end
end

(* {1 The cell under a centre} *)

module Cell = struct
  open Bigint
  let (spread @ total) (o : Bigint.t) (q : Bigint.t) (d : Bigint.t) :
      {u : unit | 2Z * o + 2Z * q * d = 2Z * o + (2Z * d) * q && (q + 1Z) * d = q * d + d} = ()
end

type line = {a : Grid_laws.grid_axis | a.size <= 1_000_000_000_000}

(* The holder is the pixel of [Grid_spec] in which the point is. A point on the line between two
   pixels is in the eastern or southern one. *)
let (holder_is @ total) (a : line) (p : Bigint.t) :
    {u : unit | if holder a p = -1 then Grid_spec.outside First a p
      else 0 <= holder a p && holder a p < a.size && Grid_spec.inside First a (holder a p) p} =
  Grid_spec.good_def a; holder_def a p; Grid_spec.outside_def First a p;
  let twice : {d : Bigint.t | Bigint.( < ) 0Z d} = Bigint.mul 2Z a.step in
  let n = Bigint.sub p (Bigint.mul 2Z a.origin) in let q = Bigint.div n twice in
  Number.floor n twice; Cell.spread a.origin q a.step;
  Grid_spec.reached_def First a 0 p; Grid_spec.reached_def First a a.size p;
  Grid_spec.Twice.start_def a 0; Grid_spec.Twice.start_def a a.size;
  let size = Bigint.of_int a.size in
  if Bigint.( < ) q 0Z then Grid_laws.Exact.later a (Bigint.add q 1Z) 0Z
  else if Bigint.( <= ) size q then Grid_laws.Exact.later a size q else ();
  match Bigint.to_int_opt q with
  | None -> ()
  | Some j ->
    if 0 <= j && j < a.size then begin
      Grid_spec.inside_def First a j p; Grid_spec.reached_def First a j p; Grid_spec.reached_def First a (j + 1) p;
      Grid_spec.Twice.start_def a j; Grid_laws.Exact.next a j
    end else ()

(* And there is only one. *)
let (one_holder @ total) (a : line) (t : Grid_spec.axis) (i : int) (j : {j : int | Grid_spec.under First a t i j}) :
    {u : unit | j = holder a (Grid_spec.Twice.centre t i)} =
  let p = Grid_spec.Twice.centre t i in
  holder_is a p; Grid_spec.under_def First a t i j;
  let k = holder a p in
  if j = -1 then (if k = -1 then () else Grid_laws.not_both First a p k)
  else if k = -1 then Grid_laws.not_both First a p j else Grid_laws.unique First a p j k

(* {1 The cell in degrees}  Without [Grid_spec]: the west side of a column and the north side of a row. *)

module Side = struct
  open Bigint
  let[@def] west (s : sheet) (k : int) = Exact.units s.frame.left + (of_int s.col + of_int k) * Exact.units s.frame.wide
  let[@def] north (s : sheet) (k : int) = Exact.units s.frame.top - (of_int s.row + of_int k) * Exact.units s.frame.high

  (* The place where a line begins that counts from cell [first] of its grid. *)
  let (start @ total) (origin : Bigint.t) (step : Bigint.t) (first : int) (size : int) (k : int) :
      {u : unit | Grid_spec.Twice.start (strip origin step first size) k = 2Z * (origin + (of_int first + of_int k) * step)} =
    strip_def origin step first size; Grid_spec.Twice.start_def (strip origin step first size) k;
    let share (o : Bigint.t) (f : Bigint.t) (k : Bigint.t) (w : Bigint.t) :
      {u : unit | 2Z * (o + f * w) + 2Z * k * w = 2Z * (o + (f + k) * w)} = () in
    share origin (of_int first) (of_int k) step
end

(* The pixel takes the cell that its centre is in, or on the west or north side of, and it takes
   none when the centre is beyond the cells that are given. *)
let (cell_under @ total) (s : {s : sheet | frame_exact s.frame && sized s}) (g : Outline_spec.grid) (r : int) (c : int) :
    {o : int * int | let (i, k) = o in let x = Outline_spec.centre_x g c in let y = Outline_spec.centre_y g r in
      let down = Iarray.length s.cells in
      under (layer_of s) g r c = Regrid.cell (-1) s.cells i k
      && (if i = -1 then Bigint.( < ) (Side.north s 0) y || Bigint.( <= ) y (Side.north s down)
          else 0 <= i && i < down && Bigint.( <= ) y (Side.north s i) && Bigint.( < ) (Side.north s (i + 1)) y)
      && (if k = -1 then Bigint.( < ) x (Side.west s 0) || Bigint.( <= ) (Side.west s s.across) x
          else 0 <= k && k < s.across && Bigint.( <= ) (Side.west s k) x && Bigint.( < ) x (Side.west s (k + 1)))} =
  let l = layer_of s in let x = Outline_spec.centre_x g c in let y = Outline_spec.centre_y g r in
  let top = Bigint.neg (Exact.units s.frame.top) in let high = Exact.units s.frame.high in
  let left = Exact.units s.frame.left in let wide = Exact.units s.frame.wide in let down = Iarray.length s.cells in
  frame_exact_def s.frame; sized_def s; layer_of_def s; under_def l g r c;
  strip_def top high s.row down; strip_def left wide s.col s.across; Grid_spec.good_def l.rows; Grid_spec.good_def l.cols;
  let p = Bigint.mul (-2Z) y in let q = Bigint.mul 2Z x in
  holder_is l.rows p; holder_is l.cols q;
  let i = holder l.rows p in let k = holder l.cols q in
  let row (k : int) : {u : unit | Grid_spec.reached First l.rows k p = Bigint.( <= ) y (Side.north s k)} =
    Grid_spec.reached_def First l.rows k p; Side.start top high s.row down k; Side.north_def s k in
  let col (k : int) : {u : unit | Grid_spec.reached First l.cols k q = Bigint.( <= ) (Side.west s k) x} =
    Grid_spec.reached_def First l.cols k q; Side.start left wide s.col s.across k; Side.west_def s k in
  row 0; row down; row i; row (i + 1); col 0; col s.across; col k; col (k + 1);
  Grid_spec.outside_def First l.rows p; Grid_spec.outside_def First l.cols q;
  Grid_spec.inside_def First l.rows i p; Grid_spec.inside_def First l.cols k q;
  (i, k)
