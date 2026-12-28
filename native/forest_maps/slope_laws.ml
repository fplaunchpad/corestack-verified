(* Program C a second time, on the numbers of the file as [Bytes_laws.Says] reads them. *)
open Bytes_spec
open Bytes_laws
open Slope_spec
open Slope

(* {1 The numbers} *)

(* The rows and columns, as the file has them. *)
let[@def] side (b : bytes) (k : int) = match Bigint.to_int_opt (Says.first b k) with Some n -> n | None -> 0
(* The length from a pixel of row [r] to the next one in the row ([down] is false), or in the column. *)
let[@def] step_of (b : bytes) (down : bool) (r : int) : Bigint.t = Says.first b (if down then 6 + side b 0 + r else 6 + r)
(* The byte where the height of the pixel at row [r] and column [c] begins, and the height. [None] is one that is missing or beyond the map. *)
let[@def] byte_of (b : bytes) (r : int) (c : int) : Bigint.t =
  Bigint.( + ) (Bigint.( + ) 48Z (Bigint.( * ) 16Z (Says.first b 0))) (Bigint.( * ) 4Z (Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) (Says.first b 1)) (Bigint.of_int c)))
let[@def] height_at (b : bytes) (r : int) (c : int) : int option =
  if r < 0 || c < 0 || r >= side b 0 || c >= side b 1 then None
  else match Bigint.to_int_opt (byte_of b r c) with None -> None | Some i -> let v = Says.word b i in if v = -1_000_000 then None else Some v

type laid = {b : bytes | 48 <= Iarray.length b && 1 <= rows b && rows b <= 40_000 && 1 <= cols b && cols b <= 40_000 && 48 + 16 * rows b <= Iarray.length b}
let (head_is @ total) (b : {b : bytes | 48 <= Iarray.length b}) (k : {k : int | 0 <= k && k <= 5}) : {u : unit | Bigint.of_int (number b k) = held (Says.first b k)} = number_def b k; Bytes_laws.first_is b k
let (sides_told @ total) (b : laid) : {u : unit | Says.first b 0 = Bigint.of_int (rows b) && Says.first b 1 = Bigint.of_int (cols b) && side b 0 = rows b && side b 1 = cols b} =
  head_is b 0; head_is b 1; rows_def b; cols_def b; side_def b 0; side_def b 1; held_def (Says.first b 0); held_def (Says.first b 1)
let (size_is @ total) (b : laid) (r : {r : int | 0 <= r && r < rows b}) : {u : unit | Bigint.of_int (east b r) = held (step_of b false r) && Bigint.of_int (south b r) = held (step_of b true r)} =
  sides_told b; east_def b r; south_def b r; step_of_def b false r; step_of_def b true r; number_def b (6 + r); number_def b (6 + rows b + r); Bytes_laws.first_is b (6 + r); Bytes_laws.first_is b (6 + rows b + r)
let[@def] full (b : bytes) = Iarray.length b = 48 + 16 * rows b + 4 * pixels b
let (height_is @ total) (b : {b : laid | full b}) (r : int) (c : int) : {u : unit | there b r c = (match height_at b r c with Some v -> v | None -> missing) && (match height_at b r c with Some v -> v <> missing | None -> true)
    && (not (0 <= r && r < rows b && 0 <= c && c < cols b) || (let p = spot (cols b) r c in 0 <= p && p < pixels b && height b p = there b r c && Bigint.( <= ) 0Z (byte_of b r c)
      && (match Bigint.to_int_opt (byte_of b r c) with Some i -> height b p = Says.word b i | None -> false)))} =
  sides_told b; there_def b r c; height_at_def b r c;
  if 0 <= r && r < rows b && 0 <= c && c < cols b then begin
    full_def b; pixels_def b; let w = cols b in spot_is w r c; spot_is w (rows b) 0; Place.inside (Bigint.of_int r) (Bigint.of_int (rows b)) (Bigint.of_int w);
    let p = spot w r c in height_def b p; byte_of_def b r c; word_is b (48 + 16 * rows b + 4 * p) end
  else ()

(* {1 The slope} *)

(* The heights of three pixels in a line: the first and the last that are there, and the number of steps between them. *)
type stretch = { from_ : int; to_ : int; steps : Bigint.t }
let[@def] stretch (before : int option) (own : int) (after : int option) : stretch =
  let count (h : int option) = match h with Some _ -> 1Z | None -> 0Z in
  { from_ = (match before with Some h -> h | None -> own); to_ = (match after with Some h -> h | None -> own); steps = Bigint.add (count before) (count after) }
(* How far it rises in mm, and how long it is in mm. *)
let[@def] rises (s : stretch) : Bigint.t = Bigint.mul 10Z (Bigint.sub (Bigint.of_int s.to_) (Bigint.of_int s.from_))
let[@def] runs (s : stretch) (size : Bigint.t) : Bigint.t = Bigint.mul s.steps size
let[@def] twice (v : Bigint.t) : Bigint.t = Bigint.mul v v

(* The square of the slope of a pixel is [n] / [d], a sum of (rise / run)^2 for its row and its column. *)
type steepness = { n : Bigint.t; d : Bigint.t }
let[@def] steepness (b : bytes) (r : int) (c : int) : steepness option =
  match height_at b r c with
  | None -> None
  | Some own ->
    let x = stretch (height_at b r (c - 1)) own (height_at b r (c + 1)) in let y = stretch (height_at b (r - 1) c) own (height_at b (r + 1) c) in
    if Bigint.equal x.steps 0Z || Bigint.equal y.steps 0Z then None
    else begin
      let east = runs x (step_of b false r) in let south = runs y (step_of b true r) in
      Some { n = Bigint.add (twice (Bigint.mul (rises x) south)) (twice (Bigint.mul (rises y) east)); d = twice (Bigint.mul east south) } end

(* What is right for a pixel, in the words of Bounds_spec, of which lean/Bounds.lean says what they are in exact angles. *)
let[@def] slope_told (b : bytes) (r : int) (c : int) (s : int) (sure : bool) =
  match steepness b r c with
  | None -> s = -1_000_000 && sure
  | Some q -> let v = Bigint.of_int s in Bounds_spec.slope_fits q.n q.d && Bounds_spec.slope_is v q.n q.d && sure = Bounds_spec.slope_sure v q.n q.d

(* The numbers of a pixel with four neighbours: heights in cm, so ten times as many mm, over twice the length of a step in mm. *)
let (steepness_told @ total) (b : bytes) (r : int) (c : int) :
    {u : unit | match height_at b r c, height_at b r (c - 1), height_at b r (c + 1), height_at b (r - 1) c, height_at b (r + 1) c with
      | Some _, Some west, Some east, Some north, Some south ->
        let a = Bigint.( * ) 10Z (Bigint.sub (Bigint.of_int east) (Bigint.of_int west)) in let e = Bigint.( * ) 2Z (step_of b false r) in
        let g = Bigint.( * ) 10Z (Bigint.sub (Bigint.of_int south) (Bigint.of_int north)) in let f = Bigint.( * ) 2Z (step_of b true r) in
        steepness b r c === Some { n = Bigint.( + ) (twice (Bigint.( * ) a f)) (twice (Bigint.( * ) g e)); d = twice (Bigint.( * ) e f) }
      | _ -> true} =
  steepness_def b r c; match height_at b r c with None -> () | Some own ->
    let x = stretch (height_at b r (c - 1)) own (height_at b r (c + 1)) in let y = stretch (height_at b (r - 1) c) own (height_at b (r + 1) c) in
    stretch_def (height_at b r (c - 1)) own (height_at b r (c + 1)); stretch_def (height_at b (r - 1) c) own (height_at b (r + 1) c);
    rises_def x; rises_def y; runs_def x (step_of b false r); runs_def y (step_of b true r)

let (slope_range @ total) (b : bytes) (r : int) (c : int) (s : int) (sure : {e : bool | slope_told b r c s e}) : {u : unit | s = -1_000_000 || (0 <= s && s <= 89_999)} =
  slope_told_def b r c s sure; match steepness b r c with None -> () | Some q -> Bounds_spec.slope_is_def (Bigint.of_int s) q.n q.d

let rec (each_size @ total) (b : bytes) (k : int) (n : {n : int | sizes_right b k n}) (i : {i : int | 0 <= i && i < n}) : {u : unit | 1_000 <= number b (k + i) && number b (k + i) <= 1_000_000} =
  sizes_right_def b k n; if i = n - 1 then () else each_size b k (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (each_height @ total) (b : bytes) (n : {n : int | heights_right b n}) (i : {i : int | 0 <= i && i < n}) : {u : unit | height_right (height b i)} =
  heights_right_def b n; if i = n - 1 then () else each_height b (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]

let (accepted_laid @ total) (b : accepted) : {u : unit | 48 <= Iarray.length b && 48 + 16 * rows b <= Iarray.length b && full b && 1 <= rows b && rows b <= 40_000 && 1 <= cols b && cols b <= 40_000} =
  accepted b; full_def b; pixels_def b; spot_is (cols b) (rows b) 0

module Gentle = struct
  open Bigint
  let (positive @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z < a * b} = ()
  let (square @ total) (a : t) : {u : unit | 0Z <= a * a} = ()
  (* It rises by at most 11,000 times its length. *)
  let[@def] gentle (a : t) (e : t) = a <= 11_000Z * e && - (11_000Z * e) <= a
  let (gentle_square @ total) (a : t) (e : {e : t | 0Z < e && gentle a e}) (f : {f : t | 0Z < f}) : {u : unit | (a * f) * (a * f) <= 121_000_000Z * ((e * f) * (e * f))} =
    gentle_def a e; let m = ghost_ (11_000Z * e) in
    let _ : {u : unit | 0Z <= (m - a) * (m + a)} = () in let _ : {u : unit | (m - a) * (m + a) = m * m - a * a} = () in let _ : {u : unit | m * m = 121_000_000Z * (e * e)} = () in
    let d = ghost_ (121_000_000Z * (e * e) - a * a) in let g = ghost_ (f * f) in let _ : {u : unit | 0Z < g && 0Z <= d} = () in let _ : {u : unit | 0Z <= d * g} = () in
    let _ : {u : unit | (a * f) * (a * f) = (a * a) * g && (e * f) * (e * f) = (e * e) * g} = () in let _ : {u : unit | d * g = 121_000_000Z * ((e * e) * g) - (a * a) * g} = () in ()
  let (other_way @ total) (e : t) (f : t) : {u : unit | (f * e) * (f * e) = (e * f) * (e * f)} = ()
  let (square_of @ total) (a : t) (b : t) : {u : unit | (a * b) * (a * b) = (a * a) * (b * b)} = ()
end

let[@def] or_missing (h : int option) = match h with Some v -> v | None -> missing
let[@def] fine (h : int option) = match h with Some v -> v <> missing && height_right v | None -> true
let (gradient_is @ total) (before : {h : int option | fine h}) (own : {v : int | v <> missing && height_right v}) (after : {h : int option | fine h}) (size : {v : int | 1_000 <= v && v <= 1_000_000}) :
    {u : unit | let g = gradient (or_missing before) own (or_missing after) size in let s = stretch before own after in
      (g.over = 0) = (s.steps = 0Z) && 0 <= g.over && (g.over = 0 || (Bigint.of_int g.up = rises s && Bigint.of_int g.over = runs s (Bigint.of_int size) && Bigint.( < ) 0Z (runs s (Bigint.of_int size))
        && Gentle.gentle (rises s) (runs s (Bigint.of_int size))))} =
  or_missing_def before; or_missing_def after; fine_def before; fine_def after;
  gradient_def (or_missing before) own (or_missing after) size; let s = stretch before own after in stretch_def before own after; rises_def s; runs_def s (Bigint.of_int size);
  Gentle.gentle_def (rises s) (runs s (Bigint.of_int size)); height_right_def own; let z = ghost_ (Bigint.of_int size) in
  match before, after with
  | Some v, Some w -> height_right_def v; height_right_def w; let _ : {u : unit | s.steps = 2Z && Bigint.mul s.steps z = Bigint.mul 2Z z} = () in ()
  | Some v, None -> height_right_def v; let _ : {u : unit | s.steps = 1Z && Bigint.mul s.steps z = z} = () in ()
  | None, Some w -> height_right_def w; let _ : {u : unit | s.steps = 1Z && Bigint.mul s.steps z = z} = () in ()
  | None, None -> let _ : {u : unit | s.steps = 0Z && Bigint.mul s.steps z = 0Z} = () in ()

(* The sum of (a / e)^2 and (g / f)^2, as the code has it and as [steepness] has it. *)
let (two_squares @ total) (a : Bigint.t) (e : {e : Bigint.t | Bigint.( < ) 0Z e && Gentle.gentle a e}) (g : Bigint.t) (f : {f : Bigint.t | Bigint.( < ) 0Z f && Gentle.gentle g f}) :
    {u : unit | let n = Bigint.add (twice (Bigint.mul a f)) (twice (Bigint.mul g e)) in let d = twice (Bigint.mul e f) in
      n = Bigint.( + ) (Bigint.( * ) (Bigint.( * ) a a) (Bigint.( * ) f f)) (Bigint.( * ) (Bigint.( * ) g g) (Bigint.( * ) e e)) && d = Bigint.( * ) (Bigint.( * ) e e) (Bigint.( * ) f f)
      && Bigint.( < ) 0Z d && Bigint.( <= ) 0Z n && Bigint.( <= ) n (Bigint.( * ) 300_000_000Z d)} =
  twice_def (Bigint.mul a f); twice_def (Bigint.mul g e); twice_def (Bigint.mul e f);
  Gentle.gentle_square a e f; Gentle.gentle_square g f e; Gentle.other_way e f; Gentle.positive e f; Gentle.positive (Bigint.mul e f) (Bigint.mul e f);
  Gentle.square (Bigint.mul a f); Gentle.square (Bigint.mul g e); Gentle.square_of a f; Gentle.square_of g e; Gentle.square_of e f

let (result_is @ total) (b : accepted) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) (v : {v : slope | is_result b r c v}) : {u : unit | slope_told b r c v.s v.sure} =
  accepted b; accepted_laid b; is_result_def b r c v; slope_told_def b r c v.s v.sure; steepness_def b r c;
  let known (y : int) (x : int) : {u : unit | fine (height_at b y x) && or_missing (height_at b y x) = there b y x} =
    fine_def (height_at b y x); or_missing_def (height_at b y x); height_is b y x; there_def b y x; if 0 <= y && y < rows b && 0 <= x && x < cols b then each_height b (pixels b) (spot (cols b) y x) else height_at_def b y x; sides_told b in
  fine_def (height_at b r c); or_missing_def (height_at b r c); known r c; known r (c - 1); known r (c + 1); known (r - 1) c; known (r + 1) c;
  height_is b r c; height_is b r (c - 1); height_is b r (c + 1); height_is b (r - 1) c; height_is b (r + 1) c;
  each_size b 6 (rows b) r; each_size b (6 + rows b) (rows b) r; east_def b r; south_def b r; size_is b r; held_def (step_of b false r); held_def (step_of b true r);
  match height_at b r c with
  | None -> ()
  | Some own ->
    let west = height_at b r (c - 1) in let east_ = height_at b r (c + 1) in let up = height_at b (r - 1) c in let down = height_at b (r + 1) c in
    gradient_is west own east_ (east b r); gradient_is up own down (south b r);
    let x = stretch west own east_ in let y = stretch up own down in
    if Bigint.equal x.steps 0Z || Bigint.equal y.steps 0Z then ()
    else begin
      let gx = gradient (there b r (c - 1)) own (there b r (c + 1)) (east b r) in let gy = gradient (there b (r - 1) c) own (there b (r + 1) c) (south b r) in
      let q = sum gx gy in sum_def gx gy; is_slope_def q v;
      let e = runs x (step_of b false r) in let f = runs y (step_of b true r) in let a = rises x in let g = rises y in
      two_squares a e g f;
      up_to_def (v.s - 1) q; up_to_def v.s q; not_to_def v.s q; let s = Bigint.of_int v.s in
      Bounds_spec.slope_fits_def q.above q.below; Bounds_spec.slope_is_def s q.above q.below; Bounds_spec.slope_sure_def s q.above q.below end
