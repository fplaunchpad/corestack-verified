(* Arguments that do not seem to belong together.

   The rule takes them as given and refuses nothing for them, so the results stay as they are.
   Each doubt is a fact about the input that the caller can look into. *)
open Values
open Spec
open Products

(* Row [y] of 30 m is as large as its nine pixels of 10 m. Each of the four areas is rounded to
   1 cm2, so they can be 5 cm2 apart. *)
let[@def] one_area (small : int iarray) (y : int) (a : int) =
  let nine : int = 3 * (item small (3 * y) + item small (3 * y + 1) + item small (3 * y + 2)) in
  a - nine <= 5 && nine - a <= 5

let[@def] same_areas (i : input) = Fill.every (one_area i.small_areas) i.areas 0 (Iarray.length i.areas)

let[@def] same_number (b : int iarray) (k : int) (v : int) = item b k = v
let[@def] same_numbers (a : int iarray) (b : int iarray) =
  Iarray.length a = Iarray.length b && Fill.every (same_number b) a 0 (Iarray.length a)

(* The weights inside the themes are those of the default profile. *)
let[@def] same_inside (a : weights) (b : weights) =
  same_numbers a.climate b.climate && same_numbers a.topsoil b.topsoil && same_numbers a.subsoil b.subsoil
  && same_numbers a.rooting b.rooting && same_numbers a.soil b.soil && same_numbers a.topography b.topography
  && same_numbers a.ecology b.ecology && same_numbers a.distances b.distances

(* How many pixels it is to the nearest place that is not on a map of [w] by [h]. *)
let[@def] to_edge (w : int) (h : int) (x : int) (y : int) =
  Spec.least (Spec.least (x + 1) (w - x)) (Spec.least (y + 1) (h - y))

(* A pixel of the area is 240 m or more from every place that is not on the map, for pixels of
   30 m and for those of 10 m, of [a] and [b] cm2. *)
let[@def] deep_pixel (w : int) (h : int) (a : int) (b : int) (y : int) (x : int) (v : int) =
  let m : int = to_edge w h x y in
  v <> 1 || (not (Exact.nearer (m * m) a 240) && not (Exact.nearer ((3 * m - 1) * (3 * m - 1)) b 240))

let[@def] deep_row (i : input) (y : int) (r : int iarray) =
  Fill.every (deep_pixel (width i) (height i) (item i.areas y) (item i.small_areas (3 * y + 1)) y) r 0 (Iarray.length r)

let[@def] reaches_far (i : input) = Fill.every (deep_row i) i.inside 0 (Iarray.length i.inside)

(* {1 Laws} *)

let (longer @ total) (m : place) (d : {d : step | m <= d || d <= 0 - m}) (e : step) :
    {u : unit | 0 <= m * m && m * m <= d * d + e * e && d * d + e * e <= 2_000_000_000_000} =
  exact m; exact d; exact e

module More = struct
  open Bigint
  let (areas @ total) (n : t) (m : {m : t | n <= m}) (a : {a : t | of_int 0 <= a}) : {u : unit | n * a <= m * a} = ()
end

let (farther @ total) (n : {n : int | 0 <= n && n <= 2_000_000_000_000}) (m : {m : int | n <= m && m <= 2_000_000_000_000}) (a : {a : int | 0 <= a}) (c : int) :
    {u : unit | Exact.nearer n a c || not (Exact.nearer m a c)} =
  Exact.nearer_def n a c; Exact.nearer_def m a c; More.areas (Bigint.of_int n) (Bigint.of_int m) (Bigint.of_int a)

(* A pixel of the area in a map that reaches far. *)
let (deep @ total) (i : {i : input | acceptable i && reaches_far i}) (y : {y : int | 0 <= y && y < height i})
    (x : {x : int | 0 <= x && x < width i && cell i.inside x y = 1}) :
    {u : unit | deep_pixel (width i) (height i) (item i.areas y) (item i.small_areas (3 * y + 1)) y x 1
      && 0 <= item i.areas y && 0 <= item i.small_areas (3 * y + 1) && width i <= 333_333 && height i <= 333_333
      && to_edge (width i) (height i) x y = (let m = if width i - x < x + 1 then width i - x else x + 1 in
        let n = if height i - y < y + 1 then height i - y else y + 1 in if n < m then n else m)} =
  let w = width i in let h = height i in
  let a = item i.areas y in let b = item i.small_areas (3 * y + 1) in
  acceptable_def i; height_def i; to_edge_def w h x y;
  yes_no_ok_def i.inside w h; map_ok_def i.inside w h 0 1 0; Faults.rows_at i.inside w 0 1 0 y 0; Vox_iarray.at_get i.inside y;
  Spec.least_def (x + 1) (w - x); Spec.least_def (y + 1) (h - y); Spec.least_def (Spec.least (x + 1) (w - x)) (Spec.least (y + 1) (h - y));
  let row = Iarray.Refined.get i.inside y in
  cell_def i.inside x y; item_def row x;
  reaches_far_def i; Fill.every_at (deep_row i) i.inside y 0 h;
  deep_row_def i y row; Fill.every_at (deep_pixel w h a b y) row x 0 w;
  Faults.area_right i.areas h y; Faults.bad_area_def i.areas y; Vox_iarray.at_get i.areas y; item_def i.areas y;
  Faults.area_right i.small_areas (3 * h) (3 * y + 1); Faults.bad_area_def i.small_areas (3 * y + 1);
  Vox_iarray.at_get i.small_areas (3 * y + 1); item_def i.small_areas (3 * y + 1)

(* When the map reaches far, a road or a line that is not on it is at least 240 m from every
   pixel of the area, so with the default tables it would get their last label. *)
let (beyond @ total) (i : {i : input | acceptable i && reaches_far i}) (y : {y : int | 0 <= y && y < height i})
    (x : {x : int | 0 <= x && x < width i && cell i.inside x y = 1})
    (p : {p : int | -600_000 <= p && p <= 600_000}) (q : {q : int | -600_000 <= q && q <= 600_000
      && not (0 <= p && p < width i && 0 <= q && q < height i)}) :
    {u : unit | not (Exact.nearer ((p - x) * (p - x) + (q - y) * (q - y)) (item i.areas y) 240)} =
  let w = width i in let h = height i in
  let a = item i.areas y in
  let m = to_edge w h x y in
  deep i y x; deep_pixel_def w h a (item i.small_areas (3 * y + 1)) y x 1;
  let d = p - x in let e = q - y in
  (if m <= d || d <= 0 - m then longer m d e else longer m e d);
  farther (m * m) (d * d + e * e) a 240

(* The same for houses, from the middle one of the nine pixels of 10 m. *)
let (beyond_small @ total) (i : {i : input | acceptable i && reaches_far i}) (y : {y : int | 0 <= y && y < height i})
    (x : {x : int | 0 <= x && x < width i && cell i.inside x y = 1})
    (p : {p : int | -1_000_000 <= p - (3 * x + 1) && p - (3 * x + 1) <= 1_000_000 && -2_000_000 <= p && p <= 2_000_000})
    (q : {q : int | -1_000_000 <= q - (3 * y + 1) && q - (3 * y + 1) <= 1_000_000 && -2_000_000 <= q && q <= 2_000_000
      && not (0 <= p && p < 3 * width i && 0 <= q && q < 3 * height i)}) :
    {u : unit | not (Exact.nearer ((p - (3 * x + 1)) * (p - (3 * x + 1)) + (q - (3 * y + 1)) * (q - (3 * y + 1)))
      (item i.small_areas (3 * y + 1)) 240)} =
  let w = width i in let h = height i in
  let b = item i.small_areas (3 * y + 1) in
  let m = to_edge w h x y in
  deep i y x; deep_pixel_def w h (item i.areas y) b y x 1;
  let d = p - (3 * x + 1) in let e = q - (3 * y + 1) in let k = 3 * m - 1 in
  (if k <= d || d <= 0 - k then longer k d e else longer k e d);
  farther (k * k) (d * d + e * e) b 240

(* {2 Each doubt has a reason, and without a reason there is none} *)

(* A place where [ok] fails. *)
let rec (place @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (a : 'a iarray) @ immutable total ->
    (k : {k : int | 0 <= k && k <= Iarray.length a && not (Fill.every ok a k (Iarray.length a))}) ->
    {i : int | k <= i && i < Iarray.length a && (match Vox_iarray.at a i with Some v -> not (ok i v) | None -> false)} =
  fun ok a k ->
  Fill.every_def ok a k (Iarray.length a);
  if k = Iarray.length a then k
  else begin
    Vox_iarray.at_get a k;
    if ok k (Iarray.Refined.get a k) then place ok a (k + 1) else k
  end
[@@decreases let k : int = k in let n : int = Iarray.length a in if k < n then n - k else 0]

(* How much larger row [y] of 30 m is than its nine pixels of 10 m. *)
let[@def] excess (i : input) (y : int) =
  let up : int = 3 * y in
  item i.areas y - (item i.small_areas up + item i.small_areas (up + 1) + item i.small_areas (up + 2)) * 3

let (areas_agree @ total) (i : {i : input | same_areas i}) (y : {y : int | 0 <= y && y < Iarray.length i.areas}) :
    {u : unit | excess i y <= 5 && 0 - excess i y <= 5} =
  same_areas_def i; Fill.every_at (one_area i.small_areas) i.areas y 0 (Iarray.length i.areas);
  one_area_def i.small_areas y (Iarray.Refined.get i.areas y); item_def i.areas y; excess_def i y

let (areas_differ @ total) (i : {i : input | not (same_areas i)}) :
    {y : int | 0 <= y && y < Iarray.length i.areas && (5 < excess i y || 5 < 0 - excess i y)} =
  same_areas_def i;
  let y = place (one_area i.small_areas) i.areas 0 in
  Vox_iarray.at_get i.areas y; one_area_def i.small_areas y (Iarray.Refined.get i.areas y); item_def i.areas y; excess_def i y; y

let (equal @ total) (a : int iarray) (b : int iarray) : {u : unit | not (same_numbers a b) || a === b} =
  same_numbers_def a b;
  if same_numbers a b then
    Vox_iarray.extensional a b (fun n ->
      Vox_iarray.at_outside a n; Vox_iarray.at_outside b n;
      if 0 <= n && n < Iarray.length a then begin
        Fill.every_at (same_number b) a n 0 (Iarray.length a); same_number_def b n (Iarray.Refined.get a n);
        item_def b n; Vox_iarray.at_get a n; Vox_iarray.at_get b n end else ())
  else ()

let (itself @ total) (a : int iarray) : {u : unit | same_numbers a a} =
  same_numbers_def a a;
  if Fill.every (same_number a) a 0 (Iarray.length a) then ()
  else begin
    let k = place (same_number a) a 0 in
    Vox_iarray.at_get a k; same_number_def a k (Iarray.Refined.get a k); item_def a k end

(* Without the doubt only the weights of the five themes can differ. *)
let (weights_agree @ total) (a : weights) (b : weights) :
    {u : unit | (not (same_inside a b) || a === { b with final = a.final }) && same_inside { b with final = a.final } b} =
  same_inside_def a b; same_inside_def { b with final = a.final } b;
  equal a.climate b.climate; equal a.topsoil b.topsoil; equal a.subsoil b.subsoil; equal a.rooting b.rooting;
  equal a.soil b.soil; equal a.topography b.topography; equal a.ecology b.ecology; equal a.distances b.distances;
  itself b.climate; itself b.topsoil; itself b.subsoil; itself b.rooting; itself b.soil; itself b.topography; itself b.ecology; itself b.distances

type spot = { column : int; row : int }

(* A pixel of the area that is too near to the end of the map. *)
let (near_the_end @ total) (i : {i : input | not (reaches_far i)}) :
    {s : spot | cell i.inside s.column s.row = 1 && (let m = to_edge (width i) (height i) s.column s.row in
      Exact.nearer (m * m) (item i.areas s.row) 240
      || Exact.nearer ((3 * m - 1) * (3 * m - 1)) (item i.small_areas (3 * s.row + 1)) 240)} =
  reaches_far_def i;
  let y = place (deep_row i) i.inside 0 in
  let r = Iarray.Refined.get i.inside y in
  Vox_iarray.at_get i.inside y; deep_row_def i y r;
  let w = width i in let h = height i in let a = item i.areas y in let b = item i.small_areas (3 * y + 1) in
  let x = place (deep_pixel w h a b y) r 0 in
  Vox_iarray.at_get r x; deep_pixel_def w h a b y x (Iarray.Refined.get r x); cell_def i.inside x y; item_def r x;
  { column = x; row = y }

(* {1 Program} *)

type doubts = {
  areas_differ : bool;    (* a pixel of 30 m is not as large as its nine of 10 m *)
  weights_differ : bool;  (* an own profile has other weights inside a theme than the default *)
  map_ends : bool;        (* a place outside the map is within 240 m of the area *)
}

let (look @ total) (i : input) :
    {d : doubts | d.areas_differ = not (same_areas i) && d.map_ends = not (reaches_far i)
      && d.weights_differ = (match i.profile with Own _ -> not (same_inside i.weights Default.weights) | Default _ -> false)} =
  { areas_differ = not (same_areas i); map_ends = not (reaches_far i);
    weights_differ = (match i.profile with Own _ -> not (same_inside i.weights Default.weights) | Default _ -> false) }
