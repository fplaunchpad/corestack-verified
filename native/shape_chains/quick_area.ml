(* The area of native/overlaps, sooner. The definition reduces each fraction with the remainders of Bigint, which take a time that grows with the square of the length of
   the numbers: that is nearly all the time of an area. Here a remainder is found by doubling and taking away. All else is the text of area_spec.ml, and each result
   is equal to that of the definition. *)
open Bigint
open Area_spec

(* {1 Remainders and quotients} *)

let (one_quotient @ total) (x : t) (y : {y : t | 0Z < y}) (r : {r : t | r * y <= x && x < r * y + y}) : {u : unit | r = x / y && x mod y = x - r * y} =
  let q = x / y in let _ : {u : unit | q * y <= x && x < q * y + y && x mod y = x - q * y} = () in
  if q < r then (let _ : {u : unit | r * y = q * y + (r - q) * y && y <= (r - q) * y} = () in ()) else if r < q then (let _ : {u : unit | q * y = r * y + (q - r) * y && y <= (q - r) * y} = () in ()) else ()
let rec (remainder @ total) (x : {x : t | 0Z <= x}) (y : {y : t | 0Z < y}) : {r : t | r = x mod y} =
  if x < y then begin ghost_ (one_quotient x y 0Z); x end
  else begin
    let twice = 2Z * y in let m = remainder x twice in
    ghost_ (let q = x / twice in let _ : {u : unit | x = q * twice + m && 0Z <= m && m < twice && q * twice = (2Z * q) * y} = () in
      if m < y then one_quotient x y (2Z * q) else begin let _ : {u : unit | (2Z * q + 1Z) * y = (2Z * q) * y + y} = () in one_quotient x y (2Z * q + 1Z) end);
    if m < y then m else m - y end
[@@decreases if x < y then 0Z else x - y + 1Z]
let rec (quick_divisor @ total) (a : {a : t | 0Z <= a}) (b : t) : {r : t | r = divisor a b} =
  ghost_ (divisor_def a b); if 0Z < b then quick_divisor b (remainder a b) else a
[@@decreases if 0Z < b then b else 0Z]
let (quick_reduced @ total) (f : fraction) : {r : fraction | r === reduced f} =
  ghost_ (reduced_def f); let g = quick_divisor (if f.n < 0Z then 0Z - f.n else f.n) f.d in if 1Z < g then { n = f.n / g; d = f.d / g } else f

(* {1 Sums} *)

let rec (quick_by_two @ total) (l : fraction list) : {r : fraction list | r === by_two l} =
  ghost_ (by_two_def l); match l with [] -> [] | a :: later -> (match later with [] -> [ a ] | b :: rest -> let f = quick_reduced (plus a b) in f :: quick_by_two rest)
let rec (quick_sum @ total) (rounds : t) (l : fraction list) : {r : fraction | r === sum rounds l} =
  ghost_ (sum_def rounds l); if 0Z < rounds then quick_sum (rounds - 1Z) (quick_by_two l) else one_by_one l
[@@decreases if 0Z < rounds then rounds else 0Z]

(* {1 Strips} *)

let (quick_slab @ total) (alone : bool) (l : edge list) (a : place) (b : place) : {r : fraction | r === slab alone l a b} =
  ghost_ (slab_def alone l a b);
  let high = b.above * a.below - a.above * b.below in
  if high <= 0Z then zero ()
  else
    let below = a.below * b.below in let m = a.above * b.below + b.above * a.below in let d = 2Z * below in
    let long = length_inside alone false [] (sorted (at_height m d l)) in
    quick_reduced { n = long.n * high; d = long.d * d * below }
let rec (quick_slabs @ total) (alone : bool) (l : edge list) (a : place) (heights : place list) : {r : fraction list | r === slabs alone l a heights} =
  ghost_ (slabs_def alone l a heights); match heights with [] -> [] | b :: later -> let f = quick_slab alone l a b in f :: quick_slabs alone l b later
let (quick_strip @ total) (alone : bool) (l : edge list) (low : t) (high : t) : {r : fraction | r === strip alone l low high} =
  ghost_ (strip_def alone l low high);
  let here = within low high l in let last = { above = high; below = 1Z; of_part = 0Z } in
  let heights = sorted (ends low high here (crossings low high here [ last ])) in quick_sum 24Z (quick_slabs alone here { above = low; below = 1Z; of_part = 0Z } heights)
let rec (quick_strips @ total) (s : surface) (u : t) (alone : bool) (l : edge list) (top : t) (j : t) (low : t) : {r : fraction list | r === strips s u alone l top j low} =
  ghost_ (strips_def s u alone l top j low);
  if 0Z < u && low < top then (let f = times (cell s j) (quick_strip alone l low (low + u)) in f :: quick_strips s u alone l top (j + 1Z) (low + u)) else []
[@@decreases if low < top then top - low else 0Z]
let (quick_measured @ total) (s : surface) (u : t) (alone : bool) (l : edge list) (south : t) (north : t) : {r : fraction | r === measured s u alone l south north} =
  ghost_ (measured_def s u alone l south north); let j = south / u in let f = quick_sum 24Z (quick_strips s u alone l north j (j * u)) in ghost_ (in_cm2_def u f); quick_reduced { n = 10Z * f.n; d = f.d * (u * u) }
let (quick_area @ total) (s : surface) (u : t) (shape : corner list list list) : {r : fraction | r === area s u shape} =
  ghost_ (area_def s u shape); match shape_box shape Nothing with Nothing -> zero () | Box (_, _, south, north) -> quick_measured s u true (edges 0Z 1Z shape []) south north
