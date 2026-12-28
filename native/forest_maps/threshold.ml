(* The code of program A for the distance below which a share of the losses lies. *)
open Bytes_spec
open Maps_spec
open Maps_read
open Maps
open Walk_spec
module View = Vox_string_view

(* {1 Counts} *)

let rec (losses_range @ total) (f : frame) (n : {n : int | 0 <= n && n <= 1_000_000_000}) : {u : unit | 0 <= losses f n && losses f n <= n} =
  losses_def f n; if n = 0 then () else losses_range f (n - 1)
[@@decreases let n : int = n in n]
let rec (nearer_range @ total) (f : frame) (t : int iarray) (x : int) (n : {n : int | 0 <= n && n <= 1_000_000_000}) : {u : unit | 0 <= nearer f t x n && nearer f t x n <= losses f n} =
  losses_range f n; losses_def f n; nearer_def f t x n; if n = 0 then () else begin losses_range f (n - 1); nearer_range f t x (n - 1) end
[@@decreases let n : int = n in n]
(* A longer distance has at least as many losses below it. *)
let rec (nearer_grows @ total) (f : frame) (t : int iarray) (x : int) (y : {y : int | x <= y}) (n : {n : int | 0 <= n && n <= 1_000_000_000}) : {u : unit | nearer f t x n <= nearer f t y n} =
  nearer_range f t x n; nearer_range f t y n; nearer_def f t x n; nearer_def f t y n; if n = 0 then () else begin nearer_range f t x (n - 1); nearer_range f t y (n - 1); nearer_grows f t x y (n - 1) end
[@@decreases let n : int = n in n]

(* A lost pixel is no edge pixel, so its distance is a root or -1. *)
let (lost_far @ total) (f : framed) (l : Near_spec.layer) (t : {t : int iarray | distances_right { x = { f; y = 1 }; l } t}) (p : {p : int | 0 <= p && p < places f.g && lost f p}) :
    {u : unit | -1 <= at t p && at t p <= 600_000_000} =
  let z = { x = { f; y = 1 }; l } in
  distances_right_def z t; Fill.every_at (is_distance z) t p 0 (places f.g); at_def t p; let v = at t p in is_distance_def z p v;
  let r = row f.g.d p in let c = col f.g.d p in place_is f p; grid_is f; lost_def f p; distance_right_def f l 1 r c v; edge_def f 1 r c; is_edge_def (border f.b) (blank f.b) (taken f 0 r c) (state f 1 r c);
  let m = Near_spec.smallest l c r f.g.h f.g.d in
  if m = Near_spec.nowhere then () else begin
    squares_small l c r f.g.h f.g.d; Root.right_def m v;
    let w = Bigint.of_int v in
    if Bigint.( < ) 600_000_000Z w then begin let _ : {u : unit | Bigint.( <= ) (Bigint.( * ) 600_000_000Z 600_000_000Z) (Bigint.( * ) w w)} = () in () end else () end

let[@inline] (lost_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (f : {f : framed | f.b === View.contents s} @ ghost) (g : {g : grid | g === f.g})
    (p : {p : int | 0 <= p && p < places f.g}) : {b : bool | b = lost f p} =
  ghost_ (lost_def f p; place_is f p; is_job_def (View.contents s) j);
  let r = row g.d p in let c = col g.d p in
  let o = origin_of f g j.cols_ r c in
  taken_of s j.n f r c o 0 = 1 && state_of s j f r c o 1 = 1 && state_of s j f r c o 3 = 0

(* {1 The two passes} *)

(* How many losses, their smallest distance, and one that none of them exceeds. *)
type seen = { all : int; low : int; top : int }
let rec (look @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (f : {f : framed | f.b === View.contents s} @ ghost) (g : {g : grid | g === f.g}) (l : Near_spec.layer @ ghost)
    (t : {t : int iarray | distances_right { x = { f; y = 1 }; l } t}) (n : {n : int | n = places f.g}) (k : {k : int | 0 <= k && k <= n})
    (all : {a : int | a = losses f k}) (low : {v : int | v = least f t k && -1 <= v && v <= 600_000_000}) (top : {v : int | low <= v && v <= 600_000_000 && nearer f t (v + 1) k = losses f k}) :
    {q : seen | q.all = losses f n && q.low = least f t n && q.low <= q.top && -1 <= q.low && q.top <= 600_000_000 && nearer f t (q.top + 1) n = losses f n} =
  if k = n then { all; low; top }
  else begin
    ghost_ (grid_is f; losses_def f (k + 1); least_def f t (k + 1); losses_range f k; losses_range f (k + 1); distances_right_def { x = { f; y = 1 }; l } t; at_def t k; nearer_def f t (top + 1) (k + 1));
    if lost_of s j f g k then begin
      ghost_ (lost_far f l t k);
      let v = Iarray.Refined.get t k in
      let low = if all = 0 || v < low then v else low in let higher = if top < v then v else top in
      ghost_ (nearer_def f t (higher + 1) (k + 1); nearer_grows f t (top + 1) (higher + 1) k; nearer_range f t (higher + 1) k);
      look s j f g l t n (k + 1) (all + 1) low higher end
    else look s j f g l t n (k + 1) all low top end
[@@decreases let n : int = n in let k : int = k in n - k]

let rec (count @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (f : {f : framed | f.b === View.contents s} @ ghost) (g : {g : grid | g === f.g})
    (n : {n : int | n = places f.g}) (t : {t : int iarray | Iarray.length t = n}) (x : int) (k : {k : int | 0 <= k && k <= n}) (sum : {a : int | a = nearer f t x k}) : {a : int | a = nearer f t x n} =
  if k = n then sum
  else begin
    ghost_ (nearer_def f t x (k + 1); at_def t k);
    if Iarray.Refined.get t k < x && lost_of s j f g k then count s j f g n t x (k + 1) (sum + 1) else count s j f g n t x (k + 1) sum end
[@@decreases let n : int = n in let k : int = k in n - k]

(* {1 The first bin that is enough}  Bin [hi] is enough, and the one before [lo] is not. *)

let rec (first_bin @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (f : {f : framed | f.b === View.contents s} @ ghost) (g : {g : grid | g === f.g})
    (n : {n : int | n = places f.g}) (t : {t : int iarray | Iarray.length t = n}) (all : {a : int | a = losses f n}) (low : {v : int | 0 <= v && v <= 600_000_000})
    (lo : {k : int | 0 <= k && (k = 0 || not (enough f t low (k - 1)))}) (hi : {k : int | lo <= k && k <= 24_000_000 && enough f t low k}) :
    {k : int | 0 <= k && k <= 24_000_000 && enough f t low k && (k = 0 || not (enough f t low (k - 1)))} =
  if lo = hi then lo
  else begin
    let k = lo + Int.Refined.div (hi - lo) 2 in
    ghost_ (enough_def f t low k; is_job_def (View.contents s) j; nearer_def f t (low + 25 * (k + 1)) 0);
    if 1000 * count s j f g n t (low + 25 * (k + 1)) 0 0 >= j.share_ * all then first_bin s j f g n t all low lo k else first_bin s j f g n t all low (k + 1) hi end
[@@decreases let hi : int = hi in let lo : int = lo in hi - lo]

(* A share of at most all is reached when nothing is left out. *)
let (all_enough @ total) (share : {a : int | 1 <= a && a <= 1_000}) (all : {n : int | 0 <= n && n <= 16_777_216}) : {u : unit | 1000 * all >= share * all} =
  let s = ghost_ (Bigint.of_int share) in let n = ghost_ (Bigint.of_int all) in
  let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.( * ) (Bigint.sub 1000Z s) n)} = () in
  let _ : {u : unit | Bigint.( * ) (Bigint.sub 1000Z s) n = Bigint.sub (Bigint.( * ) 1000Z n) (Bigint.( * ) s n)} = () in
  Product.fits_def share all; Product.exact share all

let (limit_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (f : {f : framed | f.b === View.contents s} @ ghost) (g : {g : grid | g === f.g}) (l : Near_spec.layer @ ghost)
    (n : {n : int | n = places f.g}) (t : {t : int iarray | distances_right { x = { f; y = 1 }; l } t}) : {l : limit | limit_right f t l} =
  ghost_ (losses_def f 0; least_def f t 0; nearer_def f t 1 0; grid_is f; losses_range f n; distances_right_def { x = { f; y = 1 }; l } t);
  let q = look s j f g l t n 0 0 0 0 in
  let r =
    if q.all = 0 then No_loss
    else if q.low = -1 then No_edge
    else begin
      let top = Int.Refined.div (q.top - q.low) 25 in
      ghost_ (enough_def f t q.low top; nearer_grows f t (q.top + 1) (q.low + 25 * (top + 1)) n; nearer_range f t (q.low + 25 * (top + 1)) n; accepted f.b; all_enough (share f.b) q.all);
      let k = first_bin s j f g n t q.all q.low 0 top in Within (q.low, k, q.low + 25 * k + 12) end in
  ghost_ (limit_right_def f t r); r
