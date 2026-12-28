(* The code of program C, and why it gives what the definition says. *)
open Bytes_spec
open Bytes_read
open Slope_spec
module View = Vox_string_view

(* {1 Reading and refusals} *)

type job = { h_ : int; w_ : int; n : int }
let[@def] is_job (b : bytes) (j : job) = j.h_ = rows b && j.w_ = cols b && j.n = pixels b
let (number_of @ total) (s : string) (k : int) : {v : int | v = number (View.contents s) k} = ghost_ (number_def (View.contents s) k); large_of s (8 * k)
let (job_of @ total) (s : string) : {j : job | is_job (View.contents s) j} =
  let h_ = number_of s 0 in let w_ = number_of s 1 in let j = { h_; w_; n = spot w_ h_ 0 } in
  ghost_ (let b = View.contents s in rows_def b; cols_def b; pixels_def b; is_job_def b j); j

let rec (sizes_ok @ total) (s : string) (k : int) (all : bool @ ghost) (n : {n : int | all = sizes_right (View.contents s) k n}) : {t : bool | t = all} =
  ghost_ (sizes_right_def (View.contents s) k n);
  if 0 < n then (let v = number_of s (k + n - 1) in if 1_000 <= v && v <= 1_000_000 then sizes_ok s k (ghost_ all) (n - 1) else false) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@inline] (height_of @ total) (s : string) (h : {h : int | h = rows (View.contents s)}) (p : int) : {v : int | v = height (View.contents s) p} = ghost_ (height_def (View.contents s) p); small_of s (48 + 16 * h + 4 * p)
let rec (heights_ok @ total) (s : string) (h : {h : int | h = rows (View.contents s)}) (all : bool @ ghost) (n : {n : int | all = heights_right (View.contents s) n}) : {t : bool | t = all} =
  ghost_ (heights_right_def (View.contents s) n);
  if 0 < n then (if height_right (height_of s h (n - 1)) then heights_ok s h (ghost_ all) (n - 1) else false) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let (check @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) : {r : reason option | r === refused (View.contents s)} =
  ghost_ (let b = View.contents s in refused_def b; is_job_def b j; easts_def b; souths_def b; map_rows_def b; map_cols_def b);
  let length = View.length s in
  if length < 48 then Some Short
  else if j.h_ < 1 || 40_000 < j.h_ then Some Rows
  else if j.w_ < 1 || 40_000 < j.w_ then Some Columns
  else if number_of s 2 <> j.h_ then Some Easts
  else if number_of s 3 <> j.h_ then Some Souths
  else if length < 48 + 16 * j.h_ then Some Lists
  else if not (sizes_ok s 6 (ghost_ (sizes_right (View.contents s) 6 j.h_)) j.h_) then Some East
  else if not (sizes_ok s (6 + j.h_) (ghost_ (sizes_right (View.contents s) (6 + j.h_) j.h_)) j.h_) then Some South
  else if number_of s 4 <> j.h_ || number_of s 5 <> j.w_ then Some Size
  else if length <> 48 + 16 * j.h_ + 4 * j.n then Some Length
  else if not (heights_ok s j.h_ (ghost_ (heights_right (View.contents s) j.n)) j.n) then Some Height
  else None

type accepted = {b : bytes | refused b === None}
let (accepted @ total) (b : accepted) : {u : unit | 1 <= rows b && rows b <= 40_000 && 1 <= cols b && cols b <= 40_000 && easts b = rows b && souths b = rows b && map_rows b = rows b && map_cols b = cols b
    && Iarray.length b = 48 + 16 * rows b + 4 * pixels b && sizes_right b 6 (rows b) && sizes_right b (6 + rows b) (rows b) && heights_right b (pixels b)} = refused_def b

(* {1 Places} *)

module Place = struct
  open Bigint
  let (inside @ total) (y : t) (h : {h : t | y < h}) (w : {w : t | 0Z <= w}) : {u : unit | y * w + w <= h * w} = let _ : {u : unit | 0Z <= (h - 1Z - y) * w} = () in ()
end
type side = {n : int | 1 <= n && n <= 40_000}
let (spot_is @ total) (w : side) (r : {r : int | 0 <= r && r <= 40_000}) (c : {c : int | 0 <= c && c < 40_000}) :
    {u : unit | Bigint.of_int (spot w r c) = Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) (Bigint.of_int w)) (Bigint.of_int c) && 0 <= spot w r c && spot w r c <= 1_600_040_000} =
  let y = Bigint.of_int r in let d = Bigint.of_int w in Place.inside y 40_001Z d; Place.inside d 40_001Z 40_000Z; let v = Bigint.( + ) (Bigint.( * ) y d) (Bigint.of_int c) in spot_def w r c; whole_def v
(* Pixel [p] has the row and the column of [Walk_spec]. *)
let (place_is @ total) (h : side) (w : side) (p : {p : int | 0 <= p && p < spot w h 0}) :
    {u : unit | let r = Walk_spec.row w p in let c = Walk_spec.col w p in 0 <= r && r < h && 0 <= c && c < w && spot w r c = p} =
  spot_is w h 0; Walk_spec.row_def w p; Walk_spec.col_def w p; let r = Walk_spec.row w p in let c = Walk_spec.col w p in
  (if h <= r then Place.inside (Bigint.of_int (h - 1)) (Bigint.of_int r) (Bigint.of_int w) else ()); spot_is w r c

(* {1 The bounds of an angle}  They are worked out once for each, when the map is large, and else when they are asked for. *)

type level = { low1 : Bigint.t; high1 : Bigint.t; low2 : Bigint.t; high2 : Bigint.t }
let[@def] is_level (s : int) (l : level) =
  let s = Bigint.of_int s in l.low1 = Bounds_spec.rise_low s && l.high1 = Bounds_spec.rise_high s && l.low2 = Bounds_spec.run_low s && l.high2 = Bounds_spec.run_high s
let (level_of @ total) (s : int) : {l : level | is_level s l} =
  let v = Bigint.of_int s in let up = Bounds_spec.rise v in let over = Bounds_spec.run v in let e = Bounds_spec.wave_error () in
  let l = { low1 = Bigint.( * ) (Bigint.sub up e) (Bigint.sub up e); high1 = Bigint.( * ) (Bigint.( + ) up e) (Bigint.( + ) up e);
            low2 = Bigint.( * ) (Bigint.sub over e) (Bigint.sub over e); high2 = Bigint.( * ) (Bigint.( + ) over e) (Bigint.( + ) over e) } in
  ghost_ (Bounds_spec.rise_low_def v; Bounds_spec.rise_high_def v; Bounds_spec.run_low_def v; Bounds_spec.run_high_def v; is_level_def s l); l
(* 300 lists of 300. They grow out of a list that is written out here, as Vox has no total function that makes an array. *)
type levels = level iarray iarray
let (three_hundred @ total) : ('a : immutable_data). (z : 'a) @ immutable total -> {a : 'a iarray | Iarray.length a = 300} = fun z ->
    [: z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z;
       z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z;
       z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z;
       z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z;
       z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z;
       z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z;
       z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z;
       z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z;
       z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z;
       z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z; z :]
let[@def] is_in_block : int @ immutable total -> (int -> level -> bool) @ total stateless = fun b i l -> is_level (300 * b + i) l
let[@def] is_block (b : int) (t : level iarray) = Iarray.length t = 300 && Fill.every (is_in_block b) t 0 300
let[@def] levels_right (t : levels) : bool @ ghost = ghost_ (Iarray.length t = 0 || (Iarray.length t = 300 && Fill.every is_block t 0 300))
let (levels @ total) (pixels : int) : {t : levels | levels_right t} =
  if pixels <= 4_000 then begin let t : levels = [: :] in ghost_ (levels_right_def t); t end
  else begin
    let none = three_hundred { low1 = 0Z; high1 = 0Z; low2 = 0Z; high2 = 0Z } in
    let t = Fill.tabulate is_block 300 (fun b ->
      let r = Fill.tabulate (is_in_block b) 300 (fun i -> let l = level_of (300 * b + i) in ghost_ (is_in_block_def b i l); l) none in ghost_ (is_block_def b r); r) (three_hundred none) in
    ghost_ (levels_right_def t); t end
let (level_at @ total) (t : {t : levels | levels_right t}) (s : {s : int | 0 <= s && s < 90_000}) : {l : level | is_level s l} =
  ghost_ (levels_right_def t);
  if Iarray.length t = 0 then level_of s
  else begin
    let b = Int.Refined.div s 300 in let i = Int.Refined.rem s 300 in ghost_ (Fill.every_at is_block t b 0 300);
    let r = Iarray.Refined.get t b in ghost_ (is_block_def b r; Fill.every_at (is_in_block b) r i 0 300);
    let l = Iarray.Refined.get r i in ghost_ (is_in_block_def b i l); l end

(* {1 The slope} *)

(* [low] is reached or -1, and [high] is not reached or the last. *)
let rec (between @ total) (t : {t : levels | levels_right t}) (q : square) (low : {a : int | -1 <= a && (a = -1 || up_to a q)}) (high : {b : int | low < b && b <= 89_999 && (b = 89_999 || not (up_to b q))}) :
    {v : slope | is_slope q v} =
  if high - low <= 1 then begin
    let l = level_at t high in let v = { s = high; sure = Bigint.( < ) (Bigint.( * ) q.above l.high2) (Bigint.( * ) q.below l.low1) } in
    ghost_ (is_level_def high l; not_to_def high q; Bounds_spec.misses_def (Bigint.of_int high) q.above q.below; is_slope_def q v); v end
  else begin
    let m = low + Int.Refined.div (high - low) 2 in let l = level_at t m in
    ghost_ (is_level_def m l; up_to_def m q; Bounds_spec.reaches_def (Bigint.of_int m) q.above q.below);
    if Bigint.( <= ) (Bigint.( * ) q.below l.high1) (Bigint.( * ) q.above l.low2) then between t q m high else between t q low m end
[@@decreases let a : int = low in let b : int = high in if -1 <= a && a < b && b <= 89_999 then b - a else 0]

let[@inline] (there_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j && 1 <= j.h_ && j.h_ <= 40_000 && 1 <= j.w_ && j.w_ <= 40_000}) (r : int) (c : int)
    (p : {p : int | not (0 <= r && r < j.h_ && 0 <= c && c < j.w_) || p = spot j.w_ r c}) : {v : int | v = there (View.contents s) r c} =
  ghost_ (there_def (View.contents s) r c; is_job_def (View.contents s) j);
  if 0 <= r && r < j.h_ && 0 <= c && c < j.w_ then height_of s j.h_ p else missing

let (result_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j && refused (View.contents s) === None}) (t : {t : levels | levels_right t}) (p : {p : int | 0 <= p && p < j.n}) :
    {v : slope | is_result (View.contents s) (Walk_spec.row (cols (View.contents s)) p) (Walk_spec.col (cols (View.contents s)) p) v} =
  let b = ghost_ (View.contents s) in ghost_ (accepted b; is_job_def b j; pixels_def b; place_is j.h_ j.w_ p);
  let w = j.w_ in let r = Walk_spec.row w p in let c = Walk_spec.col w p in
  ghost_ (spot_is w r c; (if 0 < c then spot_is w r (c - 1) else ()); (if c < w - 1 then spot_is w r (c + 1) else ()); (if 0 < r then spot_is w (r - 1) c else ()); spot_is w (r + 1) c);
  let own = there_of s j r c p in
  let x = gradient (there_of s j r (c - 1) (p - 1)) own (there_of s j r (c + 1) (p + 1)) (number_of s (6 + r)) in
  let y = gradient (there_of s j (r - 1) c (p - w)) own (there_of s j (r + 1) c (p + w)) (number_of s (6 + j.h_ + r)) in
  ghost_ (east_def b r; south_def b r);
  if own = missing || x.over = 0 || y.over = 0 then begin let v = { s = missing; sure = true } in ghost_ (is_result_def b r c v); v end
  else begin let v = between t (sum x y) (-1) 89_999 in ghost_ (is_result_def b r c v); v end
