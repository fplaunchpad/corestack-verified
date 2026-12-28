(* The code for the direction of each pixel of a map. *)
open Number_spec
open Pixel_spec
open Pixel_code
open Aspect_spec
module View = Vox_string_view
module B = Bigint

(* {1 Places} *)

type side = {n : int | 1 <= n && n <= 40_000}
let (spot_is @ total) (w : side) (r : {r : int | 0 <= r && r <= 40_000}) (c : {c : int | 0 <= c && c <= 40_000}) :
    {u : unit | B.of_int (spot w r c) = B.add (B.mul (B.of_int r) (B.of_int w)) (B.of_int c) && 0 <= spot w r c && spot w r c <= 1_600_040_000} =
  let y = B.of_int r in let d = B.of_int w in spot_def w r c; Quarter_code.more y 40_000Z d; let _ : {u : unit | B.( <= ) 0Z (B.mul y d)} = () in ()
let (spot_before @ total) (w : side) (r : {r : int | 0 <= r && r < 40_000}) (c : {c : int | 0 <= c && c < w}) (h : {h : side | r < h}) :
    {u : unit | let p = spot w r c in 0 <= p && p < spot w h 0 && spot w (r + 1) c = p + w && (r = 0 || spot w (r - 1) c = p - w) && (c = 0 || spot w r (c - 1) = p - 1) && spot w r (c + 1) = p + 1 && spot w (r + 1) 0 = p - c + w} =
  spot_is w r c; spot_is w h 0; spot_is w (r + 1) c; spot_is w (r + 1) 0; spot_is w r (c + 1); if 0 < r then spot_is w (r - 1) c else (); if 0 < c then spot_is w r (c - 1) else ();
  Quarter_code.more (B.of_int (r + 1)) (B.of_int h) (B.of_int w)

(* {1 Reading and refusals} *)

type job = { h : int; w : int; n : int }
let[@def] is_job (b : bytes) (j : job) : bool = refusal b = 0 && j.h = rows b && j.w = cols b && j.n = pixels b
let rec (sides_ok @ total) (s : string) (at : int) (all : bool @ ghost) (n : {n : int | all = sides_right (View.contents s) at n}) : {t : bool | t = all} =
  ghost_ (sides_right_def (View.contents s) at n);
  if 0 < n then (let v = number_of s (at + n - 1) in if 1_000 <= v && v <= 1_000_000 then sides_ok s at (ghost_ all) (n - 1) else false) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@inline] (height_of @ total) (s : string) (h : {h : int | h = rows (View.contents s)}) (p : int) : {v : int | v = height (View.contents s) p} = ghost_ (height_def (View.contents s) p); number_of s (7 + 2 * h + p)
let rec (heights_ok @ total) (s : string) (h : {h : int | h = rows (View.contents s)}) (all : bool @ ghost) (n : {n : int | all = heights_right (View.contents s) n}) : {t : bool | t = all} =
  ghost_ (heights_right_def (View.contents s) n);
  if 0 < n then (if height_right (height_of s h (n - 1)) then heights_ok s h (ghost_ all) (n - 1) else false) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
type plan = Stop of int | Go of job
let[@def transparent] plan_right (b : bytes) (p : plan) : bool = match p with Stop why -> why <> 0 && why = refusal b | Go j -> is_job b j
let (plan @ total) (s : string) : {p : plan | plan_right (View.contents s) p} =
  let b = ghost_ (View.contents s) in ghost_ (rows_def b; cols_def b; refusal_def b; pixels_def b);
  let h = number_of s 1 in let w = number_of s 2 in let count = count_of s in
  let stop (why : {v : int | v <> 0 && v = refusal b}) : {p : plan | plan_right b p} = begin Stop why end in
  if count < 7 then stop 1
  else if h < 1 || 40_000 < h || w < 1 || 40_000 < w then stop 20
  else if number_of s 3 <> h || number_of s 4 <> h then stop 21
  else if count < 7 + 2 * h then stop 2
  else if not (sides_ok s 7 (ghost_ (sides_right b 7 (2 * h))) (2 * h)) then stop 22
  else if number_of s 5 <> h || number_of s 6 <> w then stop 23
  else begin
    let n = spot w h 0 in
    if View.length s <> 8 * (7 + 2 * h + n) then stop 2
    else if not (heights_ok s h (ghost_ (heights_right b n)) n) then stop 24
    else begin let j = { h; w; n } in ghost_ (is_job_def b j); Go j end end

(* {1 What an accepted file has} *)

type accepted = {b : bytes | refusal b = 0}
let (accepted @ total) (b : accepted) : {u : unit | 7 <= count b && 1 <= rows b && rows b <= 40_000 && 1 <= cols b && cols b <= 40_000 && sides_right b 7 (2 * rows b) && heights_right b (pixels b)
    && number b 3 = rows b && number b 4 = rows b && number b 5 = rows b && number b 6 = cols b && Iarray.length b = 8 * (7 + 2 * rows b + pixels b) && 0 <= pixels b && pixels b <= 1_600_040_000 && count b = 7 + 2 * rows b + pixels b} =
  refusal_def b; count_def b; pixels_def b; spot_is (cols b) (rows b) 0
let rec (each_side @ total) (b : bytes) (at : int) (n : {n : int | sides_right b at n}) (i : {i : int | 0 <= i && i < n}) : {u : unit | 1_000 <= number b (at + i) && number b (at + i) <= 1_000_000} =
  sides_right_def b at n; if i = n - 1 then () else each_side b at (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (each_height @ total) (b : bytes) (n : {n : int | heights_right b n}) (i : {i : int | 0 <= i && i < n}) : {u : unit | height_right (height b i)} = heights_right_def b n; if i = n - 1 then () else each_height b (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]
let (height_there @ total) (b : accepted) (r : int) (c : int) : {u : unit | let v = there b r c in v = missing || (-100_000 <= v && v <= 1_000_000)} =
  there_def b r c; accepted b; if 0 <= r && r < rows b && 0 <= c && c < cols b then begin pixels_def b; spot_before (cols b) r c (rows b); each_height b (pixels b) (spot (cols b) r c); height_right_def (there b r c) end else ()

(* {1 The two ways down} *)

let[@def] steps_fit (v : way_down) : bool = -1_100_000 <= v.drop && v.drop <= 1_100_000 && (v.over = 0 || (1_000 <= v.over && v.over <= 2_000_000))
let (downhill_fits @ total) (back : {v : int | v = missing || (-100_000 <= v && v <= 1_000_000)}) (own : {v : int | -100_000 <= v && v <= 1_000_000}) (front : {v : int | v = missing || (-100_000 <= v && v <= 1_000_000)})
    (side : {v : int | 1_000 <= v && v <= 1_000_000}) : {u : unit | steps_fit (downhill back own front side)} = downhill_def back own front side; steps_fit_def (downhill back own front side)
let (east_fits @ total) (b : accepted) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | there b r c <> missing}) : {u : unit | steps_fit (to_east b r c) && steps_fit (to_north b r c)} =
  accepted b; to_east_def b r c; to_north_def b r c; height_there b r c; height_there b r (c - 1); height_there b r (c + 1); height_there b (r - 1) c; height_there b (r + 1) c;
  east_def b r; south_def b r; each_side b 7 (2 * rows b) r; each_side b 7 (2 * rows b) (rows b + r);
  downhill_fits (there b r (c - 1)) (there b r c) (there b r (c + 1)) (east b r); downhill_fits (there b (r + 1) c) (there b r c) (there b (r - 1) c) (south b r)
let[@inline] (beside_of @ total) (v : {v : way_down | steps_fit v}) (w : {w : way_down | steps_fit w}) : {x : int | B.of_int x = beside v w && -2_200_000_000_000 <= x && x <= 2_200_000_000_000} =
  ghost_ (beside_def v w; steps_fit_def v; steps_fit_def w; let d = B.of_int w.over in let a = B.of_int v.drop in Quarter_code.more a 1_100_000Z d; Quarter_code.more (-1_100_000Z) a d);
  match B.to_int_opt (B.mul (B.of_int v.drop) (B.of_int w.over)) with Some x -> x | None -> 0

let (not_flat @ total) (v : {v : way_down | steps_fit v && v.over <> 0}) (w : {w : way_down | steps_fit w && w.over <> 0 && not (v.drop = 0 && w.drop = 0)}) : {u : unit | not (beside v w = 0Z && beside w v = 0Z)} =
  beside_def v w; beside_def w v; steps_fit_def v; steps_fit_def w;
  let part (a : int) (d : {d : int | 1 <= d}) : {u : unit | a = 0 || not (B.equal (B.mul (B.of_int a) (B.of_int d)) 0Z)} = if 0 < a then Quarter_code.more 1Z (B.of_int a) (B.of_int d) else if a < 0 then Quarter_code.more (B.of_int a) (-1Z) (B.of_int d) else () in
  part v.drop w.over; part w.drop v.over

(* {1 The sector} *)

(* When the shorter side is at most 2/5 of the longer one the direction is near an axis, and when it is 5/12 or more it is not. *)
let (near_axis @ total) (a : B.t) (b : {b : B.t | B.( <= ) 0Z a && B.( < ) 0Z b && B.( <= ) (B.mul 5Z a) (B.mul 2Z b)}) : {u : unit | B.( < ) a b && B.( < ) (square (B.add a b)) (B.mul 2Z (square b))} =
  square_def (B.add a b); square_def b; let s = B.add a b in
  let _ : {u : unit | B.( <= ) (B.mul 5Z s) (B.mul 7Z b)} = () in Quarter_code.more (B.mul 5Z s) (B.mul 7Z b) s; Quarter_code.more (B.mul 5Z s) (B.mul 7Z b) b;
  let _ : {u : unit | B.( <= ) (B.mul 25Z (B.mul s s)) (B.mul 49Z (B.mul b b)) && B.( < ) 0Z (B.mul b b)} = () in ()
let (off_axis @ total) (a : B.t) (b : {b : B.t | B.( <= ) 0Z a && B.( <= ) 0Z b && B.( <= ) (B.mul 5Z b) (B.mul 12Z a)}) : {u : unit | not (B.( < ) (square (B.add a b)) (B.mul 2Z (square b)))} =
  square_def (B.add a b); square_def b; let s = B.add a b in
  let _ : {u : unit | B.( <= ) (B.mul 17Z b) (B.mul 12Z s)} = () in Quarter_code.more (B.mul 17Z b) (B.mul 12Z s) b; Quarter_code.more (B.mul 17Z b) (B.mul 12Z s) s;
  let _ : {u : unit | B.( <= ) (B.mul 289Z (B.mul b b)) (B.mul 144Z (B.mul s s)) && B.( <= ) 0Z (B.mul b b)} = () in ()
type small = {n : int | -2_200_000_000_000 <= n && n <= 2_200_000_000_000}
let (sector_of @ total) (x : small) (y : {y : small | x <> 0 || y <> 0}) : {s : int | s = sector (B.of_int x) (B.of_int y)} =
  let xx = ghost_ (B.of_int x) in let yy = ghost_ (B.of_int y) in ghost_ (sector_def xx yy; size_def xx; size_def yy);
  let a = if x < 0 then -x else x in let b = if y < 0 then -y else y in
  if 5 * a <= 2 * b then begin ghost_ (near_axis (B.of_int a) (B.of_int b)); if 0 < y then 0 else 4 end
  else if 5 * b <= 2 * a then begin ghost_ (near_axis (B.of_int b) (B.of_int a)); if 0 < x then 2 else 6 end
  else if 5 * b <= 12 * a && 5 * a <= 12 * b then begin
    ghost_ (off_axis (B.of_int a) (B.of_int b); off_axis (B.of_int b) (B.of_int a)); if 0 < x then (if 0 < y then 1 else 3) else if y < 0 then 5 else 7 end
  else sector (B.of_int x) (B.of_int y)

(* {1 The aspect} *)

type turned = { a : int; sure : bool }
let[@def] is_turned (x : int) (y : int) (v : turned) : bool =
  0 <= v.a && v.a < 360_000 && Bounds_spec.aspect_is (B.of_int v.a) (B.of_int x) (B.of_int y) && v.sure = Bounds_spec.aspect_sure (B.of_int v.a) (B.of_int x) (B.of_int y)
let[@def] quarter (x : int) (y : int) : int = if 0 <= x && 0 < y then 0 else if 0 < x && y <= 0 then 1 else if x <= 0 && y < 0 then 2 else 3
let[@def] across (x : int) (y : int) : int = let k = quarter x y in if k = 0 then x else if k = 1 then 0 - y else if k = 2 then 0 - x else y
let[@def] along (x : int) (y : int) : int = let k = quarter x y in if k = 0 then y else if k = 1 then x else if k = 2 then 0 - y else 0 - x
let[@def] put_together (k : int) (v : Quarter_code.angle) : turned = if k = 3 && v.s = 90_000 then { a = 0; sure = true } else { a = (if k = 0 then 0 else if k = 1 then 90_000 else if k = 2 then 180_000 else 270_000) + v.s; sure = v.sure }
let (turned_told @ total) (x : small) (y : {y : small | x <> 0 || y <> 0}) (v : {v : Quarter_code.angle | Quarter_code.is_angle (across x y) (along x y) v}) : {u : unit | is_turned x y (put_together (quarter x y) v)} =
  let k = quarter x y in let r = put_together k v in quarter_def x y; across_def x y; along_def x y; put_together_def k v; is_turned_def x y r; Quarter_code.is_angle_def (across x y) (along x y) v;
  let a = B.of_int r.a in let x = B.of_int x in let y = B.of_int y in
  let _ : {u : unit | B.sub a (if k = 0 then 0Z else if k = 1 then 90_000Z else if k = 2 then 180_000Z else 270_000Z) = B.of_int v.s || (k = 3 && v.s = 90_000 && a = 0Z)} = () in
  Bounds_spec.aspect_is_def a x y; Bounds_spec.aspect_sure_def a x y;
  Bounds_spec.from_north_def a x y; Bounds_spec.from_east_def a x y; Bounds_spec.from_south_def a x y; Bounds_spec.from_west_def a x y; Bounds_spec.full_turn_def a x y;
  Bounds_spec.north_sure_def a x y; Bounds_spec.east_sure_def a x y; Bounds_spec.south_sure_def a x y; Bounds_spec.west_sure_def a x y
let (aspect_of @ total) (t : {t : Quarter_code.tables | Quarter_code.tables_right t}) (x : small) (y : {y : small | x <> 0 || y <> 0}) : {v : turned | is_turned x y v} =
  let n = across x y in let d = along x y in
  ghost_ (quarter_def x y; across_def x y; along_def x y; Quarter_code.sides_fit_def n d);
  let v = Quarter_code.angle_of t n d in ghost_ (turned_told x y v); put_together (quarter x y) v

(* {1 A pixel} *)

let[@inline] (there_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (r : int) (c : int) (p : {p : int | not (0 <= r && r < j.h && 0 <= c && c < j.w) || p = spot j.w r c}) : {v : int | v = there (View.contents s) r c} =
  ghost_ (there_def (View.contents s) r c; is_job_def (View.contents s) j);
  if 0 <= r && r < j.h && 0 <= c && c < j.w then height_of s j.h p else missing
let[@def] on_map (j : job) (r : int) (c : int) (p : int) : bool = 0 <= r && r < j.h && 0 <= c && c < j.w && p = spot j.w r c && p < j.n
let (pixel_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (t : {t : Quarter_code.tables | Quarter_code.tables_right t}) (r : int) (c : int) (p : {p : int | on_map j r c p}) : {f : facing | faces_so (View.contents s) r c f} =
  let b = ghost_ (View.contents s) in let w = j.w in
  ghost_ (is_job_def b j; accepted b; on_map_def j r c p; spot_before w r c j.h; to_east_def b r c; to_north_def b r c; east_def b r; south_def b r);
  let own = there_of s j r c p in
  let v = downhill (there_of s j r (c - 1) (p - 1)) own (there_of s j r (c + 1) (p + 1)) (number_of s (7 + r)) in
  let u = downhill (there_of s j (r + 1) c (p + w)) own (there_of s j (r - 1) c (p - w)) (number_of s (7 + j.h + r)) in
  if own = missing || v.over = 0 || u.over = 0 then begin ghost_ (faces_so_def b r c Unknown); Unknown end
  else if v.drop = 0 && u.drop = 0 then begin ghost_ (faces_so_def b r c Flat); Flat end
  else begin
    ghost_ (east_fits b r c; steps_fit_def v; steps_fit_def u; not_flat v u);
    let x = beside_of v u in let y = beside_of u v in
    let k = sector_of x y in let a = aspect_of t x y in let f = Way (k, a.a, a.sure) in
    ghost_ (is_turned_def x y a; faces_so_def b r c f); f end

(* {1 Pixel after pixel} *)

type place = { r : int; c : int; p : int }
let[@def] is_place (j : job) (q : place) : bool = 1 <= j.h && j.h <= 40_000 && 1 <= j.w && j.w <= 40_000 && 0 <= q.r && q.r <= j.h && (if q.r = j.h then q.c = 0 else on_map j q.r q.c q.p)
let[@def] after (j : job) (q : place) : place = if q.c + 1 < j.w then { r = q.r; c = q.c + 1; p = q.p + 1 } else { r = q.r + 1; c = 0; p = q.p + 1 }
let (after_told @ total) (b : bytes) (j : {j : job | is_job b j}) (q : {q : place | is_place j q && q.r < j.h}) : {u : unit | is_place j (after j q)} =
  is_job_def b j; accepted b; pixels_def b; let z = after j q in is_place_def j q; is_place_def j z; after_def j q; on_map_def j q.r q.c q.p; on_map_def j z.r z.c z.p; spot_before j.w q.r q.c j.h; spot_is j.w j.h 0;
  if z.r < j.h then spot_before j.w z.r z.c j.h else ()
let (first @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) : {q : place | is_place j q && q.r = 0 && q.c = 0} =
  let q = { r = 0; c = 0; p = 0 } in ghost_ (let b = View.contents s in is_job_def b j; accepted b; pixels_def b; is_place_def j q; on_map_def j 0 0 0; spot_before j.w 0 0 j.h; spot_is j.w 0 0); q
type step = Done | Bytes of facing * place
let (next @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (t : {t : Quarter_code.tables | Quarter_code.tables_right t}) (q : {q : place | is_place j q}) :
    {z : step | match z with Done -> q.r = j.h | Bytes (f, later) -> q.r < j.h && faces_so (View.contents s) q.r q.c f && later === after j q && is_place j later} =
  ghost_ (is_place_def j q);
  if q.r < j.h then begin let f = pixel_of s j t q.r q.c q.p in ghost_ (after_told (View.contents s) j q); Bytes (f, after j q) end else Done
(* The tables are worth their time for a large map only. *)
let (tables_for @ total) (j : job) (first : int iarray) (second : int iarray) : {t : Quarter_code.tables | Quarter_code.tables_right t} = if 3_000 < j.n then Quarter_code.tables_of first second else Quarter_code.no_tables ()
